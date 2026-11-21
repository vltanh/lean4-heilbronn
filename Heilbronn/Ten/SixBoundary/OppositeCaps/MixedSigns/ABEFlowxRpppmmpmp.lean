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

/-! The scalar contradiction of the AB/EF route Rpppmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmpmp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) false, Bracket.fact (1,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) false :: Bracket.fact (1,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) true hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (1,6,8) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (5,6,2) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (0,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨149, false, (219961273/440000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨18, false, (36661/50000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13047290001/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨345, true, (13329/100000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8584151379/25000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (197619237/625000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (219961273/440000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((219961273/440000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (51108008553/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((51108008553/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (419988319/800000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,5) true (821840859/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((821840859/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (5743189381/6875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((5743189381/6875000000))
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
    cap_seed hs (2,3,9) true (334619/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((334619/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (10593033683/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((10593033683/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (58354542029/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((58354542029/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (334619/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((334619/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (29001763349/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((29001763349/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (3347419181/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((3347419181/3906250000))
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
    cap_seed hs (0,5,8) false (52937752401/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((52937752401/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (3177445531/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((3177445531/5000000000))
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
    cap_seed hs (0,3,9) true (181790472973/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((181790472973/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (629311071473/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((629311071473/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (86671/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((86671/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (82442468053/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((82442468053/100000000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (183862098073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((183862098073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (739975193/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-739975193/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (51072963537/220000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-51072963537/220000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (380011681/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-380011681/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (13329/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-13329/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,8)]), (1,[(2,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(-1,[36, 89]), (1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,1,6,8,9⟩
def clause : Clause := [[(-1,[126, 289]), (-1,[128, 269]), (1,[129, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (-1,[127, 148]), (1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 4 2 1 7 8
def clause : Clause := [[(-1,[127, 48]), (-1,[178, 24]), (1,[278, 14]), (-1,[128, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (1,[167, 28]), (-1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 1 6 9
def clause : Clause := [[(-1,[126, 89]), (1,[169, 28]), (-1,[269, 18]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(-1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 0 3 4 6
def clause : Clause := [[(-1,[34, 269]), (1,[346, 29]), (-1,[46, 239]), (-1,[36, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (1,[457, 39]), (-1,[57, 349]), (-1,[47, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 9 2 5 1 7
def clause : Clause := [[(-1,[125, 379]), (1,[157, 239]), (-1,[127, 359]), (-1,[257, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (1,[247, 18]), (-1,[47, 128]), (-1,[27, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 2 4 1 8
def clause : Clause := [[(1,[124, 678]), (-1,[148, 267]), (-1,[128, 467]), (-1,[248, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(1,[145, 679]), (-1,[159, 467]), (-1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 8 0 2 4 7
def clause : Clause := [[(1,[24, 678]), (-1,[247, 68]), (-1,[47, 268]), (-1,[27, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (-1,[45, 379]), (1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(-1,[17]), (-1,[78]), (1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (-1,[178]), (1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (4,7,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (8,6,0,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (0,1,8) 7
def clause : Clause := [[(1,[18]), (-1,[17]), (-1,[178]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (3,6,9) 7
def clause : Clause := [[(1,[369]), (-1,[367]), (-1,[679]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (-1,[36, 18]), (1,[38, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨2,3,1,6,9⟩
def clause : Clause := [[(-1,[123, 269]), (1,[236, 129]), (-1,[239, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(-1,[27, 178]), (1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (1,[156, 28]), (-1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 2 1 0 4 7 8
def clause : Clause := [[(-1,[47, 128]), (-1,[478, 12]), (1,[78, 124]), (-1,[48, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 8 2 4 6 7
def clause : Clause := [[(-1,[246, 178]), (-1,[467, 128]), (-1,[267, 148]), (1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 7 9 3 5 6 8
def clause : Clause := [[(1,[356, 789]), (-1,[568, 379]), (-1,[368, 579]), (-1,[358, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(1,[67]), (-1,[78]), (-1,[68]), (1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C119

namespace C120
def rel : Relation := Relation.supportPent (1,9,5,4,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (-1,[579, 23]), (1,[279, 35]), (-1,[259, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (-1,[67, 359]), (1,[57, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(1,[35, 789]), (-1,[358, 79]), (-1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (1,6,8) 7
def clause : Clause := [[(1,[168]), (-1,[167]), (-1,[678]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨1,2,4,8,9⟩
def clause : Clause := [[(1,[124, 189]), (-1,[128, 149]), (-1,[129, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 2 7 5 1 8 9
def clause : Clause := [[(1,[158, 279]), (-1,[189, 257]), (-1,[589, 127]), (-1,[159, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (-1,[168, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (1,[268, 169]), (-1,[269, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,1,6,8,9⟩
def clause : Clause := [[(1,[167, 789]), (-1,[178, 679]), (-1,[179, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨9,0,4,5,1⟩
def clause : Clause := [[(-1,[49, 159]), (1,[59, 149]), (-1,[19, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 0 8 2 3 7 9
def clause : Clause := [[(1,[237, 89]), (-1,[379, 28]), (-1,[279, 38]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(-1,[234]), (-1,[247]), (1,[237]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨1,2,6,8,9⟩
def clause : Clause := [[(-1,[126, 189]), (1,[128, 169]), (-1,[129, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(-1,[16, 689]), (-1,[68, 169]), (1,[69, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨8,2,3,4,5⟩
def clause : Clause := [[(-1,[238, 458]), (1,[248, 358]), (-1,[258, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 0 4 2 5 7 9
def clause : Clause := [[(-1,[257, 49]), (-1,[579, 24]), (1,[279, 45]), (-1,[259, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (-1,[369, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 4 6 2 1 7 8
def clause : Clause := [[(-1,[127, 468]), (-1,[178, 246]), (1,[278, 146]), (-1,[128, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 4 7 0 3 8 9
def clause : Clause := [[(-1,[38, 479]), (-1,[389, 47]), (1,[89, 347]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 5 6 0 3 7 9
def clause : Clause := [[(-1,[37, 569]), (-1,[379, 56]), (1,[79, 356]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 1 6 2 5 8 9
def clause : Clause := [[(-1,[258, 169]), (-1,[589, 126]), (1,[289, 156]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 6 7 3 4 8 9
def clause : Clause := [[(-1,[348, 679]), (-1,[489, 367]), (-1,[389, 467]), (1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 7 8 4 5 1 6
def clause : Clause := [[(-1,[145, 678]), (-1,[156, 478]), (1,[146, 578]), (-1,[456, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(-1,[15]), (1,[16]), (-1,[56]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C178

namespace C179
def rel : Relation := Relation.supportPent (4,5,9,7,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(1,[46, 678]), (-1,[67, 468]), (-1,[68, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨7,0,2,5,9⟩
def clause : Clause := [[(-1,[27, 579]), (1,[57, 279]), (-1,[79, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(1,[247, 167]), (-1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨7,2,5,1,9⟩
def clause : Clause := [[(-1,[257, 179]), (-1,[127, 579]), (1,[279, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨8,3,4,6,9⟩
def clause : Clause := [[(-1,[348, 689]), (-1,[368, 489]), (1,[389, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨9,4,5,1,7⟩
def clause : Clause := [[(-1,[459, 179]), (1,[149, 579]), (-1,[479, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.six 4 5 1 6 7 8
def clause : Clause := [[(-1,[167, 458]), (-1,[678, 145]), (-1,[178, 456]), (1,[168, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(1,[34, 678]), (-1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.six 7 9 0 3 4 6
def clause : Clause := [[(-1,[34, 679]), (1,[346, 79]), (-1,[46, 379]), (-1,[36, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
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
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,0,6,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,6,0,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C75.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel true (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,7,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel false (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel false (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel false (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [26, 80], ⟨679, false, (226471/1000000)⟩⟩, ⟨.polynomial 1, [10, 63], ⟨678, false, (10679/50000)⟩⟩, ⟨.polynomial 2, [29, 94, 81], ⟨368, false, (386101/1000000)⟩⟩, ⟨.polynomial 3, [17, 70, 51], ⟨247, false, (246747/500000)⟩⟩, ⟨.polynomial 4, [12, 70, 65], ⟨169, false, (385981/1000000)⟩⟩, ⟨.polynomial 5, [99, 84, 97, 90, 32], ⟨56, true, (158169/1000000)⟩⟩, ⟨.polynomial 6, [98, 84, 95, 85, 33], ⟨69, true, (158169/1000000)⟩⟩, ⟨.polynomial 7, [83, 77, 81, 78, 16], ⟨234, true, (111243/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (111243/1000000)⟩, ⟨69, true, (158169/1000000)⟩, ⟨56, true, (158169/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨247, false, (246747/500000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨679, false, (226471/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 69, 77, 74, 16], ⟨246, true, (158203/1000000)⟩⟩, ⟨.polynomial 9, [75, 69, 73, 70, 17], ⟨268, true, (158203/1000000)⟩⟩, ⟨.polynomial 10, [104, 67, 100, 69, 39], ⟨358, true, (24679/200000)⟩⟩, ⟨.polynomial 11, [101, 67, 100, 68, 40], ⟨389, true, (3137/20000)⟩⟩, ⟨.polynomial 12, [106, 62, 103, 66, 38], ⟨357, true, (27377/250000)⟩⟩, ⟨.polynomial 13, [108, 60, 101, 70, 19], ⟨48, true, (105237/1000000)⟩⟩, ⟨.polynomial 14, [85, 61, 84, 63, 28], ⟨148, true, (56421/500000)⟩⟩, ⟨.polynomial 15, [109, 61, 99, 74, 40], ⟨359, true, (6969/62500)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (6969/62500)⟩, ⟨148, true, (56421/500000)⟩, ⟨48, true, (105237/1000000)⟩, ⟨357, true, (27377/250000)⟩, ⟨389, true, (3137/20000)⟩, ⟨358, true, (24679/200000)⟩, ⟨268, true, (158203/1000000)⟩, ⟨246, true, (158203/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 57, 84, 62, 18], ⟨259, true, (441/4000)⟩⟩, ⟨.polynomial 17, [88, 58, 80, 66, 28], ⟨149, true, (122233/1000000)⟩⟩, ⟨.polynomial 18, [89, 54, 83, 3, 27], ⟨147, true, (118049/1000000)⟩⟩, ⟨.polynomial 19, [83, 60, 82, 61, 30], ⟨189, true, (9787/62500)⟩⟩, ⟨.polynomial 20, [116, 1, 106, 85, 16], ⟨17, true, (119317/1000000)⟩⟩, ⟨.polynomial 21, [95, 6, 85, 78, 25], ⟨248, true, (27187/250000)⟩⟩, ⟨.polynomial 22, [0, 64, 86, 69, 32], ⟨148, true, (118531/1000000)⟩⟩, ⟨.polynomial 23, [112, 64, 104, 7, 26], ⟨59, true, (108567/1000000)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (108567/1000000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨248, true, (27187/250000)⟩, ⟨17, true, (119317/1000000)⟩, ⟨189, true, (9787/62500)⟩, ⟨147, true, (118049/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (441/4000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 110, 11, 124, 91, 119, 49], ⟨237, true, (249/2000)⟩⟩, ⟨.polynomial 25, [90, 11, 61, 125, 89, 111, 49], ⟨278, true, (163457/1000000)⟩⟩, ⟨.polynomial 26, [97, 105, 3, 123, 4, 109, 35], ⟨46, true, (10533/100000)⟩⟩, ⟨.polynomial 27, [4, 123, 91, 113, 5, 6, 40], ⟨78, true, (63489/500000)⟩⟩, ⟨.polynomial 28, [94, 0, 90, 110, 93, 107, 59], ⟨167, true, (22599/200000)⟩⟩, ⟨.polynomial 29, [95, 107, 90, 111, 92, 108, 60], ⟨169, true, (138073/1000000)⟩⟩, ⟨.polynomial 30, [121, 13, 80, 129, 119, 97, 48], ⟨79, true, (90587/500000)⟩⟩, ⟨.polynomial 31, [118, 98, 12, 130, 117, 99, 45], ⟨17, true, (33413/250000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (33413/250000)⟩, ⟨79, true, (90587/500000)⟩, ⟨169, true, (138073/1000000)⟩, ⟨167, true, (22599/200000)⟩, ⟨78, true, (63489/500000)⟩, ⟨46, true, (10533/100000)⟩, ⟨278, true, (163457/1000000)⟩, ⟨237, true, (249/2000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [126, 93, 16, 129, 8, 107, 58], ⟨256, true, (25719/250000)⟩⟩, ⟨.polynomial 33, [17, 129, 9, 8, 122, 100, 61], ⟨279, true, (125957/1000000)⟩⟩, ⟨.polynomial 34, [129, 95, 7, 107, 126, 103, 64], ⟨346, true, (150539/1000000)⟩⟩, ⟨.polynomial 35, [127, 1, 115, 108, 126, 96, 65], ⟨367, true, (56499/500000)⟩⟩, ⟨.polynomial 36, [128, 96, 115, 109, 126, 97, 66], ⟨368, true, (138283/1000000)⟩⟩, ⟨.polynomial 37, [136, 87, 104, 126, 133, 21, 52], ⟨57, true, (181697/1000000)⟩⟩, ⟨.polynomial 38, [126, 88, 0, 94, 124, 22, 64], ⟨457, true, (23749/250000)⟩⟩, ⟨.polynomial 39, [107, 89, 104, 23, 106, 90, 54], ⟨157, true, (132971/1000000)⟩⟩]
def state4 : List Endpoint := [⟨157, true, (132971/1000000)⟩, ⟨457, true, (23749/250000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨368, true, (138283/1000000)⟩, ⟨367, true, (56499/500000)⟩, ⟨346, true, (150539/1000000)⟩, ⟨279, true, (125957/1000000)⟩, ⟨256, true, (25719/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [140, 76, 126, 104, 136, 17, 61], ⟨247, true, (33703/200000)⟩⟩, ⟨.polynomial 41, [25, 121, 17, 5, 130, 81, 69], ⟨679, true, (50293/500000)⟩⟩, ⟨.polynomial 42, [19, 104, 106, 87, 20, 13, 55], ⟨678, true, (50437/500000)⟩⟩, ⟨.polynomial 42, [56, 41, 20, 105, 21, 14, 107], ⟨467, false, (117219/500000)⟩⟩, ⟨.polynomial 43, [91, 8, 33, 89, 101, 84, 42], ⟨345, true, (35857/250000)⟩⟩, ⟨.polynomial 44, [86, 90, 27, 85, 91, 16, 44], ⟨145, true, (67393/500000)⟩⟩, ⟨.polynomial 45, [79, 44, 5, 125, 132, 36, 142], ⟨468, false, (419303/1000000)⟩⟩, ⟨.polynomial 46, [142, 85, 2, 16, 135, 97, 75], ⟨479, true, (93847/1000000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (93847/1000000)⟩, ⟨468, false, (419303/1000000)⟩, ⟨145, true, (67393/500000)⟩, ⟨345, true, (35857/250000)⟩, ⟨467, false, (117219/500000)⟩, ⟨678, true, (50437/500000)⟩, ⟨679, true, (50293/500000)⟩, ⟨247, true, (33703/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨479, true, (93847/1000000)⟩, ⟨468, false, (419303/1000000)⟩, ⟨145, true, (67393/500000)⟩, ⟨345, true, (35857/250000)⟩, ⟨467, false, (117219/500000)⟩, ⟨678, true, (50437/500000)⟩, ⟨679, true, (50293/500000)⟩, ⟨247, true, (33703/200000)⟩, ⟨157, true, (132971/1000000)⟩, ⟨457, true, (23749/250000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨368, true, (138283/1000000)⟩, ⟨367, true, (56499/500000)⟩, ⟨346, true, (150539/1000000)⟩, ⟨279, true, (125957/1000000)⟩, ⟨256, true, (25719/250000)⟩, ⟨17, true, (33413/250000)⟩, ⟨79, true, (90587/500000)⟩, ⟨169, true, (138073/1000000)⟩, ⟨167, true, (22599/200000)⟩, ⟨78, true, (63489/500000)⟩, ⟨46, true, (10533/100000)⟩, ⟨278, true, (163457/1000000)⟩, ⟨237, true, (249/2000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨248, true, (27187/250000)⟩, ⟨189, true, (9787/62500)⟩, ⟨147, true, (118049/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨259, true, (441/4000)⟩, ⟨359, true, (6969/62500)⟩, ⟨48, true, (105237/1000000)⟩, ⟨357, true, (27377/250000)⟩, ⟨389, true, (3137/20000)⟩, ⟨358, true, (24679/200000)⟩, ⟨268, true, (158203/1000000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨69, true, (158169/1000000)⟩, ⟨56, true, (158169/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 98, 100, 101, 103, 104, 105, 106, 109, 110, 112, 114, 115, 119, 122, 124, 127, 128, 129, 134, 137, 140, 141, 142, 144, 145, 146, 149] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [114, 105, 36], ⟨28, true, (344203/1000000)⟩⟩, ⟨.polynomial 48, [115, 40, 98], ⟨29, true, (344169/1000000)⟩⟩, ⟨.polynomial 49, [112, 23, 15], ⟨34, true, (348869/1000000)⟩⟩, ⟨.polynomial 50, [113, 109, 15], ⟨37, true, (149499/500000)⟩⟩, ⟨.polynomial 51, [114, 109, 15], ⟨38, true, (324283/1000000)⟩⟩, ⟨.polynomial 52, [113, 21, 33], ⟨14, true, (344701/1000000)⟩⟩, ⟨.polynomial 53, [16, 26, 88], ⟨58, true, (16067/40000)⟩⟩, ⟨.polynomial 54, [23, 27, 86], ⟨18, true, (35363/100000)⟩⟩]
def state6 : List Endpoint := [⟨18, true, (35363/100000)⟩, ⟨58, true, (16067/40000)⟩, ⟨14, true, (344701/1000000)⟩, ⟨38, true, (324283/1000000)⟩, ⟨37, true, (149499/500000)⟩, ⟨34, true, (348869/1000000)⟩, ⟨29, true, (344169/1000000)⟩, ⟨28, true, (344203/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [28, 25, 86], ⟨89, true, (6268/15625)⟩⟩, ⟨.polynomial 56, [32, 110, 42], ⟨235, true, (10219/31250)⟩⟩, ⟨.polynomial 57, [33, 24, 100], ⟨239, true, (343457/1000000)⟩⟩, ⟨.polynomial 58, [18, 112, 20], ⟨245, true, (356511/1000000)⟩⟩, ⟨.polynomial 59, [19, 26, 12], ⟨249, true, (388319/1000000)⟩⟩, ⟨.polynomial 60, [114, 35, 95], ⟨258, true, (349457/1000000)⟩⟩, ⟨.polynomial 61, [114, 112, 33], ⟨127, true, (59799/200000)⟩⟩, ⟨.polynomial 62, [115, 112, 33], ⟨129, true, (324073/1000000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (324073/1000000)⟩, ⟨127, true, (59799/200000)⟩, ⟨258, true, (349457/1000000)⟩, ⟨249, true, (388319/1000000)⟩, ⟨245, true, (356511/1000000)⟩, ⟨239, true, (343457/1000000)⟩, ⟨235, true, (10219/31250)⟩, ⟨89, true, (6268/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [1, 69, 95], ⟨278, false, (84287/200000)⟩⟩, ⟨.polynomial 64, [39, 31, 95], ⟨289, true, (191207/500000)⟩⟩, ⟨.polynomial 65, [30, 108, 24], ⟨369, true, (38323/125000)⟩⟩, ⟨.polynomial 66, [47, 106, 38], ⟨146, true, (81011/250000)⟩⟩, ⟨.polynomial 67, [39, 99, 25], ⟨168, true, (306869/1000000)⟩⟩, ⟨.polynomial 68, [17, 91], ⟨78, true, (65893/500000)⟩⟩, ⟨.polynomial 69, [16, 90], ⟨15, true, (28051/250000)⟩⟩, ⟨.polynomial 70, [27, 24], ⟨478, false, (397269/1000000)⟩⟩]
def state8 : List Endpoint := [⟨478, false, (397269/1000000)⟩, ⟨15, true, (28051/250000)⟩, ⟨78, true, (65893/500000)⟩, ⟨168, true, (306869/1000000)⟩, ⟨146, true, (81011/250000)⟩, ⟨369, true, (38323/125000)⟩, ⟨289, true, (191207/500000)⟩, ⟨278, false, (84287/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [67, 0], ⟨468, false, (17459/50000)⟩⟩, ⟨.polynomial 72, [10, 77], ⟨279, true, (6591/50000)⟩⟩, ⟨.polynomial 73, [28], ⟨134, false, (432607/500000)⟩⟩, ⟨.polynomial 74, [30], ⟨135, false, (214143/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [104, 65, 49, 142, 23, 131, 123], ⟨368, true, (36507/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [104, 44, 69, 143, 136, 13, 112], ⟨169, true, (9123/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [104, 66, 135, 144, 138, 37, 116], ⟨467, true, (105457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,9, false⟩, [105, 67, 136, 145, 55, 61, 111], ⟨569, true, (50107/500000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (50107/500000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨169, true, (9123/62500)⟩, ⟨368, true, (36507/250000)⟩, ⟨135, false, (214143/250000)⟩, ⟨134, false, (432607/500000)⟩, ⟨279, true, (6591/50000)⟩, ⟨468, false, (17459/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,8, true⟩, [105, 129, 71, 146, 64, 58, 117], ⟨468, true, (49723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [106, 130, 72, 147, 43, 134, 114], ⟨567, true, (107653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [105, 67, 44, 30, 143, 58], ⟨79, true, (182943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [105, 6, 140, 145, 147, 28], ⟨56, true, (178111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,1, true⟩, [106, 7, 141, 146, 147, 28], ⟨16, true, (102839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [107, 8, 142, 147, 146, 28], ⟨69, true, (89013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [108, 9, 143, 148, 109, 73], ⟨356, false, (564869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [109, 10, 144, 149, 108, 73], ⟨369, false, (133043/250000)⟩⟩]
def state10 : List Endpoint := [⟨369, false, (133043/250000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨69, true, (89013/500000)⟩, ⟨16, true, (102839/1000000)⟩, ⟨56, true, (178111/1000000)⟩, ⟨79, true, (182943/1000000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨468, true, (49723/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨369, false, (133043/250000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨69, true, (89013/500000)⟩, ⟨16, true, (102839/1000000)⟩, ⟨56, true, (178111/1000000)⟩, ⟨79, true, (182943/1000000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨468, true, (49723/500000)⟩, ⟨569, true, (50107/500000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨169, true, (9123/62500)⟩, ⟨368, true, (36507/250000)⟩, ⟨135, false, (214143/250000)⟩, ⟨134, false, (432607/500000)⟩, ⟨279, true, (6591/50000)⟩, ⟨468, false, (17459/50000)⟩, ⟨15, true, (28051/250000)⟩, ⟨78, true, (65893/500000)⟩, ⟨168, true, (306869/1000000)⟩, ⟨146, true, (81011/250000)⟩, ⟨369, true, (38323/125000)⟩, ⟨289, true, (191207/500000)⟩, ⟨278, false, (84287/200000)⟩, ⟨127, true, (59799/200000)⟩, ⟨258, true, (349457/1000000)⟩, ⟨249, true, (388319/1000000)⟩, ⟨245, true, (356511/1000000)⟩, ⟨239, true, (343457/1000000)⟩, ⟨235, true, (10219/31250)⟩, ⟨14, true, (344701/1000000)⟩, ⟨37, true, (149499/500000)⟩, ⟨34, true, (348869/1000000)⟩, ⟨29, true, (344169/1000000)⟩, ⟨28, true, (344203/1000000)⟩, ⟨145, true, (67393/500000)⟩, ⟨345, true, (35857/250000)⟩, ⟨247, true, (33703/200000)⟩, ⟨157, true, (132971/1000000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨367, true, (56499/500000)⟩, ⟨256, true, (25719/250000)⟩, ⟨17, true, (33413/250000)⟩, ⟨167, true, (22599/200000)⟩, ⟨46, true, (10533/100000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨248, true, (27187/250000)⟩, ⟨189, true, (9787/62500)⟩, ⟨147, true, (118049/1000000)⟩, ⟨149, true, (122233/1000000)⟩, ⟨359, true, (6969/62500)⟩, ⟨358, true, (24679/200000)⟩, ⟨246, true, (158203/1000000)⟩, ⟨234, true, (111243/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨249, false, (10649824243/12500000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨235, false, (334619/500000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨23, false, (183862098073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (739975193/1562500000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (380011681/800000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 34, 36, 37, 38, 39, 42, 43, 47, 48, 50, 52, 55, 56, 59, 61, 64, 65, 66, 67, 68, 69, 71, 75, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 118, 119, 120, 123, 124, 125, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 155, 156] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [83, 11, 112, 117, 16, 100, 93], ⟨156, true, (190451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, false⟩, [83, 98, 6, 31, 123, 28], ⟨237, true, (16843/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [84, 99, 7, 32, 34, 74], ⟨279, false, (4891/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,4, false⟩, [85, 100, 8, 33, 34, 104], ⟨347, true, (24653/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [86, 101, 9, 34, 122, 54], ⟨357, true, (59227/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [85, 53, 46, 120, 38, 51, 111], ⟨278, true, (27611/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [86, 54, 47, 121, 118, 13, 24], ⟨678, true, (121301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 6,9, true⟩, [82, 2, 115, 5, 111, 27, 15], ⟨679, true, (31033/250000)⟩⟩]
def state11 : List Endpoint := [⟨679, true, (31033/250000)⟩, ⟨678, true, (121301/1000000)⟩, ⟨278, true, (27611/125000)⟩, ⟨357, true, (59227/500000)⟩, ⟨347, true, (24653/200000)⟩, ⟨279, false, (4891/15625)⟩, ⟨237, true, (16843/125000)⟩, ⟨156, true, (190451/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,2, true⟩, [80, 105, 22, 6, 96, 94], ⟨27, false, (2789/6250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [81, 106, 23, 7, 35, 44, 104], ⟨457, true, (139551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [82, 107, 24, 8, 34, 61, 101], ⟨578, true, (1077/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, true⟩, [81, 30, 118, 63, 82, 70], ⟨456, false, (578869/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [78, 102, 6, 35, 121, 57], ⟨147, true, (61457/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [79, 103, 7, 36, 38, 62, 107], ⟨479, true, (67351/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,9, false⟩, [79, 24, 118, 121, 100, 128], ⟨69, false, (182369/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [80, 25, 119, 122, 126, 42], ⟨236, true, (101207/1000000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (101207/1000000)⟩, ⟨69, false, (182369/500000)⟩, ⟨479, true, (67351/500000)⟩, ⟨147, true, (61457/500000)⟩, ⟨456, false, (578869/1000000)⟩, ⟨578, true, (1077/8000)⟩, ⟨457, true, (139551/1000000)⟩, ⟨27, false, (2789/6250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [81, 26, 120, 123, 125, 41], ⟨246, true, (175977/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [82, 27, 121, 124, 123, 38], ⟨268, true, (175017/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [83, 28, 122, 125, 71, 121, 119], ⟨346, true, (5939/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [84, 29, 123, 126, 89, 68], ⟨146, false, (113567/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [85, 30, 124, 127, 89, 77], ⟨469, false, (131243/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [86, 31, 125, 128, 89, 113], ⟨156, false, (271081/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 1,8, false⟩, [87, 32, 126, 129, 88, 69], ⟨168, false, (523453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 10, 121, 19, 73, 118, 115], ⟨579, true, (23907/250000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (23907/250000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨156, false, (271081/500000)⟩, ⟨469, false, (131243/200000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (5939/31250)⟩, ⟨268, true, (175017/1000000)⟩, ⟨246, true, (175977/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 61, 122, 19, 126, 120, 69], ⟨478, true, (9653/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [26, 31, 64, 20, 141, 69, 27], ⟨79, true, (14669/62500)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [26, 18, 123, 65, 143, 11], ⟨67, false, (194229/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [15, 33, 36, 17, 56, 43, 30], ⟨17, true, (37381/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [16, 34, 37, 18, 81, 56, 12], ⟨237, true, (144209/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,8, false⟩, [17, 35, 38, 19, 87, 44], ⟨478, false, (318439/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [10, 72, 39, 17, 76, 136, 12], ⟨278, true, (28973/125000)⟩⟩, ⟨.polynomial 75, [144, 37], ⟨35, true, (707503/1000000)⟩⟩]
def state14 : List Endpoint := [⟨35, true, (707503/1000000)⟩, ⟨278, true, (28973/125000)⟩, ⟨478, false, (318439/1000000)⟩, ⟨237, true, (144209/1000000)⟩, ⟨17, true, (37381/250000)⟩, ⟨67, false, (194229/1000000)⟩, ⟨79, true, (14669/62500)⟩, ⟨478, true, (9653/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨35, true, (707503/1000000)⟩, ⟨278, true, (28973/125000)⟩, ⟨478, false, (318439/1000000)⟩, ⟨237, true, (144209/1000000)⟩, ⟨17, true, (37381/250000)⟩, ⟨67, false, (194229/1000000)⟩, ⟨79, true, (14669/62500)⟩, ⟨478, true, (9653/100000)⟩, ⟨579, true, (23907/250000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨156, false, (271081/500000)⟩, ⟨469, false, (131243/200000)⟩, ⟨146, false, (113567/200000)⟩, ⟨346, true, (5939/31250)⟩, ⟨246, true, (175977/1000000)⟩, ⟨236, true, (101207/1000000)⟩, ⟨69, false, (182369/500000)⟩, ⟨479, true, (67351/500000)⟩, ⟨147, true, (61457/500000)⟩, ⟨578, true, (1077/8000)⟩, ⟨457, true, (139551/1000000)⟩, ⟨27, false, (2789/6250)⟩, ⟨679, true, (31033/250000)⟩, ⟨678, true, (121301/1000000)⟩, ⟨357, true, (59227/500000)⟩, ⟨279, false, (4891/15625)⟩, ⟨156, true, (190451/1000000)⟩, ⟨356, false, (564869/1000000)⟩, ⟨16, true, (102839/1000000)⟩, ⟨56, true, (178111/1000000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨569, true, (50107/500000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨169, true, (9123/62500)⟩, ⟨368, true, (36507/250000)⟩, ⟨279, true, (6591/50000)⟩, ⟨468, false, (17459/50000)⟩, ⟨78, true, (65893/500000)⟩, ⟨278, false, (84287/200000)⟩, ⟨127, true, (59799/200000)⟩, ⟨37, true, (149499/500000)⟩, ⟨145, true, (67393/500000)⟩, ⟨345, true, (35857/250000)⟩, ⟨247, true, (33703/200000)⟩, ⟨57, true, (181697/1000000)⟩, ⟨367, true, (56499/500000)⟩, ⟨256, true, (25719/250000)⟩, ⟨46, true, (10533/100000)⟩, ⟨59, true, (108567/1000000)⟩, ⟨148, true, (118531/1000000)⟩, ⟨359, true, (6969/62500)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨58, false, (52937752401/62500000000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨34, false, (82442468053/100000000000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (510786070349/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (51072963537/220000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 29, 31, 33, 35, 36, 38, 40, 41, 42, 43, 46, 47, 49, 54, 55, 62, 66, 67, 68, 70, 71, 72, 75, 76, 77, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 136, 137, 139, 140, 142, 144, 145, 146, 147, 149, 151, 152, 153, 154] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [102, 22], ⟨39, true, (361991/500000)⟩⟩, ⟨.polynomial 76, [98, 33], ⟨124, true, (705307/1000000)⟩⟩, ⟨.polynomial 1, [99, 25], ⟨128, true, (721151/1000000)⟩⟩, ⟨.polynomial 77, [110, 50, 17], ⟨24, true, (374307/1000000)⟩⟩, ⟨.polynomial 78, [111, 33, 50], ⟨25, true, (373987/1000000)⟩⟩, ⟨.polynomial 79, [110, 52, 18], ⟨34, true, (194189/500000)⟩⟩, ⟨.polynomial 80, [111, 34, 99], ⟨13, true, (288839/1000000)⟩⟩, ⟨.polynomial 2, [112, 108, 41], ⟨38, true, (83007/250000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (83007/250000)⟩, ⟨13, true, (288839/1000000)⟩, ⟨34, true, (194189/500000)⟩, ⟨25, true, (373987/1000000)⟩, ⟨24, true, (374307/1000000)⟩, ⟨128, true, (721151/1000000)⟩, ⟨124, true, (705307/1000000)⟩, ⟨39, true, (361991/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [112, 52, 28], ⟨45, true, (51781/125000)⟩⟩, ⟨.polynomial 82, [113, 13, 27], ⟨14, true, (182719/500000)⟩⟩, ⟨.polynomial 83, [54, 47, 29], ⟨58, true, (112027/250000)⟩⟩, ⟨.polynomial 84, [15, 48, 95], ⟨18, true, (37431/100000)⟩⟩, ⟨.polynomial 85, [49, 18, 95], ⟨89, true, (45949/100000)⟩⟩, ⟨.polynomial 86, [16, 112, 37], ⟨235, true, (355663/1000000)⟩⟩, ⟨.polynomial 87, [29, 112, 107], ⟨123, true, (287207/1000000)⟩⟩, ⟨.polynomial 88, [18, 50, 106], ⟨239, true, (369029/1000000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (369029/1000000)⟩, ⟨123, true, (287207/1000000)⟩, ⟨235, true, (355663/1000000)⟩, ⟨89, true, (45949/100000)⟩, ⟨18, true, (37431/100000)⟩, ⟨58, true, (112027/250000)⟩, ⟨14, true, (182719/500000)⟩, ⟨45, true, (51781/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [59, 51, 33], ⟨249, true, (435037/1000000)⟩⟩, ⟨.polynomial 90, [63, 115, 43], ⟨125, true, (386327/1000000)⟩⟩, ⟨.polynomial 91, [117, 19, 37], ⟨258, true, (459409/1000000)⟩⟩, ⟨.polynomial 92, [82, 20, 103], ⟨127, false, (244323/500000)⟩⟩, ⟨.polynomial 4, [118, 116, 53], ⟨129, true, (5187/15625)⟩⟩, ⟨.polynomial 93, [22, 56, 104], ⟨289, true, (114151/250000)⟩⟩, ⟨.polynomial 94, [67, 113, 44], ⟨369, true, (33013/100000)⟩⟩, ⟨.polynomial 95, [43, 55, 53], ⟨456, true, (352661/1000000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (352661/1000000)⟩, ⟨369, true, (33013/100000)⟩, ⟨289, true, (114151/250000)⟩, ⟨129, true, (5187/15625)⟩, ⟨127, false, (244323/500000)⟩, ⟨258, true, (459409/1000000)⟩, ⟨125, true, (386327/1000000)⟩, ⟨249, true, (435037/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 96, [54, 43, 47], ⟨568, true, (363579/1000000)⟩⟩, ⟨.polynomial 97, [48, 47, 108], ⟨689, true, (338433/1000000)⟩⟩, ⟨.polynomial 98, [19, 127, 131, 14, 104], ⟨16, true, (539/5000)⟩⟩, ⟨.polynomial 6, [132, 14, 26, 128, 105], ⟨69, true, (192383/1000000)⟩⟩, ⟨.polynomial 99, [13, 124, 12, 126, 90], ⟨236, true, (106699/1000000)⟩⟩, ⟨.polynomial 8, [27, 125, 12, 127, 91], ⟨246, true, (46353/250000)⟩⟩, ⟨.polynomial 9, [128, 8, 27, 126, 92], ⟨268, true, (95747/500000)⟩⟩, ⟨.polynomial 10, [31, 126, 23, 73, 111], ⟨358, true, (68787/500000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (68787/500000)⟩, ⟨268, true, (95747/500000)⟩, ⟨246, true, (46353/250000)⟩, ⟨236, true, (106699/1000000)⟩, ⟨69, true, (192383/1000000)⟩, ⟨16, true, (539/5000)⟩, ⟨689, true, (338433/1000000)⟩, ⟨568, true, (363579/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 11, [24, 126, 31, 127, 112], ⟨389, true, (35033/200000)⟩⟩, ⟨.polynomial 12, [33, 124, 73, 83, 110], ⟨357, true, (59987/500000)⟩⟩, ⟨.polynomial 100, [32, 66, 4, 52, 46], ⟨247, true, (85561/500000)⟩⟩, ⟨.polynomial 101, [35, 125, 26, 3, 108], ⟨345, true, (72483/500000)⟩⟩, ⟨.polynomial 15, [36, 125, 84, 0, 112], ⟨359, true, (14771/125000)⟩⟩, ⟨.polynomial 17, [35, 123, 16, 78, 102], ⟨149, true, (16701/125000)⟩⟩, ⟨.polynomial 18, [36, 122, 77, 87, 101], ⟨147, true, (124207/1000000)⟩⟩, ⟨.polynomial 19, [36, 125, 18, 126, 104], ⟨189, true, (174541/1000000)⟩⟩]
def state19 : List Endpoint := [⟨189, true, (174541/1000000)⟩, ⟨147, true, (124207/1000000)⟩, ⟨149, true, (16701/125000)⟩, ⟨359, true, (14771/125000)⟩, ⟨345, true, (72483/500000)⟩, ⟨247, true, (85561/500000)⟩, ⟨357, true, (59987/500000)⟩, ⟨389, true, (35033/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 102, [145, 14, 141, 17, 56], ⟨368, true, (42617/250000)⟩⟩, ⟨.polynomial 103, [147, 125, 78, 80, 79], ⟨17, true, (77533/500000)⟩⟩, ⟨.polynomial 104, [34, 132, 31, 137, 101], ⟨48, true, (72309/500000)⟩⟩, ⟨.polynomial 21, [143, 92, 40, 138, 101], ⟨248, true, (56587/500000)⟩⟩, ⟨.polynomial 22, [0, 131, 41, 134, 108], ⟨148, true, (123221/1000000)⟩⟩, ⟨.polynomial 105, [140, 20, 4, 135, 81], ⟨358, true, (142237/1000000)⟩⟩, ⟨.polynomial 23, [45, 132, 149, 9, 103], ⟨59, true, (113507/1000000)⟩⟩, ⟨.polynomial 106, [30, 133, 26, 136, 101], ⟨259, true, (4459/31250)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (4459/31250)⟩, ⟨59, true, (113507/1000000)⟩, ⟨358, true, (142237/1000000)⟩, ⟨148, true, (123221/1000000)⟩, ⟨248, true, (56587/500000)⟩, ⟨48, true, (72309/500000)⟩, ⟨17, true, (77533/500000)⟩, ⟨368, true, (42617/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨259, true, (4459/31250)⟩, ⟨59, true, (113507/1000000)⟩, ⟨358, true, (142237/1000000)⟩, ⟨148, true, (123221/1000000)⟩, ⟨248, true, (56587/500000)⟩, ⟨48, true, (72309/500000)⟩, ⟨17, true, (77533/500000)⟩, ⟨189, true, (174541/1000000)⟩, ⟨147, true, (124207/1000000)⟩, ⟨149, true, (16701/125000)⟩, ⟨359, true, (14771/125000)⟩, ⟨247, true, (85561/500000)⟩, ⟨357, true, (59987/500000)⟩, ⟨389, true, (35033/200000)⟩, ⟨268, true, (95747/500000)⟩, ⟨246, true, (46353/250000)⟩, ⟨236, true, (106699/1000000)⟩, ⟨69, true, (192383/1000000)⟩, ⟨16, true, (539/5000)⟩, ⟨568, true, (363579/1000000)⟩, ⟨456, true, (352661/1000000)⟩, ⟨289, true, (114151/250000)⟩, ⟨129, true, (5187/15625)⟩, ⟨127, false, (244323/500000)⟩, ⟨258, true, (459409/1000000)⟩, ⟨125, true, (386327/1000000)⟩, ⟨249, true, (435037/1000000)⟩, ⟨239, true, (369029/1000000)⟩, ⟨235, true, (355663/1000000)⟩, ⟨89, true, (45949/100000)⟩, ⟨18, true, (37431/100000)⟩, ⟨58, true, (112027/250000)⟩, ⟨14, true, (182719/500000)⟩, ⟨45, true, (51781/125000)⟩, ⟨38, true, (83007/250000)⟩, ⟨34, true, (194189/500000)⟩, ⟨25, true, (373987/1000000)⟩, ⟨24, true, (374307/1000000)⟩, ⟨128, true, (721151/1000000)⟩, ⟨124, true, (705307/1000000)⟩, ⟨39, true, (361991/500000)⟩, ⟨35, true, (707503/1000000)⟩, ⟨278, true, (28973/125000)⟩, ⟨478, false, (318439/1000000)⟩, ⟨67, false, (194229/1000000)⟩, ⟨79, true, (14669/62500)⟩, ⟨478, true, (9653/100000)⟩, ⟨579, true, (23907/250000)⟩, ⟨168, false, (523453/1000000)⟩, ⟨156, false, (271081/500000)⟩, ⟨469, false, (131243/200000)⟩, ⟨146, false, (113567/200000)⟩, ⟨69, false, (182369/500000)⟩, ⟨578, true, (1077/8000)⟩, ⟨457, true, (139551/1000000)⟩, ⟨27, false, (2789/6250)⟩, ⟨679, true, (31033/250000)⟩, ⟨678, true, (121301/1000000)⟩, ⟨279, false, (4891/15625)⟩, ⟨356, false, (564869/1000000)⟩, ⟨567, true, (107653/1000000)⟩, ⟨569, true, (50107/500000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨127, true, (59799/200000)⟩, ⟨37, true, (149499/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 64, 67, 68, 69, 70, 71, 73, 75, 78, 79, 80, 87, 88, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 129, 130, 132, 133, 134, 136, 137, 138, 139, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 107, [61, 118, 105, 41, 0, 114, 90], ⟨256, true, (21393/200000)⟩⟩, ⟨.polynomial 24, [29, 114, 13, 38, 109, 36, 90], ⟨237, true, (82683/500000)⟩⟩, ⟨.polynomial 26, [41, 112, 5, 118, 6, 20, 79], ⟨46, true, (27431/250000)⟩⟩, ⟨.polynomial 27, [6, 118, 41, 116, 7, 9, 83], ⟨78, true, (136631/1000000)⟩⟩, ⟨.polynomial 108, [29, 114, 111, 35, 3, 34, 98], ⟨156, true, (208669/1000000)⟩⟩, ⟨.polynomial 28, [112, 1, 111, 35, 68, 115, 99], ⟨167, true, (133609/1000000)⟩⟩, ⟨.polynomial 29, [113, 35, 111, 36, 28, 116, 100], ⟨169, true, (48077/250000)⟩⟩, ⟨.polynomial 31, [39, 115, 15, 43, 120, 32, 88], ⟨17, true, (171253/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (171253/1000000)⟩, ⟨169, true, (48077/250000)⟩, ⟨167, true, (133609/1000000)⟩, ⟨156, true, (208669/1000000)⟩, ⟨78, true, (136631/1000000)⟩, ⟨46, true, (27431/250000)⟩, ⟨237, true, (82683/500000)⟩, ⟨256, true, (21393/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 109, [121, 46, 54, 125, 13, 71, 88], ⟨78, true, (136963/1000000)⟩⟩, ⟨.polynomial 32, [50, 114, 19, 125, 10, 25, 99], ⟨256, true, (107583/1000000)⟩⟩, ⟨.polynomial 33, [20, 125, 11, 8, 50, 118, 102], ⟨279, true, (6869/50000)⟩⟩, ⟨.polynomial 110, [108, 22, 20, 119, 110, 74, 69], ⟨145, true, (179367/1000000)⟩⟩, ⟨.polynomial 34, [47, 117, 9, 39, 126, 38, 105], ⟨346, true, (207971/1000000)⟩⟩, ⟨.polynomial 35, [127, 2, 124, 40, 77, 118, 106], ⟨367, true, (133063/1000000)⟩⟩, ⟨.polynomial 36, [128, 35, 124, 41, 48, 119, 107], ⟨368, true, (9563/50000)⟩⟩, ⟨.polynomial 37, [51, 116, 123, 55, 130, 25, 97], ⟨57, true, (201841/1000000)⟩⟩]
def state22 : List Endpoint := [⟨57, true, (201841/1000000)⟩, ⟨368, true, (9563/50000)⟩, ⟨367, true, (133063/1000000)⟩, ⟨346, true, (207971/1000000)⟩, ⟨145, true, (179367/1000000)⟩, ⟨279, true, (6869/50000)⟩, ⟨256, true, (107583/1000000)⟩, ⟨78, true, (136963/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 111, [31, 111, 78, 54, 122, 19, 64], ⟨247, true, (200119/1000000)⟩⟩, ⟨.polynomial 43, [117, 3, 19, 79, 121, 77, 84], ⟨345, true, (87523/500000)⟩⟩, ⟨.polynomial 46, [53, 65, 0, 63, 51, 119, 110], ⟨479, true, (134703/1000000)⟩⟩, ⟨.polynomial 112, [38, 120, 4, 66, 21, 75, 78], ⟨789, true, (24699/200000)⟩⟩, ⟨.polynomial 47, [136, 130, 34], ⟨28, true, (188747/500000)⟩⟩, ⟨.polynomial 48, [137, 38, 126], ⟨29, true, (378383/1000000)⟩⟩, ⟨.polynomial 49, [136, 19, 9], ⟨34, true, (82139/200000)⟩⟩, ⟨.polynomial 50, [137, 134, 9], ⟨37, true, (319063/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (319063/1000000)⟩, ⟨34, true, (82139/200000)⟩, ⟨29, true, (378383/1000000)⟩, ⟨28, true, (188747/500000)⟩, ⟨789, true, (24699/200000)⟩, ⟨479, true, (134703/1000000)⟩, ⟨345, true, (87523/500000)⟩, ⟨247, true, (200119/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 51, [138, 134, 9], ⟨38, true, (18863/50000)⟩⟩, ⟨.polynomial 113, [138, 9, 79], ⟨45, true, (54299/125000)⟩⟩, ⟨.polynomial 53, [10, 17, 79], ⟨58, true, (473429/1000000)⟩⟩, ⟨.polynomial 114, [71, 137, 94], ⟨78, false, (314809/1000000)⟩⟩, ⟨.polynomial 55, [19, 73, 8], ⟨89, true, (247581/500000)⟩⟩, ⟨.polynomial 56, [27, 137, 41], ⟨235, true, (18917/50000)⟩⟩, ⟨.polynomial 115, [46, 137, 133], ⟨123, true, (292699/1000000)⟩⟩, ⟨.polynomial 57, [29, 20, 132], ⟨239, true, (197873/500000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (197873/500000)⟩, ⟨123, true, (292699/1000000)⟩, ⟨235, true, (18917/50000)⟩, ⟨89, true, (247581/500000)⟩, ⟨78, false, (314809/1000000)⟩, ⟨58, true, (473429/1000000)⟩, ⟨45, true, (54299/125000)⟩, ⟨38, true, (18863/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨239, true, (197873/500000)⟩, ⟨123, true, (292699/1000000)⟩, ⟨235, true, (18917/50000)⟩, ⟨89, true, (247581/500000)⟩, ⟨78, false, (314809/1000000)⟩, ⟨58, true, (473429/1000000)⟩, ⟨45, true, (54299/125000)⟩, ⟨38, true, (18863/50000)⟩, ⟨37, true, (319063/1000000)⟩, ⟨34, true, (82139/200000)⟩, ⟨29, true, (378383/1000000)⟩, ⟨28, true, (188747/500000)⟩, ⟨789, true, (24699/200000)⟩, ⟨479, true, (134703/1000000)⟩, ⟨345, true, (87523/500000)⟩, ⟨247, true, (200119/1000000)⟩, ⟨57, true, (201841/1000000)⟩, ⟨368, true, (9563/50000)⟩, ⟨367, true, (133063/1000000)⟩, ⟨346, true, (207971/1000000)⟩, ⟨145, true, (179367/1000000)⟩, ⟨279, true, (6869/50000)⟩, ⟨256, true, (107583/1000000)⟩, ⟨17, true, (171253/1000000)⟩, ⟨169, true, (48077/250000)⟩, ⟨167, true, (133609/1000000)⟩, ⟨156, true, (208669/1000000)⟩, ⟨46, true, (27431/250000)⟩, ⟨237, true, (82683/500000)⟩, ⟨259, true, (4459/31250)⟩, ⟨59, true, (113507/1000000)⟩, ⟨358, true, (142237/1000000)⟩, ⟨148, true, (123221/1000000)⟩, ⟨248, true, (56587/500000)⟩, ⟨48, true, (72309/500000)⟩, ⟨189, true, (174541/1000000)⟩, ⟨147, true, (124207/1000000)⟩, ⟨359, true, (14771/125000)⟩, ⟨357, true, (59987/500000)⟩, ⟨389, true, (35033/200000)⟩, ⟨268, true, (95747/500000)⟩, ⟨246, true, (46353/250000)⟩, ⟨69, true, (192383/1000000)⟩, ⟨568, true, (363579/1000000)⟩, ⟨456, true, (352661/1000000)⟩, ⟨127, false, (244323/500000)⟩, ⟨258, true, (459409/1000000)⟩, ⟨128, true, (721151/1000000)⟩, ⟨124, true, (705307/1000000)⟩, ⟨39, true, (361991/500000)⟩, ⟨35, true, (707503/1000000)⟩, ⟨278, true, (28973/125000)⟩, ⟨478, false, (318439/1000000)⟩, ⟨79, true, (14669/62500)⟩, ⟨478, true, (9653/100000)⟩, ⟨579, true, (23907/250000)⟩, ⟨156, false, (271081/500000)⟩, ⟨469, false, (131243/200000)⟩, ⟨146, false, (113567/200000)⟩, ⟨69, false, (182369/500000)⟩, ⟨457, true, (139551/1000000)⟩, ⟨27, false, (2789/6250)⟩, ⟨679, true, (31033/250000)⟩, ⟨678, true, (121301/1000000)⟩, ⟨467, true, (105457/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨14, false, (36661/50000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 42, 44, 45, 46, 47, 49, 51, 52, 55, 56, 70, 71, 72, 73, 74, 75, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [15, 107, 60], ⟨245, true, (43267/100000)⟩⟩, ⟨.polynomial 59, [16, 22, 14], ⟨249, true, (236101/500000)⟩⟩, ⟨.polynomial 116, [24, 108, 28], ⟨125, true, (102313/250000)⟩⟩, ⟨.polynomial 61, [109, 108, 28], ⟨127, true, (319609/1000000)⟩⟩, ⟨.polynomial 62, [110, 108, 28], ⟨129, true, (94577/250000)⟩⟩, ⟨.polynomial 63, [1, 82, 100], ⟨278, false, (400821/1000000)⟩⟩, ⟨.polynomial 64, [57, 27, 18], ⟨289, true, (492659/1000000)⟩⟩, ⟨.polynomial 65, [25, 108, 69], ⟨369, true, (70039/200000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (70039/200000)⟩, ⟨289, true, (492659/1000000)⟩, ⟨278, false, (400821/1000000)⟩, ⟨129, true, (94577/250000)⟩, ⟨127, true, (319609/1000000)⟩, ⟨125, true, (102313/250000)⟩, ⟨249, true, (236101/500000)⟩, ⟨245, true, (43267/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [44, 72, 33], ⟨146, true, (363273/1000000)⟩⟩, ⟨.polynomial 66, [67, 73, 34], ⟨147, false, (328769/1000000)⟩⟩, ⟨.polynomial 117, [74, 23, 72], ⟨469, true, (91073/250000)⟩⟩, ⟨.polynomial 67, [36, 106, 74], ⟨168, true, (34791/100000)⟩⟩, ⟨.polynomial 68, [20, 103], ⟨78, true, (14063/100000)⟩⟩, ⟨.polynomial 71, [80, 65], ⟨468, false, (9691/31250)⟩⟩, ⟨.polynomial 118, [16, 95], ⟨234, true, (397/3125)⟩⟩, ⟨.polynomial 72, [11, 91], ⟨279, true, (140909/1000000)⟩⟩]
def state26 : List Endpoint := [⟨279, true, (140909/1000000)⟩, ⟨234, true, (397/3125)⟩, ⟨468, false, (9691/31250)⟩, ⟨78, true, (14063/100000)⟩, ⟨168, true, (34791/100000)⟩, ⟨469, true, (91073/250000)⟩, ⟨147, false, (328769/1000000)⟩, ⟨146, true, (363273/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 119, [11, 61], ⟨179, true, (39521/200000)⟩⟩, ⟨.polynomial 120, [0, 7], ⟨149, true, (134099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [79, 123, 128, 133, 48, 47, 73], ⟨569, true, (109161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [113, 59, 128, 134, 131, 34, 73], ⟨467, true, (27813/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [113, 124, 62, 135, 36, 127, 75], ⟨567, true, (13927/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [113, 59, 37, 29, 55, 124, 121], ⟨478, true, (20029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [113, 39, 131, 135, 72, 27], ⟨56, true, (19197/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [114, 40, 132, 136, 72, 26], ⟨69, true, (99091/500000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (99091/500000)⟩, ⟨56, true, (19197/100000)⟩, ⟨478, true, (20029/200000)⟩, ⟨567, true, (13927/125000)⟩, ⟨467, true, (27813/250000)⟩, ⟨569, true, (109161/1000000)⟩, ⟨149, true, (134099/1000000)⟩, ⟨179, true, (39521/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [115, 41, 133, 137, 116, 55], ⟨356, false, (280903/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, true⟩, [116, 42, 134, 138, 115, 64], ⟨369, false, (105839/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [116, 18, 2, 139, 60, 129, 124], ⟨468, true, (919/8000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [117, 128, 80, 35, 37, 109], ⟨279, false, (146461/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [118, 129, 81, 36, 78, 65], ⟨357, true, (25051/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [119, 130, 82, 37, 35, 43, 128], ⟨457, true, (77363/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [119, 0, 46, 142, 139, 3, 73], ⟨678, true, (33967/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [119, 67, 54, 143, 42, 64, 78], ⟨278, true, (29383/125000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (29383/125000)⟩, ⟨678, true, (33967/250000)⟩, ⟨457, true, (77363/500000)⟩, ⟨357, true, (25051/200000)⟩, ⟨279, false, (146461/500000)⟩, ⟨468, true, (919/8000)⟩, ⟨369, false, (105839/200000)⟩, ⟨356, false, (280903/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨278, true, (29383/125000)⟩, ⟨678, true, (33967/250000)⟩, ⟨357, true, (25051/200000)⟩, ⟨279, false, (146461/500000)⟩, ⟨468, true, (919/8000)⟩, ⟨369, false, (105839/200000)⟩, ⟨356, false, (280903/500000)⟩, ⟨69, true, (99091/500000)⟩, ⟨56, true, (19197/100000)⟩, ⟨478, true, (20029/200000)⟩, ⟨567, true, (13927/125000)⟩, ⟨467, true, (27813/250000)⟩, ⟨569, true, (109161/1000000)⟩, ⟨149, true, (134099/1000000)⟩, ⟨279, true, (140909/1000000)⟩, ⟨234, true, (397/3125)⟩, ⟨468, false, (9691/31250)⟩, ⟨78, true, (14063/100000)⟩, ⟨168, true, (34791/100000)⟩, ⟨469, true, (91073/250000)⟩, ⟨146, true, (363273/1000000)⟩, ⟨289, true, (492659/1000000)⟩, ⟨278, false, (400821/1000000)⟩, ⟨129, true, (94577/250000)⟩, ⟨127, true, (319609/1000000)⟩, ⟨125, true, (102313/250000)⟩, ⟨249, true, (236101/500000)⟩, ⟨245, true, (43267/100000)⟩, ⟨239, true, (197873/500000)⟩, ⟨123, true, (292699/1000000)⟩, ⟨235, true, (18917/50000)⟩, ⟨78, false, (314809/1000000)⟩, ⟨38, true, (18863/50000)⟩, ⟨37, true, (319063/1000000)⟩, ⟨34, true, (82139/200000)⟩, ⟨789, true, (24699/200000)⟩, ⟨345, true, (87523/500000)⟩, ⟨247, true, (200119/1000000)⟩, ⟨57, true, (201841/1000000)⟩, ⟨367, true, (133063/1000000)⟩, ⟨346, true, (207971/1000000)⟩, ⟨145, true, (179367/1000000)⟩, ⟨256, true, (107583/1000000)⟩, ⟨17, true, (171253/1000000)⟩, ⟨169, true, (48077/250000)⟩, ⟨167, true, (133609/1000000)⟩, ⟨46, true, (27431/250000)⟩, ⟨237, true, (82683/500000)⟩, ⟨259, true, (4459/31250)⟩, ⟨59, true, (113507/1000000)⟩, ⟨358, true, (142237/1000000)⟩, ⟨148, true, (123221/1000000)⟩, ⟨248, true, (56587/500000)⟩, ⟨189, true, (174541/1000000)⟩, ⟨147, true, (124207/1000000)⟩, ⟨359, true, (14771/125000)⟩, ⟨268, true, (95747/500000)⟩, ⟨246, true, (46353/250000)⟩, ⟨456, true, (352661/1000000)⟩, ⟨258, true, (459409/1000000)⟩, ⟨128, true, (721151/1000000)⟩, ⟨124, true, (705307/1000000)⟩, ⟨39, true, (361991/500000)⟩, ⟨156, false, (271081/500000)⟩, ⟨469, false, (131243/200000)⟩, ⟨69, false, (182369/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨458, false, (51108008553/125000000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 39, 40, 41, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 72, 73, 76, 78, 79, 80, 81, 88, 89, 91, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [83, 101, 14, 47, 27, 36, 99], ⟨457, true, (39369/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [84, 102, 15, 48, 60, 51, 97], ⟨578, true, (38571/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [84, 1, 109, 39, 106, 21, 14], ⟨679, true, (13489/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, true⟩, [84, 23, 109, 60, 85, 74], ⟨456, false, (287021/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [85, 58, 28, 41, 52, 103, 101], ⟨579, true, (50043/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [83, 23, 61, 111, 53, 102, 101], ⟨569, true, (114251/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [84, 101, 6, 30, 67, 57], ⟨147, true, (129053/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [85, 102, 7, 31, 33, 20, 105], ⟨479, true, (148231/1000000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (148231/1000000)⟩, ⟨147, true, (129053/1000000)⟩, ⟨569, true, (114251/1000000)⟩, ⟨579, true, (50043/500000)⟩, ⟨456, false, (287021/500000)⟩, ⟨679, true, (13489/100000)⟩, ⟨578, true, (38571/250000)⟩, ⟨457, true, (39369/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,3, false⟩, [85, 52, 112, 114, 37, 36], ⟨236, true, (1749/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [86, 53, 113, 115, 70, 35], ⟨246, true, (95727/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [87, 54, 114, 116, 70, 31], ⟨268, true, (197357/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [88, 55, 115, 117, 92, 24], ⟨146, false, (113181/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 1,8, false⟩, [89, 56, 116, 118, 90, 65], ⟨168, false, (104107/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [19, 23, 52, 15, 75, 62, 20], ⟨79, true, (253453/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [19, 11, 115, 53, 127, 79], ⟨67, false, (45991/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [20, 12, 116, 54, 51, 73, 114], ⟨457, true, (31909/200000)⟩⟩]
def state30 : List Endpoint := [⟨457, true, (31909/200000)⟩, ⟨67, false, (45991/250000)⟩, ⟨79, true, (253453/1000000)⟩, ⟨168, false, (104107/200000)⟩, ⟨146, false, (113181/200000)⟩, ⟨268, true, (197357/1000000)⟩, ⟨246, true, (95727/500000)⟩, ⟨236, true, (1749/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [12, 26, 27, 0, 31, 46, 7], ⟨237, true, (166497/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,8, false⟩, [13, 27, 28, 1, 87, 33], ⟨478, false, (151031/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [6, 63, 29, 11, 70, 78, 7], ⟨278, true, (125947/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 5,1, true⟩, [83, 16, 11, 30, 90, 82, 116], ⟨157, false, (430949/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [7, 21, 115, 65, 61, 78, 120], ⟨457, true, (80967/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,9, false⟩, [8, 22, 116, 66, 34, 40, 119], ⟨479, true, (152197/1000000)⟩⟩, ⟨.polynomial 75, [132, 32], ⟨35, true, (355633/500000)⟩⟩, ⟨.polynomial 0, [133, 20], ⟨39, true, (36737/50000)⟩⟩]
def state31 : List Endpoint := [⟨39, true, (36737/50000)⟩, ⟨35, true, (355633/500000)⟩, ⟨479, true, (152197/1000000)⟩, ⟨457, true, (80967/500000)⟩, ⟨157, false, (430949/1000000)⟩, ⟨278, true, (125947/500000)⟩, ⟨478, false, (151031/500000)⟩, ⟨237, true, (166497/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨39, true, (36737/50000)⟩, ⟨35, true, (355633/500000)⟩, ⟨479, true, (152197/1000000)⟩, ⟨457, true, (80967/500000)⟩, ⟨157, false, (430949/1000000)⟩, ⟨278, true, (125947/500000)⟩, ⟨478, false, (151031/500000)⟩, ⟨237, true, (166497/1000000)⟩, ⟨67, false, (45991/250000)⟩, ⟨79, true, (253453/1000000)⟩, ⟨168, false, (104107/200000)⟩, ⟨146, false, (113181/200000)⟩, ⟨246, true, (95727/500000)⟩, ⟨147, true, (129053/1000000)⟩, ⟨569, true, (114251/1000000)⟩, ⟨579, true, (50043/500000)⟩, ⟨679, true, (13489/100000)⟩, ⟨578, true, (38571/250000)⟩, ⟨678, true, (33967/250000)⟩, ⟨357, true, (25051/200000)⟩, ⟨279, false, (146461/500000)⟩, ⟨468, true, (919/8000)⟩, ⟨369, false, (105839/200000)⟩, ⟨56, true, (19197/100000)⟩, ⟨478, true, (20029/200000)⟩, ⟨567, true, (13927/125000)⟩, ⟨467, true, (27813/250000)⟩, ⟨279, true, (140909/1000000)⟩, ⟨468, false, (9691/31250)⟩, ⟨78, true, (14063/100000)⟩, ⟨278, false, (400821/1000000)⟩, ⟨129, true, (94577/250000)⟩, ⟨127, true, (319609/1000000)⟩, ⟨125, true, (102313/250000)⟩, ⟨78, false, (314809/1000000)⟩, ⟨38, true, (18863/50000)⟩, ⟨37, true, (319063/1000000)⟩, ⟨34, true, (82139/200000)⟩, ⟨789, true, (24699/200000)⟩, ⟨247, true, (200119/1000000)⟩, ⟨57, true, (201841/1000000)⟩, ⟨367, true, (133063/1000000)⟩, ⟨346, true, (207971/1000000)⟩, ⟨145, true, (179367/1000000)⟩, ⟨256, true, (107583/1000000)⟩, ⟨17, true, (171253/1000000)⟩, ⟨46, true, (27431/250000)⟩, ⟨59, true, (113507/1000000)⟩, ⟨248, true, (56587/500000)⟩, ⟨359, true, (14771/125000)⟩, ⟨469, false, (131243/200000)⟩, ⟨69, false, (182369/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨125, false, (20645771637/25000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 32, 33, 34, 35, 38, 40, 41, 46, 47, 48, 49, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 70, 73, 76, 79, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 76, [90, 26], ⟨124, true, (355551/500000)⟩⟩, ⟨.polynomial 1, [91, 19], ⟨128, true, (367859/500000)⟩⟩, ⟨.polynomial 77, [102, 48, 14], ⟨24, true, (197089/500000)⟩⟩, ⟨.polynomial 78, [103, 26, 47], ⟨25, true, (392553/1000000)⟩⟩, ⟨.polynomial 81, [101, 44, 7], ⟨45, true, (18271/40000)⟩⟩, ⟨.polynomial 82, [102, 50, 18], ⟨14, true, (196653/500000)⟩⟩, ⟨.polynomial 83, [46, 35, 23], ⟨58, true, (99351/200000)⟩⟩, ⟨.polynomial 84, [52, 36, 87], ⟨18, true, (404883/1000000)⟩⟩]
def state32 : List Endpoint := [⟨18, true, (404883/1000000)⟩, ⟨58, true, (99351/200000)⟩, ⟨14, true, (196653/500000)⟩, ⟨45, true, (18271/40000)⟩, ⟨25, true, (392553/1000000)⟩, ⟨24, true, (197089/500000)⟩, ⟨128, true, (367859/500000)⟩, ⟨124, true, (355551/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 85, [37, 17, 46], ⟨89, true, (258789/500000)⟩⟩, ⟨.polynomial 86, [16, 101, 28], ⟨235, true, (24047/62500)⟩⟩, ⟨.polynomial 88, [17, 37, 96], ⟨239, true, (200203/500000)⟩⟩, ⟨.polynomial 3, [50, 103, 14], ⟨245, true, (455053/1000000)⟩⟩, ⟨.polynomial 89, [51, 39, 14], ⟨249, true, (19729/40000)⟩⟩, ⟨.polynomial 92, [76, 18, 93], ⟨127, false, (58567/125000)⟩⟩, ⟨.polynomial 93, [19, 41, 52], ⟨289, true, (258149/500000)⟩⟩, ⟨.polynomial 94, [56, 101, 31], ⟨369, true, (360953/1000000)⟩⟩]
def state33 : List Endpoint := [⟨369, true, (360953/1000000)⟩, ⟨289, true, (258149/500000)⟩, ⟨127, false, (58567/125000)⟩, ⟨249, true, (19729/40000)⟩, ⟨245, true, (455053/1000000)⟩, ⟨239, true, (200203/500000)⟩, ⟨235, true, (24047/62500)⟩, ⟨89, true, (258789/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 95, [19, 42, 41], ⟨456, true, (192301/500000)⟩⟩, ⟨.polynomial 96, [42, 34, 35], ⟨568, true, (12549/31250)⟩⟩, ⟨.polynomial 97, [36, 34, 56], ⟨689, true, (394253/1000000)⟩⟩, ⟨.polynomial 5, [20, 113, 117, 12, 95], ⟨56, true, (98187/500000)⟩⟩, ⟨.polynomial 6, [118, 11, 20, 114, 96], ⟨69, true, (8143/40000)⟩⟩, ⟨.polynomial 8, [20, 110, 8, 112, 83], ⟨246, true, (39163/200000)⟩⟩, ⟨.polynomial 9, [113, 7, 20, 111, 84], ⟨268, true, (203569/1000000)⟩⟩, ⟨.polynomial 12, [24, 109, 59, 72, 98], ⟨357, true, (62839/500000)⟩⟩]
def state34 : List Endpoint := [⟨357, true, (62839/500000)⟩, ⟨268, true, (203569/1000000)⟩, ⟨246, true, (39163/200000)⟩, ⟨69, true, (8143/40000)⟩, ⟨56, true, (98187/500000)⟩, ⟨689, true, (394253/1000000)⟩, ⟨568, true, (12549/31250)⟩, ⟨456, true, (192301/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 14, [23, 109, 72, 67, 91], ⟨148, true, (159/1250)⟩⟩, ⟨.polynomial 121, [67, 110, 113, 8, 53], ⟨345, true, (177707/1000000)⟩⟩, ⟨.polynomial 15, [27, 110, 73, 0, 100], ⟨359, true, (125099/1000000)⟩⟩, ⟨.polynomial 17, [26, 109, 58, 70, 92], ⟨149, true, (81123/500000)⟩⟩, ⟨.polynomial 18, [27, 108, 60, 3, 91], ⟨147, true, (131279/1000000)⟩⟩, ⟨.polynomial 102, [127, 10, 123, 13, 80], ⟨368, true, (2407/12500)⟩⟩, ⟨.polynomial 103, [129, 110, 59, 62, 60], ⟨17, true, (176871/1000000)⟩⟩, ⟨.polynomial 104, [66, 116, 24, 119, 90], ⟨48, true, (162021/1000000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (162021/1000000)⟩, ⟨17, true, (176871/1000000)⟩, ⟨368, true, (2407/12500)⟩, ⟨147, true, (131279/1000000)⟩, ⟨149, true, (81123/500000)⟩, ⟨359, true, (125099/1000000)⟩, ⟨345, true, (177707/1000000)⟩, ⟨148, true, (159/1250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 21, [125, 7, 30, 120, 90], ⟨248, true, (58153/500000)⟩⟩, ⟨.polynomial 105, [121, 15, 3, 118, 61], ⟨358, true, (89087/500000)⟩⟩, ⟨.polynomial 23, [34, 116, 130, 7, 91], ⟨59, true, (115891/1000000)⟩⟩, ⟨.polynomial 106, [22, 117, 66, 119, 90], ⟨259, true, (162133/1000000)⟩⟩, ⟨.polynomial 107, [50, 138, 125, 37, 0, 134, 111], ⟨256, true, (111157/1000000)⟩⟩, ⟨.polynomial 122, [129, 37, 52, 139, 1, 73, 114], ⟨279, true, (9329/62500)⟩⟩, ⟨.polynomial 24, [28, 135, 14, 35, 130, 75, 112], ⟨237, true, (2797/15625)⟩⟩, ⟨.polynomial 27, [14, 138, 37, 136, 6, 8, 105], ⟨78, true, (142931/1000000)⟩⟩]
def state36 : List Endpoint := [⟨78, true, (142931/1000000)⟩, ⟨237, true, (2797/15625)⟩, ⟨279, true, (9329/62500)⟩, ⟨256, true, (111157/1000000)⟩, ⟨259, true, (162133/1000000)⟩, ⟨59, true, (115891/1000000)⟩, ⟨358, true, (89087/500000)⟩, ⟨248, true, (58153/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨78, true, (142931/1000000)⟩, ⟨237, true, (2797/15625)⟩, ⟨279, true, (9329/62500)⟩, ⟨256, true, (111157/1000000)⟩, ⟨259, true, (162133/1000000)⟩, ⟨59, true, (115891/1000000)⟩, ⟨358, true, (89087/500000)⟩, ⟨248, true, (58153/500000)⟩, ⟨48, true, (162021/1000000)⟩, ⟨147, true, (131279/1000000)⟩, ⟨149, true, (81123/500000)⟩, ⟨359, true, (125099/1000000)⟩, ⟨148, true, (159/1250)⟩, ⟨357, true, (62839/500000)⟩, ⟨268, true, (203569/1000000)⟩, ⟨246, true, (39163/200000)⟩, ⟨69, true, (8143/40000)⟩, ⟨56, true, (98187/500000)⟩, ⟨456, true, (192301/500000)⟩, ⟨289, true, (258149/500000)⟩, ⟨127, false, (58567/125000)⟩, ⟨249, true, (19729/40000)⟩, ⟨245, true, (455053/1000000)⟩, ⟨239, true, (200203/500000)⟩, ⟨89, true, (258789/500000)⟩, ⟨18, true, (404883/1000000)⟩, ⟨58, true, (99351/200000)⟩, ⟨14, true, (196653/500000)⟩, ⟨45, true, (18271/40000)⟩, ⟨25, true, (392553/1000000)⟩, ⟨128, true, (367859/500000)⟩, ⟨124, true, (355551/500000)⟩, ⟨39, true, (36737/50000)⟩, ⟨35, true, (355633/500000)⟩, ⟨457, true, (80967/500000)⟩, ⟨157, false, (430949/1000000)⟩, ⟨278, true, (125947/500000)⟩, ⟨478, false, (151031/500000)⟩, ⟨67, false, (45991/250000)⟩, ⟨79, true, (253453/1000000)⟩, ⟨168, false, (104107/200000)⟩, ⟨146, false, (113181/200000)⟩, ⟨579, true, (50043/500000)⟩, ⟨679, true, (13489/100000)⟩, ⟨678, true, (33967/250000)⟩, ⟨279, false, (146461/500000)⟩, ⟨468, true, (919/8000)⟩, ⟨369, false, (105839/200000)⟩, ⟨478, true, (20029/200000)⟩, ⟨567, true, (13927/125000)⟩, ⟨467, true, (27813/250000)⟩, ⟨129, true, (94577/250000)⟩, ⟨127, true, (319609/1000000)⟩, ⟨125, true, (102313/250000)⟩, ⟨78, false, (314809/1000000)⟩, ⟨38, true, (18863/50000)⟩, ⟨37, true, (319063/1000000)⟩, ⟨34, true, (82139/200000)⟩, ⟨247, true, (200119/1000000)⟩, ⟨57, true, (201841/1000000)⟩, ⟨469, false, (131243/200000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 55, 56, 58, 60, 61, 62, 64, 65, 66, 71, 72, 73, 74, 75, 76, 77, 79, 80, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 123, [93, 56, 6, 105, 96, 59, 54], ⟨345, true, (206519/1000000)⟩⟩, ⟨.polynomial 108, [54, 103, 100, 27, 4, 26, 88], ⟨156, true, (229287/1000000)⟩⟩, ⟨.polynomial 28, [101, 2, 100, 27, 54, 104, 89], ⟨167, true, (35773/250000)⟩⟩, ⟨.polynomial 29, [102, 27, 100, 28, 54, 105, 90], ⟨169, true, (107289/500000)⟩⟩, ⟨.polynomial 31, [31, 104, 13, 33, 109, 57, 79], ⟨17, true, (37137/200000)⟩⟩, ⟨.polynomial 124, [51, 114, 107, 36, 13, 104, 77], ⟨46, true, (56479/500000)⟩⟩, ⟨.polynomial 109, [111, 36, 54, 115, 14, 58, 80], ⟨78, true, (74357/500000)⟩⟩, ⟨.polynomial 110, [97, 65, 17, 107, 99, 59, 52], ⟨145, true, (5413/25000)⟩⟩]
def state37 : List Endpoint := [⟨145, true, (5413/25000)⟩, ⟨78, true, (74357/500000)⟩, ⟨46, true, (56479/500000)⟩, ⟨17, true, (37137/200000)⟩, ⟨169, true, (107289/500000)⟩, ⟨167, true, (35773/250000)⟩, ⟨156, true, (229287/1000000)⟩, ⟨345, true, (206519/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [65, 105, 2, 31, 114, 29, 94], ⟨346, true, (28711/125000)⟩⟩, ⟨.polynomial 35, [115, 11, 112, 32, 65, 106, 95], ⟨367, true, (71763/500000)⟩⟩, ⟨.polynomial 36, [116, 29, 112, 33, 65, 107, 96], ⟨368, true, (213779/1000000)⟩⟩, ⟨.polynomial 125, [28, 105, 60, 43, 114, 22, 58], ⟨57, true, (105593/500000)⟩⟩, ⟨.polynomial 111, [27, 100, 62, 42, 110, 24, 52], ⟨247, true, (26869/125000)⟩⟩, ⟨.polynomial 126, [35, 101, 5, 49, 66, 61, 87], ⟨578, true, (79137/500000)⟩⟩, ⟨.polynomial 46, [71, 56, 13, 53, 42, 108, 99], ⟨479, true, (156831/1000000)⟩⟩, ⟨.polynomial 127, [21, 54, 41, 109, 70, 57, 100], ⟨789, true, (148971/1000000)⟩⟩]
def state38 : List Endpoint := [⟨789, true, (148971/1000000)⟩, ⟨479, true, (156831/1000000)⟩, ⟨578, true, (79137/500000)⟩, ⟨247, true, (26869/125000)⟩, ⟨57, true, (105593/500000)⟩, ⟨368, true, (213779/1000000)⟩, ⟨367, true, (71763/500000)⟩, ⟨346, true, (28711/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [124, 32, 113], ⟨29, true, (15583/40000)⟩⟩, ⟨.polynomial 49, [123, 11, 8], ⟨34, true, (217823/500000)⟩⟩, ⟨.polynomial 50, [124, 121, 8], ⟨37, true, (164763/500000)⟩⟩, ⟨.polynomial 51, [125, 121, 8], ⟨38, true, (399779/1000000)⟩⟩, ⟨.polynomial 128, [1, 103, 114], ⟨79, false, (80759/200000)⟩⟩, ⟨.polynomial 113, [126, 9, 55], ⟨45, true, (11653/25000)⟩⟩, ⟨.polynomial 53, [10, 15, 8], ⟨58, true, (259087/500000)⟩⟩, ⟨.polynomial 54, [18, 16, 111], ⟨18, true, (427399/1000000)⟩⟩]
def state39 : List Endpoint := [⟨18, true, (427399/1000000)⟩, ⟨58, true, (259087/500000)⟩, ⟨45, true, (11653/25000)⟩, ⟨79, false, (80759/200000)⟩, ⟨38, true, (399779/1000000)⟩, ⟨37, true, (164763/500000)⟩, ⟨34, true, (217823/500000)⟩, ⟨29, true, (15583/40000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 114, [62, 126, 87], ⟨78, false, (9517/31250)⟩⟩, ⟨.polynomial 55, [18, 64, 9], ⟨89, true, (275569/500000)⟩⟩, ⟨.polynomial 57, [27, 28, 120], ⟨239, true, (52659/125000)⟩⟩, ⟨.polynomial 59, [14, 29, 12], ⟨249, true, (521047/1000000)⟩⟩, ⟨.polynomial 116, [31, 127, 26], ⟨125, true, (108361/250000)⟩⟩, ⟨.polynomial 129, [129, 49, 64], ⟨125, false, (161297/200000)⟩⟩, ⟨.polynomial 60, [130, 66, 16], ⟨258, true, (7862/15625)⟩⟩, ⟨.polynomial 61, [130, 129, 28], ⟨127, true, (82273/250000)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (82273/250000)⟩, ⟨258, true, (7862/15625)⟩, ⟨125, false, (161297/200000)⟩, ⟨125, true, (108361/250000)⟩, ⟨249, true, (521047/1000000)⟩, ⟨239, true, (52659/125000)⟩, ⟨89, true, (275569/500000)⟩, ⟨78, false, (9517/31250)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨127, true, (82273/250000)⟩, ⟨258, true, (7862/15625)⟩, ⟨125, false, (161297/200000)⟩, ⟨125, true, (108361/250000)⟩, ⟨249, true, (521047/1000000)⟩, ⟨239, true, (52659/125000)⟩, ⟨89, true, (275569/500000)⟩, ⟨78, false, (9517/31250)⟩, ⟨18, true, (427399/1000000)⟩, ⟨58, true, (259087/500000)⟩, ⟨45, true, (11653/25000)⟩, ⟨79, false, (80759/200000)⟩, ⟨38, true, (399779/1000000)⟩, ⟨37, true, (164763/500000)⟩, ⟨34, true, (217823/500000)⟩, ⟨29, true, (15583/40000)⟩, ⟨789, true, (148971/1000000)⟩, ⟨479, true, (156831/1000000)⟩, ⟨578, true, (79137/500000)⟩, ⟨247, true, (26869/125000)⟩, ⟨57, true, (105593/500000)⟩, ⟨368, true, (213779/1000000)⟩, ⟨367, true, (71763/500000)⟩, ⟨145, true, (5413/25000)⟩, ⟨78, true, (74357/500000)⟩, ⟨46, true, (56479/500000)⟩, ⟨169, true, (107289/500000)⟩, ⟨167, true, (35773/250000)⟩, ⟨345, true, (206519/1000000)⟩, ⟨237, true, (2797/15625)⟩, ⟨279, true, (9329/62500)⟩, ⟨256, true, (111157/1000000)⟩, ⟨259, true, (162133/1000000)⟩, ⟨59, true, (115891/1000000)⟩, ⟨358, true, (89087/500000)⟩, ⟨248, true, (58153/500000)⟩, ⟨48, true, (162021/1000000)⟩, ⟨147, true, (131279/1000000)⟩, ⟨149, true, (81123/500000)⟩, ⟨359, true, (125099/1000000)⟩, ⟨148, true, (159/1250)⟩, ⟨357, true, (62839/500000)⟩, ⟨268, true, (203569/1000000)⟩, ⟨246, true, (39163/200000)⟩, ⟨69, true, (8143/40000)⟩, ⟨456, true, (192301/500000)⟩, ⟨128, true, (367859/500000)⟩, ⟨124, true, (355551/500000)⟩, ⟨39, true, (36737/50000)⟩, ⟨35, true, (355633/500000)⟩, ⟨278, true, (125947/500000)⟩, ⟨478, false, (151031/500000)⟩, ⟨79, true, (253453/1000000)⟩, ⟨146, false, (113181/200000)⟩, ⟨579, true, (50043/500000)⟩, ⟨679, true, (13489/100000)⟩, ⟨678, true, (33967/250000)⟩, ⟨478, true, (20029/200000)⟩, ⟨567, true, (13927/125000)⟩, ⟨467, true, (27813/250000)⟩, ⟨469, false, (131243/200000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 62, 63, 64, 65, 68, 69, 71, 73, 74, 75, 76, 80, 81, 82, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 130, [99, 72, 42], ⟨168, false, (516861/1000000)⟩⟩, ⟨.polynomial 62, [100, 98, 27], ⟨129, true, (200289/500000)⟩⟩, ⟨.polynomial 63, [2, 74, 90], ⟨278, false, (195669/500000)⟩⟩, ⟨.polynomial 64, [53, 33, 19], ⟨289, true, (550129/1000000)⟩⟩, ⟨.polynomial 65, [26, 98, 59], ⟨369, true, (46427/125000)⟩⟩, ⟨.polynomial 66, [42, 64, 32], ⟨146, true, (385623/1000000)⟩⟩, ⟨.polynomial 117, [65, 23, 61], ⟨469, true, (402973/1000000)⟩⟩, ⟨.polynomial 131, [65, 25, 63], ⟨568, true, (202779/500000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (202779/500000)⟩, ⟨469, true, (402973/1000000)⟩, ⟨146, true, (385623/1000000)⟩, ⟨369, true, (46427/125000)⟩, ⟨289, true, (550129/1000000)⟩, ⟨278, false, (195669/500000)⟩, ⟨129, true, (200289/500000)⟩, ⟨168, false, (516861/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 67, [35, 96, 64], ⟨168, true, (9299/25000)⟩⟩, ⟨.polynomial 132, [65, 64, 25], ⟨689, true, (419729/1000000)⟩⟩, ⟨.polynomial 71, [73, 61], ⟨468, false, (303067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [98, 53, 113, 119, 116, 30, 68], ⟨467, true, (14287/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [98, 109, 56, 120, 32, 112, 66], ⟨567, true, (3553/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [98, 54, 33, 26, 49, 109, 106], ⟨478, true, (3219/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [98, 35, 116, 120, 63, 23], ⟨56, true, (12491/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [99, 36, 117, 121, 63, 21], ⟨69, true, (20903/100000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (20903/100000)⟩, ⟨56, true, (12491/62500)⟩, ⟨478, true, (3219/31250)⟩, ⟨567, true, (3553/31250)⟩, ⟨467, true, (14287/125000)⟩, ⟨468, false, (303067/1000000)⟩, ⟨689, true, (419729/1000000)⟩, ⟨168, true, (9299/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [100, 37, 118, 122, 101, 50], ⟨356, false, (138991/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [100, 12, 1, 123, 100], ⟨69, false, (72381/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [101, 13, 2, 124, 101], ⟨369, false, (524291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [102, 14, 3, 125, 55, 115, 110], ⟨468, true, (124023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [103, 114, 72, 33, 35, 96], ⟨279, false, (283189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [104, 115, 73, 34, 70, 60], ⟨357, true, (64969/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [105, 116, 74, 35, 32, 50, 114], ⟨457, true, (42453/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [105, 0, 43, 128, 125, 3, 15], ⟨678, true, (72311/500000)⟩⟩]
def state43 : List Endpoint := [⟨678, true, (72311/500000)⟩, ⟨457, true, (42453/250000)⟩, ⟨357, true, (64969/500000)⟩, ⟨279, false, (283189/1000000)⟩, ⟨468, true, (124023/1000000)⟩, ⟨369, false, (524291/1000000)⟩, ⟨69, false, (72381/200000)⟩, ⟨356, false, (138991/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [100, 118, 54, 53, 25, 58, 113], ⟨578, true, (33799/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [99, 19, 124, 68, 57, 117, 115], ⟨569, true, (12361/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [100, 63, 26, 45, 58, 118, 116], ⟨579, true, (5171/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [100, 2, 77, 127, 124, 1, 17], ⟨679, true, (14329/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [100, 19, 70, 127, 60, 118, 117], ⟨569, true, (31153/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,1, false⟩, [101, 117, 79, 29, 76, 69], ⟨147, true, (66381/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,6, false⟩, [102, 118, 80, 30, 73, 83, 10], ⟨467, false, (199691/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 4,9, false⟩, [103, 119, 81, 31, 35, 69, 122], ⟨479, true, (81691/500000)⟩⟩]
def state44 : List Endpoint := [⟨479, true, (81691/500000)⟩, ⟨467, false, (199691/1000000)⟩, ⟨147, true, (66381/500000)⟩, ⟨569, true, (31153/250000)⟩, ⟨679, true, (14329/100000)⟩, ⟨579, true, (5171/50000)⟩, ⟨569, true, (12361/100000)⟩, ⟨578, true, (33799/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨479, true, (81691/500000)⟩, ⟨467, false, (199691/1000000)⟩, ⟨147, true, (66381/500000)⟩, ⟨569, true, (31153/250000)⟩, ⟨679, true, (14329/100000)⟩, ⟨579, true, (5171/50000)⟩, ⟨678, true, (72311/500000)⟩, ⟨357, true, (64969/500000)⟩, ⟨279, false, (283189/1000000)⟩, ⟨468, true, (124023/1000000)⟩, ⟨369, false, (524291/1000000)⟩, ⟨69, false, (72381/200000)⟩, ⟨356, false, (138991/250000)⟩, ⟨69, true, (20903/100000)⟩, ⟨56, true, (12491/62500)⟩, ⟨478, true, (3219/31250)⟩, ⟨567, true, (3553/31250)⟩, ⟨467, true, (14287/125000)⟩, ⟨468, false, (303067/1000000)⟩, ⟨568, true, (202779/500000)⟩, ⟨469, true, (402973/1000000)⟩, ⟨289, true, (550129/1000000)⟩, ⟨278, false, (195669/500000)⟩, ⟨129, true, (200289/500000)⟩, ⟨168, false, (516861/1000000)⟩, ⟨127, true, (82273/250000)⟩, ⟨125, false, (161297/200000)⟩, ⟨125, true, (108361/250000)⟩, ⟨249, true, (521047/1000000)⟩, ⟨239, true, (52659/125000)⟩, ⟨78, false, (9517/31250)⟩, ⟨18, true, (427399/1000000)⟩, ⟨79, false, (80759/200000)⟩, ⟨38, true, (399779/1000000)⟩, ⟨37, true, (164763/500000)⟩, ⟨34, true, (217823/500000)⟩, ⟨789, true, (148971/1000000)⟩, ⟨247, true, (26869/125000)⟩, ⟨57, true, (105593/500000)⟩, ⟨368, true, (213779/1000000)⟩, ⟨367, true, (71763/500000)⟩, ⟨145, true, (5413/25000)⟩, ⟨78, true, (74357/500000)⟩, ⟨46, true, (56479/500000)⟩, ⟨169, true, (107289/500000)⟩, ⟨167, true, (35773/250000)⟩, ⟨345, true, (206519/1000000)⟩, ⟨237, true, (2797/15625)⟩, ⟨279, true, (9329/62500)⟩, ⟨256, true, (111157/1000000)⟩, ⟨59, true, (115891/1000000)⟩, ⟨358, true, (89087/500000)⟩, ⟨248, true, (58153/500000)⟩, ⟨149, true, (81123/500000)⟩, ⟨456, true, (192301/500000)⟩, ⟨128, true, (367859/500000)⟩, ⟨124, true, (355551/500000)⟩, ⟨39, true, (36737/50000)⟩, ⟨469, false, (131243/200000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 43, 44, 45, 46, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 70, 77, 78, 79, 80, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [69, 44, 95, 97, 56, 28], ⟨246, true, (100169/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [70, 45, 96, 98, 56, 22], ⟨268, true, (209069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [71, 46, 97, 99, 74, 55], ⟨146, false, (561329/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [72, 47, 98, 100, 29, 91], ⟨156, false, (529107/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [16, 20, 44, 11, 61, 54, 17], ⟨79, true, (52843/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,6, true⟩, [15, 9, 97, 45, 109, 16], ⟨67, false, (173383/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [16, 10, 98, 46, 57, 25, 93], ⟨578, true, (4293/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [4, 52, 24, 9, 59, 62, 5], ⟨278, true, (16523/62500)⟩⟩]
def state45 : List Endpoint := [⟨278, true, (16523/62500)⟩, ⟨578, true, (4293/25000)⟩, ⟨67, false, (173383/1000000)⟩, ⟨79, true, (52843/200000)⟩, ⟨156, false, (529107/1000000)⟩, ⟨146, false, (561329/1000000)⟩, ⟨268, true, (209069/1000000)⟩, ⟨246, true, (100169/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 5,1, true⟩, [66, 12, 8, 25, 71, 4, 96], ⟨157, false, (104963/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [33, 15, 95, 54, 50, 63, 100], ⟨457, true, (18003/100000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,9, false⟩, [34, 16, 96, 55, 63, 30, 99], ⟨479, true, (168149/1000000)⟩⟩, ⟨.polynomial 75, [112, 27], ⟨35, true, (356773/500000)⟩⟩, ⟨.polynomial 0, [113, 16], ⟨39, true, (37157/50000)⟩⟩, ⟨.polynomial 76, [109, 30], ⟨124, true, (357073/500000)⟩⟩, ⟨.polynomial 1, [110, 20], ⟨128, true, (93059/125000)⟩⟩, ⟨.polynomial 77, [121, 58, 14], ⟨24, true, (50787/125000)⟩⟩]
def state46 : List Endpoint := [⟨24, true, (50787/125000)⟩, ⟨128, true, (93059/125000)⟩, ⟨124, true, (357073/500000)⟩, ⟨39, true, (37157/50000)⟩, ⟨35, true, (356773/500000)⟩, ⟨479, true, (168149/1000000)⟩, ⟨457, true, (18003/100000)⟩, ⟨157, false, (104963/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 78, [122, 30, 65], ⟨25, true, (404013/1000000)⟩⟩, ⟨.polynomial 81, [120, 55, 7], ⟨45, true, (60527/125000)⟩⟩, ⟨.polynomial 83, [56, 60, 11], ⟨58, true, (26581/50000)⟩⟩, ⟨.polynomial 85, [61, 14, 55], ⟨89, true, (5619/10000)⟩⟩, ⟨.polynomial 86, [67, 118, 27], ⟨235, true, (200973/500000)⟩⟩, ⟨.polynomial 3, [58, 119, 11], ⟨245, true, (243991/500000)⟩⟩, ⟨.polynomial 89, [59, 70, 11], ⟨249, true, (106473/200000)⟩⟩, ⟨.polynomial 91, [121, 15, 16], ⟨258, true, (8267/15625)⟩⟩]
def state47 : List Endpoint := [⟨258, true, (8267/15625)⟩, ⟨249, true, (106473/200000)⟩, ⟨245, true, (243991/500000)⟩, ⟨235, true, (200973/500000)⟩, ⟨89, true, (5619/10000)⟩, ⟨58, true, (26581/50000)⟩, ⟨45, true, (60527/125000)⟩, ⟨25, true, (404013/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 133, [94, 121, 22], ⟨168, false, (511361/1000000)⟩⟩, ⟨.polynomial 92, [95, 17, 111], ⟨127, false, (228031/500000)⟩⟩, ⟨.polynomial 93, [18, 74, 62], ⟨289, true, (562603/1000000)⟩⟩, ⟨.polynomial 95, [17, 44, 43], ⟨456, true, (204011/500000)⟩⟩, ⟨.polynomial 96, [44, 21, 34], ⟨568, true, (215019/500000)⟩⟩, ⟨.polynomial 134, [74, 115, 35], ⟨168, true, (190357/500000)⟩⟩, ⟨.polynomial 5, [18, 130, 134, 11, 112], ⟨56, true, (50603/250000)⟩⟩, ⟨.polynomial 6, [135, 11, 18, 131, 113], ⟨69, true, (42429/200000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (42429/200000)⟩, ⟨56, true, (50603/250000)⟩, ⟨168, true, (190357/500000)⟩, ⟨568, true, (215019/500000)⟩, ⟨456, true, (204011/500000)⟩, ⟨289, true, (562603/1000000)⟩, ⟨127, false, (228031/500000)⟩, ⟨168, false, (511361/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨69, true, (42429/200000)⟩, ⟨56, true, (50603/250000)⟩, ⟨168, true, (190357/500000)⟩, ⟨568, true, (215019/500000)⟩, ⟨456, true, (204011/500000)⟩, ⟨289, true, (562603/1000000)⟩, ⟨127, false, (228031/500000)⟩, ⟨168, false, (511361/1000000)⟩, ⟨258, true, (8267/15625)⟩, ⟨249, true, (106473/200000)⟩, ⟨245, true, (243991/500000)⟩, ⟨235, true, (200973/500000)⟩, ⟨89, true, (5619/10000)⟩, ⟨58, true, (26581/50000)⟩, ⟨45, true, (60527/125000)⟩, ⟨25, true, (404013/1000000)⟩, ⟨24, true, (50787/125000)⟩, ⟨128, true, (93059/125000)⟩, ⟨124, true, (357073/500000)⟩, ⟨39, true, (37157/50000)⟩, ⟨35, true, (356773/500000)⟩, ⟨457, true, (18003/100000)⟩, ⟨157, false, (104963/250000)⟩, ⟨278, true, (16523/62500)⟩, ⟨67, false, (173383/1000000)⟩, ⟨79, true, (52843/200000)⟩, ⟨467, false, (199691/1000000)⟩, ⟨569, true, (31153/250000)⟩, ⟨679, true, (14329/100000)⟩, ⟨579, true, (5171/50000)⟩, ⟨678, true, (72311/500000)⟩, ⟨279, false, (283189/1000000)⟩, ⟨468, true, (124023/1000000)⟩, ⟨369, false, (524291/1000000)⟩, ⟨356, false, (138991/250000)⟩, ⟨478, true, (3219/31250)⟩, ⟨567, true, (3553/31250)⟩, ⟨467, true, (14287/125000)⟩, ⟨468, false, (303067/1000000)⟩, ⟨278, false, (195669/500000)⟩, ⟨129, true, (200289/500000)⟩, ⟨127, true, (82273/250000)⟩, ⟨125, false, (161297/200000)⟩, ⟨125, true, (108361/250000)⟩, ⟨239, true, (52659/125000)⟩, ⟨78, false, (9517/31250)⟩, ⟨18, true, (427399/1000000)⟩, ⟨79, false, (80759/200000)⟩, ⟨38, true, (399779/1000000)⟩, ⟨37, true, (164763/500000)⟩, ⟨34, true, (217823/500000)⟩, ⟨247, true, (26869/125000)⟩, ⟨57, true, (105593/500000)⟩, ⟨368, true, (213779/1000000)⟩, ⟨145, true, (5413/25000)⟩, ⟨345, true, (206519/1000000)⟩, ⟨59, true, (115891/1000000)⟩, ⟨248, true, (58153/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 33, 35, 36, 37, 38, 40, 41, 42, 44, 47, 48, 49, 50, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 78, 82, 84, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 8, [18, 93, 9, 95, 68], ⟨246, true, (101337/500000)⟩⟩, ⟨.polynomial 9, [96, 6, 18, 94, 69], ⟨268, true, (212521/1000000)⟩⟩, ⟨.polynomial 14, [20, 91, 59, 56, 74], ⟨148, true, (134803/1000000)⟩⟩, ⟨.polynomial 15, [23, 91, 59, 58, 82], ⟨359, true, (6543/50000)⟩⟩, ⟨.polynomial 16, [14, 90, 47, 92, 66], ⟨259, true, (40807/250000)⟩⟩, ⟨.polynomial 135, [13, 93, 0, 94, 77], ⟨589, true, (47377/500000)⟩⟩, ⟨.polynomial 17, [24, 92, 46, 60, 48], ⟨149, true, (23737/125000)⟩⟩, ⟨.polynomial 136, [24, 0, 47, 4, 78], ⟨189, true, (224327/1000000)⟩⟩]
def state49 : List Endpoint := [⟨189, true, (224327/1000000)⟩, ⟨149, true, (23737/125000)⟩, ⟨589, true, (47377/500000)⟩, ⟨259, true, (40807/250000)⟩, ⟨359, true, (6543/50000)⟩, ⟨148, true, (134803/1000000)⟩, ⟨268, true, (212521/1000000)⟩, ⟨246, true, (101337/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 137, [57, 37, 60, 98, 55], ⟨357, true, (133037/1000000)⟩⟩, ⟨.polynomial 138, [60, 94, 50, 44, 48], ⟨147, true, (68853/500000)⟩⟩, ⟨.polynomial 104, [58, 99, 23, 102, 75], ⟨48, true, (172659/1000000)⟩⟩, ⟨.polynomial 21, [108, 8, 28, 103, 75], ⟨248, true, (11851/100000)⟩⟩, ⟨.polynomial 105, [104, 15, 65, 101, 50], ⟨358, true, (197563/1000000)⟩⟩, ⟨.polynomial 23, [32, 99, 113, 9, 76], ⟨59, true, (589/5000)⟩⟩, ⟨.polynomial 106, [23, 100, 54, 102, 75], ⟨259, true, (173557/1000000)⟩⟩, ⟨.polynomial 107, [42, 121, 108, 35, 0, 117, 95], ⟨256, true, (22773/200000)⟩⟩]
def state50 : List Endpoint := [⟨256, true, (22773/200000)⟩, ⟨259, true, (173557/1000000)⟩, ⟨59, true, (589/5000)⟩, ⟨358, true, (197563/1000000)⟩, ⟨248, true, (11851/100000)⟩, ⟨48, true, (172659/1000000)⟩, ⟨147, true, (68853/500000)⟩, ⟨357, true, (133037/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 122, [112, 35, 45, 122, 1, 65, 98], ⟨279, true, (19603/125000)⟩⟩, ⟨.polynomial 24, [28, 118, 8, 33, 113, 67, 96], ⟨237, true, (191229/1000000)⟩⟩, ⟨.polynomial 123, [107, 67, 5, 119, 110, 70, 63], ⟨345, true, (4509/20000)⟩⟩, ⟨.polynomial 108, [62, 117, 114, 32, 3, 65, 103], ⟨156, true, (122761/500000)⟩⟩, ⟨.polynomial 29, [115, 32, 113, 66, 60, 118, 104], ⟨169, true, (229277/1000000)⟩⟩, ⟨.polynomial 139, [122, 29, 56, 36, 10, 117, 93], ⟨78, true, (39323/250000)⟩⟩, ⟨.polynomial 124, [54, 127, 120, 40, 11, 117, 91], ⟨46, true, (7223/62500)⟩⟩, ⟨.polynomial 110, [109, 74, 16, 119, 111, 64, 54], ⟨145, true, (241027/1000000)⟩⟩]
def state51 : List Endpoint := [⟨145, true, (241027/1000000)⟩, ⟨46, true, (7223/62500)⟩, ⟨78, true, (39323/250000)⟩, ⟨169, true, (229277/1000000)⟩, ⟨156, true, (122761/500000)⟩, ⟨345, true, (4509/20000)⟩, ⟨237, true, (191229/1000000)⟩, ⟨279, true, (19603/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 140, [16, 120, 18, 65, 110, 47, 55], ⟨158, true, (270601/1000000)⟩⟩, ⟨.polynomial 34, [75, 118, 2, 69, 127, 34, 108], ⟨346, true, (246417/1000000)⟩⟩, ⟨.polynomial 35, [128, 9, 125, 70, 75, 119, 109], ⟨367, true, (149951/1000000)⟩⟩, ⟨.polynomial 36, [129, 32, 125, 71, 75, 120, 110], ⟨368, true, (228597/1000000)⟩⟩, ⟨.polynomial 141, [58, 68, 113, 121, 30, 11, 95], ⟨167, true, (151173/1000000)⟩⟩, ⟨.polynomial 125, [30, 119, 65, 48, 128, 25, 62], ⟨57, true, (220271/1000000)⟩⟩, ⟨.polynomial 111, [29, 115, 67, 47, 124, 27, 37], ⟨247, true, (9111/40000)⟩⟩, ⟨.polynomial 126, [41, 116, 7, 54, 74, 66, 102], ⟨578, true, (88269/500000)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (88269/500000)⟩, ⟨247, true, (9111/40000)⟩, ⟨57, true, (220271/1000000)⟩, ⟨167, true, (151173/1000000)⟩, ⟨368, true, (228597/1000000)⟩, ⟨367, true, (149951/1000000)⟩, ⟨346, true, (246417/1000000)⟩, ⟨158, true, (270601/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨578, true, (88269/500000)⟩, ⟨247, true, (9111/40000)⟩, ⟨57, true, (220271/1000000)⟩, ⟨167, true, (151173/1000000)⟩, ⟨368, true, (228597/1000000)⟩, ⟨367, true, (149951/1000000)⟩, ⟨346, true, (246417/1000000)⟩, ⟨158, true, (270601/1000000)⟩, ⟨145, true, (241027/1000000)⟩, ⟨46, true, (7223/62500)⟩, ⟨78, true, (39323/250000)⟩, ⟨169, true, (229277/1000000)⟩, ⟨156, true, (122761/500000)⟩, ⟨345, true, (4509/20000)⟩, ⟨237, true, (191229/1000000)⟩, ⟨279, true, (19603/125000)⟩, ⟨256, true, (22773/200000)⟩, ⟨259, true, (173557/1000000)⟩, ⟨59, true, (589/5000)⟩, ⟨358, true, (197563/1000000)⟩, ⟨248, true, (11851/100000)⟩, ⟨48, true, (172659/1000000)⟩, ⟨147, true, (68853/500000)⟩, ⟨357, true, (133037/1000000)⟩, ⟨149, true, (23737/125000)⟩, ⟨589, true, (47377/500000)⟩, ⟨359, true, (6543/50000)⟩, ⟨268, true, (212521/1000000)⟩, ⟨246, true, (101337/500000)⟩, ⟨69, true, (42429/200000)⟩, ⟨568, true, (215019/500000)⟩, ⟨456, true, (204011/500000)⟩, ⟨127, false, (228031/500000)⟩, ⟨45, true, (60527/125000)⟩, ⟨128, true, (93059/125000)⟩, ⟨39, true, (37157/50000)⟩, ⟨35, true, (356773/500000)⟩, ⟨457, true, (18003/100000)⟩, ⟨157, false, (104963/250000)⟩, ⟨278, true, (16523/62500)⟩, ⟨67, false, (173383/1000000)⟩, ⟨79, true, (52843/200000)⟩, ⟨467, false, (199691/1000000)⟩, ⟨679, true, (14329/100000)⟩, ⟨579, true, (5171/50000)⟩, ⟨678, true, (72311/500000)⟩, ⟨356, false, (138991/250000)⟩, ⟨478, true, (3219/31250)⟩, ⟨567, true, (3553/31250)⟩, ⟨467, true, (14287/125000)⟩, ⟨468, false, (303067/1000000)⟩, ⟨34, true, (217823/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨678, false, (10679/50000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨15, false, (3177445531/5000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 30, 31, 32, 35, 36, 38, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 66, 67, 68, 69, 70, 82, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 46, [51, 44, 13, 41, 33, 83, 75], ⟨479, true, (43167/250000)⟩⟩, ⟨.polynomial 112, [31, 84, 5, 45, 20, 44, 47], ⟨789, true, (165377/1000000)⟩⟩, ⟨.polynomial 48, [99, 31, 88], ⟨29, true, (79629/200000)⟩⟩, ⟨.polynomial 49, [98, 12, 9], ⟨34, true, (90997/200000)⟩⟩, ⟨.polynomial 50, [99, 96, 9], ⟨37, true, (335951/1000000)⟩⟩, ⟨.polynomial 51, [100, 96, 9], ⟨38, true, (414597/1000000)⟩⟩, ⟨.polynomial 128, [1, 79, 89], ⟨79, false, (39737/100000)⟩⟩, ⟨.polynomial 113, [101, 9, 44], ⟨45, true, (493301/1000000)⟩⟩]
def state53 : List Endpoint := [⟨45, true, (493301/1000000)⟩, ⟨79, false, (39737/100000)⟩, ⟨38, true, (414597/1000000)⟩, ⟨37, true, (335951/1000000)⟩, ⟨34, true, (90997/200000)⟩, ⟨29, true, (79629/200000)⟩, ⟨789, true, (165377/1000000)⟩, ⟨479, true, (43167/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 53, [10, 18, 8], ⟨58, true, (554101/1000000)⟩⟩, ⟨.polynomial 114, [49, 100, 63], ⟨78, false, (293963/1000000)⟩⟩, ⟨.polynomial 55, [20, 51, 8], ⟨89, true, (146721/250000)⟩⟩, ⟨.polynomial 57, [25, 26, 94], ⟨239, true, (441053/1000000)⟩⟩, ⟨.polynomial 116, [28, 100, 24], ⟨125, true, (452387/1000000)⟩⟩, ⟨.polynomial 129, [102, 45, 51], ⟨125, false, (391457/500000)⟩⟩, ⟨.polynomial 60, [103, 53, 14], ⟨258, true, (266953/500000)⟩⟩, ⟨.polynomial 61, [103, 102, 18], ⟨127, true, (337173/1000000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (337173/1000000)⟩, ⟨258, true, (266953/500000)⟩, ⟨125, false, (391457/500000)⟩, ⟨125, true, (452387/1000000)⟩, ⟨239, true, (441053/1000000)⟩, ⟨89, true, (146721/250000)⟩, ⟨78, false, (293963/1000000)⟩, ⟨58, true, (554101/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 130, [104, 78, 43], ⟨168, false, (507909/1000000)⟩⟩, ⟨.polynomial 62, [105, 103, 28], ⟨129, true, (415277/1000000)⟩⟩, ⟨.polynomial 63, [2, 80, 96], ⟨278, false, (383257/1000000)⟩⟩, ⟨.polynomial 64, [58, 34, 17], ⟨289, true, (586569/1000000)⟩⟩, ⟨.polynomial 65, [25, 103, 63], ⟨369, true, (386241/1000000)⟩⟩, ⟨.polynomial 66, [43, 70, 24], ⟨146, true, (16127/40000)⟩⟩, ⟨.polynomial 117, [71, 21, 65], ⟨469, true, (215127/500000)⟩⟩, ⟨.polynomial 131, [71, 23, 68], ⟨568, true, (54357/125000)⟩⟩]
def state55 : List Endpoint := [⟨568, true, (54357/125000)⟩, ⟨469, true, (215127/500000)⟩, ⟨146, true, (16127/40000)⟩, ⟨369, true, (386241/1000000)⟩, ⟨289, true, (586569/1000000)⟩, ⟨278, false, (383257/1000000)⟩, ⟨129, true, (415277/1000000)⟩, ⟨168, false, (507909/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 67, [27, 102, 69], ⟨168, true, (77759/200000)⟩⟩, ⟨.polynomial 132, [70, 68, 23], ⟨689, true, (453289/1000000)⟩⟩, ⟨.polynomial 70, [68, 76], ⟨478, false, (56751/200000)⟩⟩, ⟨.polynomial 71, [81, 0], ⟨468, false, (147781/500000)⟩⟩, ⟨.polynomial 119, [10, 60], ⟨179, true, (230143/1000000)⟩⟩, ⟨.polynomial 73, [37], ⟨134, false, (758973/1000000)⟩⟩, ⟨.polynomial 74, [43], ⟨135, false, (15491/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [108, 58, 122, 128, 125, 32, 78], ⟨467, true, (116883/1000000)⟩⟩]
def state56 : List Endpoint := [⟨467, true, (116883/1000000)⟩, ⟨135, false, (15491/20000)⟩, ⟨134, false, (758973/1000000)⟩, ⟨179, true, (230143/1000000)⟩, ⟨468, false, (147781/500000)⟩, ⟨478, false, (56751/200000)⟩, ⟨689, true, (453289/1000000)⟩, ⟨168, true, (77759/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [108, 118, 61, 129, 34, 121, 76], ⟨567, true, (28937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [108, 56, 35, 28, 54, 118, 115], ⟨478, true, (105227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [108, 38, 125, 129, 70, 25], ⟨56, true, (206067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [109, 39, 126, 130, 70, 24], ⟨69, true, (108103/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [110, 40, 127, 131, 111, 55], ⟨356, false, (138203/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [110, 16, 1, 132, 110], ⟨69, false, (8677/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [111, 17, 2, 133, 111], ⟨369, false, (103423/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [112, 18, 3, 134, 60, 124, 119], ⟨468, true, (65117/500000)⟩⟩]
def state57 : List Endpoint := [⟨468, true, (65117/500000)⟩, ⟨369, false, (103423/200000)⟩, ⟨69, false, (8677/25000)⟩, ⟨356, false, (138203/250000)⟩, ⟨69, true, (108103/500000)⟩, ⟨56, true, (206067/1000000)⟩, ⟨478, true, (105227/1000000)⟩, ⟨567, true, (28937/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 2,9, false⟩, [113, 123, 81, 35, 37, 106], ⟨279, false, (13851/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 3,5, false⟩, [114, 124, 82, 36, 77, 67], ⟨357, true, (13351/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [115, 125, 83, 37, 34, 55, 123], ⟨457, true, (180403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,1, true⟩, [116, 126, 84, 38, 114, 12, 122], ⟨157, false, (203093/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [116, 1, 46, 138, 135, 4, 20], ⟨678, true, (75481/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [111, 128, 60, 59, 30, 64, 70], ⟨578, true, (179871/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, true⟩, [110, 24, 134, 74, 111, 102], ⟨456, false, (570979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [111, 25, 135, 75, 64, 128, 126], ⟨569, true, (32573/250000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (32573/250000)⟩, ⟨456, false, (570979/1000000)⟩, ⟨578, true, (179871/1000000)⟩, ⟨678, true, (75481/500000)⟩, ⟨157, false, (203093/500000)⟩, ⟨457, true, (180403/1000000)⟩, ⟨357, true, (13351/100000)⟩, ⟨279, false, (13851/50000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨569, true, (32573/250000)⟩, ⟨456, false, (570979/1000000)⟩, ⟨578, true, (179871/1000000)⟩, ⟨678, true, (75481/500000)⟩, ⟨157, false, (203093/500000)⟩, ⟨357, true, (13351/100000)⟩, ⟨279, false, (13851/50000)⟩, ⟨468, true, (65117/500000)⟩, ⟨369, false, (103423/200000)⟩, ⟨69, false, (8677/25000)⟩, ⟨356, false, (138203/250000)⟩, ⟨69, true, (108103/500000)⟩, ⟨56, true, (206067/1000000)⟩, ⟨478, true, (105227/1000000)⟩, ⟨567, true, (28937/250000)⟩, ⟨467, true, (116883/1000000)⟩, ⟨134, false, (758973/1000000)⟩, ⟨179, true, (230143/1000000)⟩, ⟨468, false, (147781/500000)⟩, ⟨689, true, (453289/1000000)⟩, ⟨168, true, (77759/200000)⟩, ⟨568, true, (54357/125000)⟩, ⟨469, true, (215127/500000)⟩, ⟨289, true, (586569/1000000)⟩, ⟨278, false, (383257/1000000)⟩, ⟨129, true, (415277/1000000)⟩, ⟨168, false, (507909/1000000)⟩, ⟨127, true, (337173/1000000)⟩, ⟨125, false, (391457/500000)⟩, ⟨125, true, (452387/1000000)⟩, ⟨239, true, (441053/1000000)⟩, ⟨78, false, (293963/1000000)⟩, ⟨79, false, (39737/100000)⟩, ⟨38, true, (414597/1000000)⟩, ⟨37, true, (335951/1000000)⟩, ⟨34, true, (90997/200000)⟩, ⟨789, true, (165377/1000000)⟩, ⟨247, true, (9111/40000)⟩, ⟨57, true, (220271/1000000)⟩, ⟨167, true, (151173/1000000)⟩, ⟨367, true, (149951/1000000)⟩, ⟨158, true, (270601/1000000)⟩, ⟨145, true, (241027/1000000)⟩, ⟨78, true, (39323/250000)⟩, ⟨169, true, (229277/1000000)⟩, ⟨345, true, (4509/20000)⟩, ⟨279, true, (19603/125000)⟩, ⟨256, true, (22773/200000)⟩, ⟨259, true, (173557/1000000)⟩, ⟨59, true, (589/5000)⟩, ⟨358, true, (197563/1000000)⟩, ⟨248, true, (11851/100000)⟩, ⟨48, true, (172659/1000000)⟩, ⟨147, true, (68853/500000)⟩, ⟨149, true, (23737/125000)⟩, ⟨589, true, (47377/500000)⟩, ⟨268, true, (212521/1000000)⟩, ⟨456, true, (204011/500000)⟩, ⟨127, false, (228031/500000)⟩, ⟨128, true, (93059/125000)⟩, ⟨39, true, (37157/50000)⟩, ⟨278, true, (16523/62500)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨234, false, (29001763349/50000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 38, 41, 42, 43, 44, 46, 49, 50, 51, 53, 55, 56, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 79, 80, 82, 83, 87, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 53, 27, 37, 48, 89, 87], ⟨579, true, (105737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [73, 3, 62, 98, 95, 1, 20], ⟨679, true, (75123/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,8, false⟩, [60, 41, 97, 98, 26, 88], ⟨678, false, (103993/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, true⟩, [74, 23, 59, 99, 80, 79], ⟨236, false, (8811/31250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [75, 24, 60, 100, 75], ⟨268, false, (66327/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [76, 25, 61, 101, 34, 46], ⟨156, true, (49433/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,9, false⟩, [77, 26, 62, 102, 54, 93, 61], ⟨569, true, (16463/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,4, true⟩, [78, 93, 68, 34, 85, 23, 100], ⟨347, false, (192683/500000)⟩⟩]
def state59 : List Endpoint := [⟨347, false, (192683/500000)⟩, ⟨569, true, (16463/125000)⟩, ⟨156, true, (49433/200000)⟩, ⟨268, false, (66327/200000)⟩, ⟨236, false, (8811/31250)⟩, ⟨678, false, (103993/500000)⟩, ⟨679, true, (75123/500000)⟩, ⟨579, true, (105737/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [78, 52, 102, 104, 67, 31], ⟨268, true, (108209/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [79, 53, 103, 105, 82, 63], ⟨146, false, (556833/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [20, 24, 50, 15, 70, 59, 21], ⟨79, true, (109/400)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,3, true⟩, [19, 9, 102, 51, 7, 86], ⟨237, false, (405143/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [20, 10, 103, 52, 57, 69, 101], ⟨457, true, (188137/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [21, 11, 104, 53, 63, 34, 68], ⟨578, true, (18579/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,1, true⟩, [15, 28, 29, 1, 56, 4], ⟨147, false, (140313/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [5, 54, 30, 68, 66, 74, 6], ⟨278, true, (68529/250000)⟩⟩]
def state60 : List Endpoint := [⟨278, true, (68529/250000)⟩, ⟨147, false, (140313/500000)⟩, ⟨578, true, (18579/100000)⟩, ⟨457, true, (188137/1000000)⟩, ⟨237, false, (405143/1000000)⟩, ⟨79, true, (109/400)⟩, ⟨146, false, (556833/1000000)⟩, ⟨268, true, (108209/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [42, 19, 102, 55, 58, 73, 106], ⟨457, true, (97339/500000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,9, false⟩, [43, 20, 103, 56, 71, 39, 105], ⟨479, true, (2868/15625)⟩⟩, ⟨.polynomial 75, [118, 32], ⟨35, true, (357799/500000)⟩⟩, ⟨.polynomial 0, [119, 17], ⟨39, true, (46881/62500)⟩⟩, ⟨.polynomial 76, [115, 35], ⟨124, true, (716733/1000000)⟩⟩, ⟨.polynomial 1, [116, 24], ⟨128, true, (187703/250000)⟩⟩, ⟨.polynomial 78, [127, 34, 69], ⟨25, true, (103233/250000)⟩⟩, ⟨.polynomial 142, [128, 122, 14], ⟨28, true, (201209/500000)⟩⟩]
def state61 : List Endpoint := [⟨28, true, (201209/500000)⟩, ⟨25, true, (103233/250000)⟩, ⟨128, true, (187703/250000)⟩, ⟨124, true, (716733/1000000)⟩, ⟨39, true, (46881/62500)⟩, ⟨35, true, (357799/500000)⟩, ⟨479, true, (2868/15625)⟩, ⟨457, true, (97339/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨28, true, (201209/500000)⟩, ⟨25, true, (103233/250000)⟩, ⟨128, true, (187703/250000)⟩, ⟨124, true, (716733/1000000)⟩, ⟨39, true, (46881/62500)⟩, ⟨35, true, (357799/500000)⟩, ⟨479, true, (2868/15625)⟩, ⟨457, true, (97339/500000)⟩, ⟨278, true, (68529/250000)⟩, ⟨147, false, (140313/500000)⟩, ⟨578, true, (18579/100000)⟩, ⟨237, false, (405143/1000000)⟩, ⟨79, true, (109/400)⟩, ⟨268, true, (108209/500000)⟩, ⟨347, false, (192683/500000)⟩, ⟨569, true, (16463/125000)⟩, ⟨156, true, (49433/200000)⟩, ⟨268, false, (66327/200000)⟩, ⟨678, false, (103993/500000)⟩, ⟨679, true, (75123/500000)⟩, ⟨579, true, (105737/1000000)⟩, ⟨678, true, (75481/500000)⟩, ⟨157, false, (203093/500000)⟩, ⟨279, false, (13851/50000)⟩, ⟨468, true, (65117/500000)⟩, ⟨369, false, (103423/200000)⟩, ⟨69, false, (8677/25000)⟩, ⟨478, true, (105227/1000000)⟩, ⟨567, true, (28937/250000)⟩, ⟨467, true, (116883/1000000)⟩, ⟨179, true, (230143/1000000)⟩, ⟨468, false, (147781/500000)⟩, ⟨278, false, (383257/1000000)⟩, ⟨129, true, (415277/1000000)⟩, ⟨127, true, (337173/1000000)⟩, ⟨125, false, (391457/500000)⟩, ⟨239, true, (441053/1000000)⟩, ⟨78, false, (293963/1000000)⟩, ⟨79, false, (39737/100000)⟩, ⟨38, true, (414597/1000000)⟩, ⟨37, true, (335951/1000000)⟩, ⟨34, true, (90997/200000)⟩, ⟨789, true, (165377/1000000)⟩, ⟨247, true, (9111/40000)⟩, ⟨57, true, (220271/1000000)⟩, ⟨167, true, (151173/1000000)⟩, ⟨367, true, (149951/1000000)⟩, ⟨145, true, (241027/1000000)⟩, ⟨78, true, (39323/250000)⟩, ⟨345, true, (4509/20000)⟩, ⟨279, true, (19603/125000)⟩, ⟨256, true, (22773/200000)⟩, ⟨259, true, (173557/1000000)⟩, ⟨59, true, (589/5000)⟩, ⟨248, true, (11851/100000)⟩, ⟨48, true, (172659/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 27, 28, 30, 31, 32, 33, 37, 38, 39, 41, 42, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 75, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 143, [74, 12, 83], ⟨37, false, (460821/1000000)⟩⟩, ⟨.polynomial 144, [95, 13, 7], ⟨49, true, (137263/250000)⟩⟩, ⟨.polynomial 83, [46, 50, 12], ⟨58, true, (563353/1000000)⟩⟩, ⟨.polynomial 85, [51, 15, 45], ⟨89, true, (595169/1000000)⟩⟩, ⟨.polynomial 3, [47, 93, 11], ⟨245, true, (515453/1000000)⟩⟩, ⟨.polynomial 89, [48, 55, 11], ⟨249, true, (568151/1000000)⟩⟩, ⟨.polynomial 90, [57, 94, 22], ⟨125, true, (45403/100000)⟩⟩, ⟨.polynomial 91, [96, 15, 17], ⟨258, true, (276453/500000)⟩⟩]
def state62 : List Endpoint := [⟨258, true, (276453/500000)⟩, ⟨125, true, (45403/100000)⟩, ⟨249, true, (568151/1000000)⟩, ⟨245, true, (515453/1000000)⟩, ⟨89, true, (595169/1000000)⟩, ⟨58, true, (563353/1000000)⟩, ⟨49, true, (137263/250000)⟩, ⟨37, false, (460821/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 133, [73, 96, 21], ⟨168, false, (126003/250000)⟩⟩, ⟨.polynomial 92, [74, 17, 88], ⟨127, false, (223157/500000)⟩⟩, ⟨.polynomial 93, [18, 60, 52], ⟨289, true, (596317/1000000)⟩⟩, ⟨.polynomial 94, [57, 94, 30], ⟨369, true, (393197/1000000)⟩⟩, ⟨.polynomial 95, [19, 41, 40], ⟨456, true, (427309/1000000)⟩⟩, ⟨.polynomial 96, [41, 23, 34], ⟨568, true, (181/400)⟩⟩, ⟨.polynomial 134, [59, 93, 35], ⟨168, true, (79027/200000)⟩⟩, ⟨.polynomial 134, [6, 94, 36], ⟨167, false, (5201/20000)⟩⟩]
def state63 : List Endpoint := [⟨167, false, (5201/20000)⟩, ⟨168, true, (79027/200000)⟩, ⟨568, true, (181/400)⟩, ⟨456, true, (427309/1000000)⟩, ⟨369, true, (393197/1000000)⟩, ⟨289, true, (596317/1000000)⟩, ⟨127, false, (223157/500000)⟩, ⟨168, false, (126003/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 97, [37, 35, 58], ⟨689, true, (93317/200000)⟩⟩, ⟨.polynomial 5, [22, 108, 112, 14, 92], ⟨56, true, (6497/31250)⟩⟩, ⟨.polynomial 6, [113, 14, 22, 109, 93], ⟨69, true, (54671/250000)⟩⟩, ⟨.polynomial 8, [22, 105, 13, 107, 83], ⟨246, true, (208913/1000000)⟩⟩, ⟨.polynomial 9, [108, 9, 22, 106, 84], ⟨268, true, (219033/1000000)⟩⟩, ⟨.polynomial 145, [76, 102, 19, 103, 94], ⟨489, true, (48637/500000)⟩⟩, ⟨.polynomial 14, [25, 104, 76, 69, 90], ⟨148, true, (70067/500000)⟩⟩, ⟨.polynomial 15, [28, 104, 76, 72, 96], ⟨359, true, (6747/50000)⟩⟩]
def state64 : List Endpoint := [⟨359, true, (6747/50000)⟩, ⟨148, true, (70067/500000)⟩, ⟨489, true, (48637/500000)⟩, ⟨268, true, (219033/1000000)⟩, ⟨246, true, (208913/1000000)⟩, ⟨69, true, (54671/250000)⟩, ⟨56, true, (6497/31250)⟩, ⟨689, true, (93317/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 135, [16, 105, 76, 106, 92], ⟨589, true, (24857/250000)⟩⟩, ⟨.polynomial 17, [28, 105, 58, 72, 60], ⟨149, true, (42597/200000)⟩⟩, ⟨.polynomial 136, [28, 0, 59, 3, 93], ⟨189, true, (3913/15625)⟩⟩, ⟨.polynomial 102, [122, 10, 118, 15, 53], ⟨368, true, (115189/500000)⟩⟩, ⟨.polynomial 146, [116, 11, 114, 13, 45], ⟨169, true, (241651/1000000)⟩⟩, ⟨.polynomial 137, [69, 49, 73, 112, 67], ⟨357, true, (28189/200000)⟩⟩, ⟨.polynomial 138, [73, 109, 64, 57, 62], ⟨147, true, (29569/200000)⟩⟩, ⟨.polynomial 138, [63, 40, 74, 110, 65], ⟨478, false, (64039/250000)⟩⟩]
def state65 : List Endpoint := [⟨478, false, (64039/250000)⟩, ⟨147, true, (29569/200000)⟩, ⟨357, true, (28189/200000)⟩, ⟨169, true, (241651/1000000)⟩, ⟨368, true, (115189/500000)⟩, ⟨189, true, (3913/15625)⟩, ⟨149, true, (42597/200000)⟩, ⟨589, true, (24857/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 147, [1, 51, 61, 62, 16], ⟨479, true, (188859/1000000)⟩⟩, ⟨.polynomial 148, [112, 52, 63, 54, 17], ⟨789, true, (46833/250000)⟩⟩, ⟨.polynomial 104, [73, 116, 31, 119, 95], ⟨48, true, (22661/125000)⟩⟩, ⟨.polynomial 21, [125, 12, 37, 120, 95], ⟨248, true, (30021/250000)⟩⟩, ⟨.polynomial 105, [121, 22, 8, 118, 67], ⟨358, true, (21487/100000)⟩⟩, ⟨.polynomial 149, [35, 117, 130, 118, 95], ⟨59, true, (59721/500000)⟩⟩, ⟨.polynomial 106, [32, 118, 71, 119, 96], ⟨259, true, (182949/1000000)⟩⟩, ⟨.polynomial 107, [54, 138, 125, 44, 0, 134, 113], ⟨256, true, (115951/1000000)⟩⟩]
def state66 : List Endpoint := [⟨256, true, (115951/1000000)⟩, ⟨259, true, (182949/1000000)⟩, ⟨59, true, (59721/500000)⟩, ⟨358, true, (21487/100000)⟩, ⟨248, true, (30021/250000)⟩, ⟨48, true, (22661/125000)⟩, ⟨789, true, (46833/250000)⟩, ⟨479, true, (188859/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨256, true, (115951/1000000)⟩, ⟨259, true, (182949/1000000)⟩, ⟨59, true, (59721/500000)⟩, ⟨358, true, (21487/100000)⟩, ⟨248, true, (30021/250000)⟩, ⟨48, true, (22661/125000)⟩, ⟨789, true, (46833/250000)⟩, ⟨479, true, (188859/1000000)⟩, ⟨478, false, (64039/250000)⟩, ⟨147, true, (29569/200000)⟩, ⟨357, true, (28189/200000)⟩, ⟨169, true, (241651/1000000)⟩, ⟨189, true, (3913/15625)⟩, ⟨149, true, (42597/200000)⟩, ⟨589, true, (24857/250000)⟩, ⟨359, true, (6747/50000)⟩, ⟨148, true, (70067/500000)⟩, ⟨489, true, (48637/500000)⟩, ⟨268, true, (219033/1000000)⟩, ⟨246, true, (208913/1000000)⟩, ⟨69, true, (54671/250000)⟩, ⟨56, true, (6497/31250)⟩, ⟨168, true, (79027/200000)⟩, ⟨456, true, (427309/1000000)⟩, ⟨289, true, (596317/1000000)⟩, ⟨127, false, (223157/500000)⟩, ⟨168, false, (126003/250000)⟩, ⟨258, true, (276453/500000)⟩, ⟨125, true, (45403/100000)⟩, ⟨249, true, (568151/1000000)⟩, ⟨245, true, (515453/1000000)⟩, ⟨37, false, (460821/1000000)⟩, ⟨28, true, (201209/500000)⟩, ⟨25, true, (103233/250000)⟩, ⟨128, true, (187703/250000)⟩, ⟨124, true, (716733/1000000)⟩, ⟨39, true, (46881/62500)⟩, ⟨35, true, (357799/500000)⟩, ⟨457, true, (97339/500000)⟩, ⟨278, true, (68529/250000)⟩, ⟨237, false, (405143/1000000)⟩, ⟨79, true, (109/400)⟩, ⟨347, false, (192683/500000)⟩, ⟨678, false, (103993/500000)⟩, ⟨679, true, (75123/500000)⟩, ⟨579, true, (105737/1000000)⟩, ⟨678, true, (75481/500000)⟩, ⟨157, false, (203093/500000)⟩, ⟨279, false, (13851/50000)⟩, ⟨468, true, (65117/500000)⟩, ⟨369, false, (103423/200000)⟩, ⟨478, true, (105227/1000000)⟩, ⟨567, true, (28937/250000)⟩, ⟨467, true, (116883/1000000)⟩, ⟨129, true, (415277/1000000)⟩, ⟨127, true, (337173/1000000)⟩, ⟨239, true, (441053/1000000)⟩, ⟨78, false, (293963/1000000)⟩, ⟨38, true, (414597/1000000)⟩, ⟨37, true, (335951/1000000)⟩, ⟨34, true, (90997/200000)⟩, ⟨247, true, (9111/40000)⟩, ⟨57, true, (220271/1000000)⟩, ⟨78, true, (39323/250000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 29, 30, 31, 32, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 47, 48, 51, 52, 54, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 73, 74, 76, 77, 79, 80, 81, 83, 84, 88, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 122, [96, 36, 45, 105, 1, 59, 83], ⟨279, true, (81373/500000)⟩⟩, ⟨.polynomial 123, [90, 60, 4, 101, 93, 63, 58], ⟨345, true, (243947/1000000)⟩⟩, ⟨.polynomial 150, [92, 34, 1, 60, 58, 65, 81], ⟨237, true, (101683/500000)⟩⟩, ⟨.polynomial 139, [103, 30, 54, 36, 8, 99, 78], ⟨78, true, (164433/1000000)⟩⟩, ⟨.polynomial 124, [53, 108, 102, 39, 9, 99, 76], ⟨46, true, (117561/1000000)⟩⟩, ⟨.polynomial 110, [92, 66, 18, 101, 93, 60, 53], ⟨145, true, (65291/250000)⟩⟩, ⟨.polynomial 34, [66, 99, 1, 62, 107, 35, 90], ⟨346, true, (261147/1000000)⟩⟩, ⟨.polynomial 35, [108, 6, 106, 63, 66, 100, 91], ⟨367, true, (155259/1000000)⟩⟩]
def state67 : List Endpoint := [⟨367, true, (155259/1000000)⟩, ⟨346, true, (261147/1000000)⟩, ⟨145, true, (65291/250000)⟩, ⟨46, true, (117561/1000000)⟩, ⟨78, true, (164433/1000000)⟩, ⟨237, true, (101683/500000)⟩, ⟨345, true, (243947/1000000)⟩, ⟨279, true, (81373/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 36, [109, 32, 106, 64, 66, 101, 92], ⟨368, true, (239883/1000000)⟩⟩, ⟨.polynomial 141, [55, 63, 95, 102, 31, 8, 79], ⟨167, true, (81189/500000)⟩⟩, ⟨.polynomial 125, [31, 100, 62, 46, 109, 25, 60], ⟨57, true, (45911/200000)⟩⟩, ⟨.polynomial 111, [30, 97, 64, 45, 105, 27, 37], ⟨247, true, (238523/1000000)⟩⟩, ⟨.polynomial 126, [42, 98, 6, 51, 40, 63, 86], ⟨578, true, (96049/500000)⟩⟩, ⟨.polynomial 49, [114, 8, 6], ⟨34, true, (117927/250000)⟩⟩, ⟨.polynomial 151, [45, 114, 56], ⟨34, false, (753187/1000000)⟩⟩, ⟨.polynomial 50, [116, 114, 7], ⟨37, true, (341259/1000000)⟩⟩]
def state68 : List Endpoint := [⟨37, true, (341259/1000000)⟩, ⟨34, false, (753187/1000000)⟩, ⟨34, true, (117927/250000)⟩, ⟨578, true, (96049/500000)⟩, ⟨247, true, (238523/1000000)⟩, ⟨57, true, (45911/200000)⟩, ⟨167, true, (81189/500000)⟩, ⟨368, true, (239883/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 51, [117, 114, 7], ⟨38, true, (425883/1000000)⟩⟩, ⟨.polynomial 128, [1, 98, 107], ⟨79, false, (196031/500000)⟩⟩, ⟨.polynomial 53, [7, 14, 5], ⟨58, true, (293043/500000)⟩⟩, ⟨.polynomial 55, [15, 60, 25], ⟨89, true, (124853/200000)⟩⟩, ⟨.polynomial 152, [60, 8, 62], ⟨234, false, (275993/500000)⟩⟩, ⟨.polynomial 56, [18, 117, 31], ⟨235, true, (437311/1000000)⟩⟩, ⟨.polynomial 57, [19, 21, 112], ⟨239, true, (57389/125000)⟩⟩, ⟨.polynomial 153, [11, 78, 32], ⟨124, true, (723541/1000000)⟩⟩]
def state69 : List Endpoint := [⟨124, true, (723541/1000000)⟩, ⟨239, true, (57389/125000)⟩, ⟨235, true, (437311/1000000)⟩, ⟨234, false, (275993/500000)⟩, ⟨89, true, (124853/200000)⟩, ⟨58, true, (293043/500000)⟩, ⟨79, false, (196031/500000)⟩, ⟨38, true, (425883/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 59, [12, 23, 31], ⟨249, true, (36883/62500)⟩⟩, ⟨.polynomial 129, [121, 50, 72], ⟨125, false, (1519/2000)⟩⟩, ⟨.polynomial 61, [121, 120, 16], ⟨127, true, (174189/500000)⟩⟩, ⟨.polynomial 130, [122, 99, 45], ⟨168, false, (501397/1000000)⟩⟩, ⟨.polynomial 62, [123, 121, 39], ⟨129, true, (427651/1000000)⟩⟩, ⟨.polynomial 63, [2, 101, 115], ⟨278, false, (93013/250000)⟩⟩, ⟨.polynomial 64, [69, 29, 36], ⟨289, true, (312097/500000)⟩⟩, ⟨.polynomial 65, [23, 121, 75], ⟨369, true, (79701/200000)⟩⟩]
def state70 : List Endpoint := [⟨369, true, (79701/200000)⟩, ⟨289, true, (312097/500000)⟩, ⟨278, false, (93013/250000)⟩, ⟨129, true, (427651/1000000)⟩, ⟨168, false, (501397/1000000)⟩, ⟨127, true, (174189/500000)⟩, ⟨125, false, (1519/2000)⟩, ⟨249, true, (36883/62500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨369, true, (79701/200000)⟩, ⟨289, true, (312097/500000)⟩, ⟨278, false, (93013/250000)⟩, ⟨129, true, (427651/1000000)⟩, ⟨168, false, (501397/1000000)⟩, ⟨127, true, (174189/500000)⟩, ⟨125, false, (1519/2000)⟩, ⟨249, true, (36883/62500)⟩, ⟨124, true, (723541/1000000)⟩, ⟨239, true, (57389/125000)⟩, ⟨235, true, (437311/1000000)⟩, ⟨234, false, (275993/500000)⟩, ⟨89, true, (124853/200000)⟩, ⟨58, true, (293043/500000)⟩, ⟨79, false, (196031/500000)⟩, ⟨38, true, (425883/1000000)⟩, ⟨37, true, (341259/1000000)⟩, ⟨34, false, (753187/1000000)⟩, ⟨34, true, (117927/250000)⟩, ⟨578, true, (96049/500000)⟩, ⟨247, true, (238523/1000000)⟩, ⟨57, true, (45911/200000)⟩, ⟨167, true, (81189/500000)⟩, ⟨368, true, (239883/1000000)⟩, ⟨367, true, (155259/1000000)⟩, ⟨145, true, (65291/250000)⟩, ⟨46, true, (117561/1000000)⟩, ⟨78, true, (164433/1000000)⟩, ⟨345, true, (243947/1000000)⟩, ⟨279, true, (81373/500000)⟩, ⟨256, true, (115951/1000000)⟩, ⟨259, true, (182949/1000000)⟩, ⟨59, true, (59721/500000)⟩, ⟨358, true, (21487/100000)⟩, ⟨248, true, (30021/250000)⟩, ⟨48, true, (22661/125000)⟩, ⟨789, true, (46833/250000)⟩, ⟨479, true, (188859/1000000)⟩, ⟨478, false, (64039/250000)⟩, ⟨147, true, (29569/200000)⟩, ⟨357, true, (28189/200000)⟩, ⟨189, true, (3913/15625)⟩, ⟨149, true, (42597/200000)⟩, ⟨589, true, (24857/250000)⟩, ⟨359, true, (6747/50000)⟩, ⟨489, true, (48637/500000)⟩, ⟨268, true, (219033/1000000)⟩, ⟨246, true, (208913/1000000)⟩, ⟨69, true, (54671/250000)⟩, ⟨456, true, (427309/1000000)⟩, ⟨127, false, (223157/500000)⟩, ⟨128, true, (187703/250000)⟩, ⟨39, true, (46881/62500)⟩, ⟨35, true, (357799/500000)⟩, ⟨457, true, (97339/500000)⟩, ⟨278, true, (68529/250000)⟩, ⟨79, true, (109/400)⟩, ⟨678, false, (103993/500000)⟩, ⟨679, true, (75123/500000)⟩, ⟨579, true, (105737/1000000)⟩, ⟨678, true, (75481/500000)⟩, ⟨478, true, (105227/1000000)⟩, ⟨567, true, (28937/250000)⟩, ⟨467, true, (116883/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨145, false, (419988319/800000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨238, false, (10593033683/27500000000)⟩, ⟨123, false, (58354542029/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 66, 68, 69, 70, 71, 73, 75, 76, 77, 78, 83, 84, 85, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 66, [39, 63, 22], ⟨146, true, (213553/500000)⟩⟩, ⟨.polynomial 117, [64, 38, 59], ⟨469, true, (113997/250000)⟩⟩, ⟨.polynomial 131, [64, 21, 62], ⟨568, true, (57351/125000)⟩⟩, ⟨.polynomial 67, [25, 89, 63], ⟨168, true, (20317/50000)⟩⟩, ⟨.polynomial 132, [64, 62, 40], ⟨689, true, (24427/50000)⟩⟩, ⟨.polynomial 71, [62, 43], ⟨468, false, (138731/500000)⟩⟩, ⟨.polynomial 118, [16, 81], ⟨234, true, (146841/1000000)⟩⟩, ⟨.polynomial 119, [10, 57], ⟨179, true, (9643/40000)⟩⟩]
def state71 : List Endpoint := [⟨179, true, (9643/40000)⟩, ⟨234, true, (146841/1000000)⟩, ⟨468, false, (138731/500000)⟩, ⟨689, true, (24427/50000)⟩, ⟨168, true, (20317/50000)⟩, ⟨568, true, (57351/125000)⟩, ⟨469, true, (113997/250000)⟩, ⟨146, true, (213553/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 73, [33], ⟨134, false, (184709/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [94, 55, 107, 112, 109, 29, 70], ⟨467, true, (59511/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [94, 103, 58, 113, 31, 106, 69], ⟨567, true, (3677/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [94, 51, 32, 27, 46, 103, 100], ⟨478, true, (107357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [94, 35, 110, 113, 65, 25], ⟨56, true, (529/2500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [95, 36, 111, 114, 65, 25], ⟨69, true, (111707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [96, 37, 112, 115, 97, 47], ⟨356, false, (549999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [96, 15, 1, 116, 96], ⟨69, false, (10463/31250)⟩⟩]
def state72 : List Endpoint := [⟨69, false, (10463/31250)⟩, ⟨356, false, (549999/1000000)⟩, ⟨69, true, (111707/500000)⟩, ⟨56, true, (529/2500)⟩, ⟨478, true, (107357/1000000)⟩, ⟨567, true, (3677/31250)⟩, ⟨467, true, (59511/500000)⟩, ⟨134, false, (184709/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [97, 16, 2, 117, 97], ⟨369, false, (509907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [98, 17, 3, 118, 52, 109, 62], ⟨468, true, (136059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [99, 108, 74, 34, 31, 51, 61], ⟨578, true, (192269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [99, 73, 40, 119, 117, 1, 16], ⟨678, true, (156629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, true⟩, [94, 19, 115, 67, 95, 87], ⟨456, false, (35617/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [95, 20, 116, 68, 52, 109, 108], ⟨569, true, (137111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [96, 61, 27, 42, 53, 110, 109], ⟨579, true, (108269/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [96, 4, 78, 119, 116, 1, 18], ⟨679, true, (157521/1000000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (157521/1000000)⟩, ⟨579, true, (108269/1000000)⟩, ⟨569, true, (137111/1000000)⟩, ⟨456, false, (35617/62500)⟩, ⟨678, true, (156629/1000000)⟩, ⟨578, true, (192269/1000000)⟩, ⟨468, true, (136059/1000000)⟩, ⟨369, false, (509907/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 7,8, false⟩, [74, 46, 118, 119, 26, 110], ⟨678, false, (98811/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, true⟩, [97, 21, 71, 120, 103, 102], ⟨236, false, (53873/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [98, 22, 72, 121, 98], ⟨268, false, (31409/100000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [99, 23, 73, 122, 30, 68], ⟨169, true, (12113/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,4, true⟩, [100, 114, 83, 33, 39, 19, 120], ⟨347, false, (361213/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [100, 1, 122, 124, 37, 36], ⟨246, true, (213593/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [101, 2, 123, 125, 81, 31], ⟨268, true, (111783/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [102, 3, 124, 126, 105, 73], ⟨146, false, (553079/1000000)⟩⟩]
def state74 : List Endpoint := [⟨146, false, (553079/1000000)⟩, ⟨268, true, (111783/500000)⟩, ⟨246, true, (213593/1000000)⟩, ⟨347, false, (361213/1000000)⟩, ⟨169, true, (12113/50000)⟩, ⟨268, false, (31409/100000)⟩, ⟨236, false, (53873/200000)⟩, ⟨678, false, (98811/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨146, false, (553079/1000000)⟩, ⟨268, true, (111783/500000)⟩, ⟨246, true, (213593/1000000)⟩, ⟨347, false, (361213/1000000)⟩, ⟨169, true, (12113/50000)⟩, ⟨268, false, (31409/100000)⟩, ⟨236, false, (53873/200000)⟩, ⟨678, false, (98811/500000)⟩, ⟨679, true, (157521/1000000)⟩, ⟨579, true, (108269/1000000)⟩, ⟨456, false, (35617/62500)⟩, ⟨678, true, (156629/1000000)⟩, ⟨468, true, (136059/1000000)⟩, ⟨369, false, (509907/1000000)⟩, ⟨69, false, (10463/31250)⟩, ⟨356, false, (549999/1000000)⟩, ⟨69, true, (111707/500000)⟩, ⟨56, true, (529/2500)⟩, ⟨478, true, (107357/1000000)⟩, ⟨567, true, (3677/31250)⟩, ⟨467, true, (59511/500000)⟩, ⟨179, true, (9643/40000)⟩, ⟨234, true, (146841/1000000)⟩, ⟨468, false, (138731/500000)⟩, ⟨568, true, (57351/125000)⟩, ⟨469, true, (113997/250000)⟩, ⟨278, false, (93013/250000)⟩, ⟨129, true, (427651/1000000)⟩, ⟨168, false, (501397/1000000)⟩, ⟨127, true, (174189/500000)⟩, ⟨125, false, (1519/2000)⟩, ⟨239, true, (57389/125000)⟩, ⟨79, false, (196031/500000)⟩, ⟨38, true, (425883/1000000)⟩, ⟨37, true, (341259/1000000)⟩, ⟨34, false, (753187/1000000)⟩, ⟨34, true, (117927/250000)⟩, ⟨247, true, (238523/1000000)⟩, ⟨57, true, (45911/200000)⟩, ⟨167, true, (81189/500000)⟩, ⟨367, true, (155259/1000000)⟩, ⟨145, true, (65291/250000)⟩, ⟨46, true, (117561/1000000)⟩, ⟨78, true, (164433/1000000)⟩, ⟨345, true, (243947/1000000)⟩, ⟨279, true, (81373/500000)⟩, ⟨256, true, (115951/1000000)⟩, ⟨259, true, (182949/1000000)⟩, ⟨59, true, (59721/500000)⟩, ⟨358, true, (21487/100000)⟩, ⟨248, true, (30021/250000)⟩, ⟨48, true, (22661/125000)⟩, ⟨789, true, (46833/250000)⟩, ⟨147, true, (29569/200000)⟩, ⟨357, true, (28189/200000)⟩, ⟨149, true, (42597/200000)⟩, ⟨589, true, (24857/250000)⟩, ⟨359, true, (6747/50000)⟩, ⟨489, true, (48637/500000)⟩, ⟨456, true, (427309/1000000)⟩, ⟨128, true, (187703/250000)⟩, ⟨39, true, (46881/62500)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨239, false, (334619/500000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 34, 35, 36, 37, 38, 41, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 74, 75, 76, 77, 81, 83, 84, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,1, true⟩, [68, 4, 88, 90, 30, 82], ⟨156, false, (497401/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [16, 20, 41, 55, 62, 49, 17], ⟨79, true, (56201/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,3, true⟩, [15, 10, 87, 42, 8, 75], ⟨237, false, (77913/200000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 4,5, false⟩, [16, 11, 88, 43, 47, 62, 86], ⟨457, true, (50151/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [17, 12, 89, 44, 53, 28, 60], ⟨578, true, (50159/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,5, true⟩, [15, 24, 25, 1, 15], ⟨457, false, (166593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 4,1, true⟩, [16, 25, 26, 2, 47, 6], ⟨147, false, (134411/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [7, 46, 27, 60, 57, 67, 8], ⟨278, true, (141739/500000)⟩⟩]
def state75 : List Endpoint := [⟨278, true, (141739/500000)⟩, ⟨147, false, (134411/500000)⟩, ⟨457, false, (166593/500000)⟩, ⟨578, true, (50159/250000)⟩, ⟨457, true, (50151/250000)⟩, ⟨237, false, (77913/200000)⟩, ⟨79, true, (56201/200000)⟩, ⟨156, false, (497401/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [36, 19, 89, 47, 35, 96, 75], ⟨279, false, (268627/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [37, 20, 90, 48, 50, 68, 93], ⟨457, true, (10377/50000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,9, false⟩, [38, 21, 91, 49, 65, 35, 68], ⟨479, true, (39991/200000)⟩⟩, ⟨.polynomial 75, [105, 30], ⟨35, true, (358757/500000)⟩⟩, ⟨.polynomial 0, [106, 20], ⟨39, true, (757371/1000000)⟩⟩, ⟨.polynomial 1, [102, 24], ⟨128, true, (756479/1000000)⟩⟩, ⟨.polynomial 77, [112, 56, 16], ⟨24, true, (212077/500000)⟩⟩, ⟨.polynomial 78, [113, 32, 61], ⟨25, true, (420551/1000000)⟩⟩]
def state76 : List Endpoint := [⟨25, true, (420551/1000000)⟩, ⟨24, true, (212077/500000)⟩, ⟨128, true, (756479/1000000)⟩, ⟨39, true, (757371/1000000)⟩, ⟨35, true, (358757/500000)⟩, ⟨479, true, (39991/200000)⟩, ⟨457, true, (10377/50000)⟩, ⟨279, false, (268627/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 144, [111, 14, 5], ⟨49, true, (14349/25000)⟩⟩, ⟨.polynomial 83, [55, 60, 12], ⟨58, true, (9291/15625)⟩⟩, ⟨.polynomial 85, [61, 16, 70], ⟨89, true, (63277/100000)⟩⟩, ⟨.polynomial 3, [56, 110, 9], ⟨245, true, (539063/1000000)⟩⟩, ⟨.polynomial 154, [57, 49, 73], ⟨124, true, (367373/500000)⟩⟩, ⟨.polynomial 89, [58, 66, 10], ⟨249, true, (75153/125000)⟩⟩, ⟨.polynomial 91, [113, 14, 17], ⟨258, true, (288557/500000)⟩⟩, ⟨.polynomial 133, [92, 113, 24], ⟨168, false, (15527/31250)⟩⟩]
def state77 : List Endpoint := [⟨168, false, (15527/31250)⟩, ⟨258, true, (288557/500000)⟩, ⟨249, true, (75153/125000)⟩, ⟨124, true, (367373/500000)⟩, ⟨245, true, (539063/1000000)⟩, ⟨89, true, (63277/100000)⟩, ⟨58, true, (9291/15625)⟩, ⟨49, true, (14349/25000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 4, [114, 112, 28], ⟨129, true, (21413/50000)⟩⟩, ⟨.polynomial 93, [17, 70, 77], ⟨289, true, (158389/250000)⟩⟩, ⟨.polynomial 155, [80, 66, 45], ⟨356, true, (103467/250000)⟩⟩, ⟨.polynomial 94, [67, 112, 35], ⟨369, true, (20289/50000)⟩⟩, ⟨.polynomial 95, [18, 48, 47], ⟨456, true, (222113/500000)⟩⟩, ⟨.polynomial 156, [82, 49, 68], ⟨146, true, (85849/200000)⟩⟩, ⟨.polynomial 157, [50, 19, 38], ⟨469, true, (238249/500000)⟩⟩, ⟨.polynomial 96, [50, 26, 42], ⟨568, true, (474929/1000000)⟩⟩]
def state78 : List Endpoint := [⟨568, true, (474929/1000000)⟩, ⟨469, true, (238249/500000)⟩, ⟨146, true, (85849/200000)⟩, ⟨456, true, (222113/500000)⟩, ⟨369, true, (20289/50000)⟩, ⟨356, true, (103467/250000)⟩, ⟨289, true, (158389/250000)⟩, ⟨129, true, (21413/50000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 134, [71, 113, 43], ⟨168, true, (412007/1000000)⟩⟩, ⟨.polynomial 134, [9, 114, 44], ⟨167, false, (49447/200000)⟩⟩, ⟨.polynomial 97, [45, 42, 86], ⟨689, true, (250741/500000)⟩⟩, ⟨.polynomial 6, [131, 16, 22, 128, 112], ⟨69, true, (225979/1000000)⟩⟩, ⟨.polynomial 9, [126, 10, 22, 124, 104], ⟨268, true, (22601/100000)⟩⟩, ⟨.polynomial 10, [25, 124, 70, 81, 72], ⟨358, true, (56633/250000)⟩⟩, ⟨.polynomial 158, [71, 95, 25, 0, 116], ⟨389, true, (13213/50000)⟩⟩, ⟨.polynomial 145, [90, 122, 22, 123, 114], ⟨489, true, (50897/500000)⟩⟩]
def state79 : List Endpoint := [⟨489, true, (50897/500000)⟩, ⟨389, true, (13213/50000)⟩, ⟨358, true, (56633/250000)⟩, ⟨268, true, (22601/100000)⟩, ⟨69, true, (225979/1000000)⟩, ⟨689, true, (250741/500000)⟩, ⟨167, false, (49447/200000)⟩, ⟨168, true, (412007/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨489, true, (50897/500000)⟩, ⟨389, true, (13213/50000)⟩, ⟨268, true, (22601/100000)⟩, ⟨69, true, (225979/1000000)⟩, ⟨689, true, (250741/500000)⟩, ⟨167, false, (49447/200000)⟩, ⟨168, true, (412007/1000000)⟩, ⟨568, true, (474929/1000000)⟩, ⟨469, true, (238249/500000)⟩, ⟨146, true, (85849/200000)⟩, ⟨456, true, (222113/500000)⟩, ⟨369, true, (20289/50000)⟩, ⟨356, true, (103467/250000)⟩, ⟨129, true, (21413/50000)⟩, ⟨168, false, (15527/31250)⟩, ⟨258, true, (288557/500000)⟩, ⟨249, true, (75153/125000)⟩, ⟨124, true, (367373/500000)⟩, ⟨245, true, (539063/1000000)⟩, ⟨58, true, (9291/15625)⟩, ⟨49, true, (14349/25000)⟩, ⟨25, true, (420551/1000000)⟩, ⟨24, true, (212077/500000)⟩, ⟨128, true, (756479/1000000)⟩, ⟨39, true, (757371/1000000)⟩, ⟨35, true, (358757/500000)⟩, ⟨457, true, (10377/50000)⟩, ⟨279, false, (268627/1000000)⟩, ⟨278, true, (141739/500000)⟩, ⟨147, false, (134411/500000)⟩, ⟨457, false, (166593/500000)⟩, ⟨237, false, (77913/200000)⟩, ⟨156, false, (497401/1000000)⟩, ⟨146, false, (553079/1000000)⟩, ⟨347, false, (361213/1000000)⟩, ⟨268, false, (31409/100000)⟩, ⟨678, false, (98811/500000)⟩, ⟨679, true, (157521/1000000)⟩, ⟨579, true, (108269/1000000)⟩, ⟨678, true, (156629/1000000)⟩, ⟨468, true, (136059/1000000)⟩, ⟨369, false, (509907/1000000)⟩, ⟨69, false, (10463/31250)⟩, ⟨356, false, (549999/1000000)⟩, ⟨478, true, (107357/1000000)⟩, ⟨567, true, (3677/31250)⟩, ⟨467, true, (59511/500000)⟩, ⟨179, true, (9643/40000)⟩, ⟨234, true, (146841/1000000)⟩, ⟨468, false, (138731/500000)⟩, ⟨278, false, (93013/250000)⟩, ⟨127, true, (174189/500000)⟩, ⟨125, false, (1519/2000)⟩, ⟨239, true, (57389/125000)⟩, ⟨79, false, (196031/500000)⟩, ⟨38, true, (425883/1000000)⟩, ⟨37, true, (341259/1000000)⟩, ⟨34, true, (117927/250000)⟩, ⟨247, true, (238523/1000000)⟩, ⟨57, true, (45911/200000)⟩, ⟨145, true, (65291/250000)⟩, ⟨78, true, (164433/1000000)⟩, ⟨345, true, (243947/1000000)⟩, ⟨259, true, (182949/1000000)⟩, ⟨59, true, (59721/500000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨345, false, (821840859/1562500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 37, 39, 40, 43, 45, 47, 48, 49, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 66, 69, 70, 71, 72, 73, 74, 76, 77, 78, 81, 83, 84, 87, 88, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 159, [48, 86, 18, 89, 69], ⟨248, true, (121277/1000000)⟩⟩, ⟨.polynomial 14, [18, 87, 0, 61, 76], ⟨148, true, (5887/40000)⟩⟩, ⟨.polynomial 15, [27, 87, 66, 64, 79], ⟨359, true, (17367/125000)⟩⟩, ⟨.polynomial 135, [18, 88, 66, 89, 78], ⟨589, true, (104027/1000000)⟩⟩, ⟨.polynomial 17, [21, 88, 17, 64, 56], ⟨149, true, (237231/1000000)⟩⟩, ⟨.polynomial 136, [28, 0, 18, 3, 79], ⟨189, true, (278429/1000000)⟩⟩, ⟨.polynomial 160, [98, 0, 19, 12, 78], ⟨169, true, (248749/1000000)⟩⟩, ⟨.polynomial 161, [105, 14, 102, 19, 73], ⟨56, true, (53521/250000)⟩⟩]
def state80 : List Endpoint := [⟨56, true, (53521/250000)⟩, ⟨169, true, (248749/1000000)⟩, ⟨189, true, (278429/1000000)⟩, ⟨149, true, (237231/1000000)⟩, ⟨589, true, (104027/1000000)⟩, ⟨359, true, (17367/125000)⟩, ⟨148, true, (5887/40000)⟩, ⟨248, true, (121277/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 102, [106, 12, 103, 19, 50], ⟨368, true, (50401/200000)⟩⟩, ⟨.polynomial 162, [51, 23, 104, 2, 13], ⟨16, false, (285603/1000000)⟩⟩, ⟨.polynomial 163, [102, 18, 100, 19, 75], ⟨246, true, (218233/1000000)⟩⟩, ⟨.polynomial 146, [103, 15, 101, 17, 46], ⟨169, true, (135239/500000)⟩⟩, ⟨.polynomial 137, [68, 50, 71, 99, 66], ⟨357, true, (148691/1000000)⟩⟩, ⟨.polynomial 138, [71, 96, 64, 57, 63], ⟨147, true, (40037/250000)⟩⟩, ⟨.polynomial 138, [64, 43, 72, 97, 65], ⟨478, false, (27927/125000)⟩⟩, ⟨.polynomial 147, [1, 52, 61, 62, 20], ⟨479, true, (218091/1000000)⟩⟩]
def state81 : List Endpoint := [⟨479, true, (218091/1000000)⟩, ⟨478, false, (27927/125000)⟩, ⟨147, true, (40037/250000)⟩, ⟨357, true, (148691/1000000)⟩, ⟨169, true, (135239/500000)⟩, ⟨246, true, (218233/1000000)⟩, ⟨16, false, (285603/1000000)⟩, ⟨368, true, (50401/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 148, [99, 53, 63, 55, 21], ⟨789, true, (211979/1000000)⟩⟩, ⟨.polynomial 104, [72, 103, 36, 106, 85], ⟨48, true, (189177/1000000)⟩⟩, ⟨.polynomial 164, [112, 104, 33, 107, 86], ⟨248, true, (124223/1000000)⟩⟩, ⟨.polynomial 105, [108, 26, 10, 105, 68], ⟨358, true, (121827/500000)⟩⟩, ⟨.polynomial 106, [36, 104, 33, 105, 87], ⟨259, true, (191517/1000000)⟩⟩, ⟨.polynomial 165, [106, 9, 29, 105, 88], ⟨569, true, (138961/1000000)⟩⟩, ⟨.polynomial 107, [0, 124, 112, 47, 1, 120, 100], ⟨256, true, (29487/250000)⟩⟩, ⟨.polynomial 166, [116, 43, 61, 45, 2, 120, 100], ⟨279, true, (169727/1000000)⟩⟩]
def state82 : List Endpoint := [⟨279, true, (169727/1000000)⟩, ⟨256, true, (29487/250000)⟩, ⟨569, true, (138961/1000000)⟩, ⟨259, true, (191517/1000000)⟩, ⟨358, true, (121827/500000)⟩, ⟨248, true, (124223/1000000)⟩, ⟨48, true, (189177/1000000)⟩, ⟨789, true, (211979/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 167, [61, 79, 111, 119, 35, 85, 100], ⟨367, true, (1039/6250)⟩⟩, ⟨.polynomial 139, [122, 40, 69, 46, 7, 118, 100], ⟨78, true, (42831/250000)⟩⟩, ⟨.polynomial 124, [66, 127, 121, 43, 8, 118, 98], ⟨46, true, (30297/250000)⟩⟩, ⟨.polynomial 110, [111, 85, 22, 120, 112, 78, 54], ⟨145, true, (142659/500000)⟩⟩, ⟨.polynomial 140, [22, 121, 24, 79, 112, 56, 55], ⟨158, true, (65889/200000)⟩⟩, ⟨.polynomial 34, [86, 119, 2, 82, 127, 45, 110], ⟨346, true, (34513/125000)⟩⟩, ⟨.polynomial 141, [69, 43, 113, 120, 36, 6, 100], ⟨167, true, (4359/25000)⟩⟩, ⟨.polynomial 125, [23, 118, 76, 55, 127, 28, 72], ⟨57, true, (239153/1000000)⟩⟩]
def state83 : List Endpoint := [⟨57, true, (239153/1000000)⟩, ⟨167, true, (4359/25000)⟩, ⟨346, true, (34513/125000)⟩, ⟨158, true, (65889/200000)⟩, ⟨145, true, (142659/500000)⟩, ⟨46, true, (30297/250000)⟩, ⟨78, true, (42831/250000)⟩, ⟨367, true, (1039/6250)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨57, true, (239153/1000000)⟩, ⟨167, true, (4359/25000)⟩, ⟨346, true, (34513/125000)⟩, ⟨158, true, (65889/200000)⟩, ⟨145, true, (142659/500000)⟩, ⟨46, true, (30297/250000)⟩, ⟨78, true, (42831/250000)⟩, ⟨367, true, (1039/6250)⟩, ⟨279, true, (169727/1000000)⟩, ⟨256, true, (29487/250000)⟩, ⟨569, true, (138961/1000000)⟩, ⟨259, true, (191517/1000000)⟩, ⟨358, true, (121827/500000)⟩, ⟨248, true, (124223/1000000)⟩, ⟨48, true, (189177/1000000)⟩, ⟨789, true, (211979/1000000)⟩, ⟨479, true, (218091/1000000)⟩, ⟨478, false, (27927/125000)⟩, ⟨147, true, (40037/250000)⟩, ⟨357, true, (148691/1000000)⟩, ⟨169, true, (135239/500000)⟩, ⟨246, true, (218233/1000000)⟩, ⟨16, false, (285603/1000000)⟩, ⟨368, true, (50401/200000)⟩, ⟨56, true, (53521/250000)⟩, ⟨149, true, (237231/1000000)⟩, ⟨589, true, (104027/1000000)⟩, ⟨148, true, (5887/40000)⟩, ⟨489, true, (50897/500000)⟩, ⟨389, true, (13213/50000)⟩, ⟨268, true, (22601/100000)⟩, ⟨69, true, (225979/1000000)⟩, ⟨168, true, (412007/1000000)⟩, ⟨456, true, (222113/500000)⟩, ⟨168, false, (15527/31250)⟩, ⟨258, true, (288557/500000)⟩, ⟨128, true, (756479/1000000)⟩, ⟨39, true, (757371/1000000)⟩, ⟨457, true, (10377/50000)⟩, ⟨457, false, (166593/500000)⟩, ⟨237, false, (77913/200000)⟩, ⟨156, false, (497401/1000000)⟩, ⟨146, false, (553079/1000000)⟩, ⟨347, false, (361213/1000000)⟩, ⟨678, false, (98811/500000)⟩, ⟨679, true, (157521/1000000)⟩, ⟨579, true, (108269/1000000)⟩, ⟨678, true, (156629/1000000)⟩, ⟨468, true, (136059/1000000)⟩, ⟨356, false, (549999/1000000)⟩, ⟨478, true, (107357/1000000)⟩, ⟨567, true, (3677/31250)⟩, ⟨467, true, (59511/500000)⟩, ⟨179, true, (9643/40000)⟩, ⟨127, true, (174189/500000)⟩, ⟨38, true, (425883/1000000)⟩, ⟨37, true, (341259/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 32, 33, 34, 35, 38, 42, 46, 47, 55, 56, 58, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 83, 87, 88, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 168, [54, 48, 74, 21, 36, 52, 42], ⟨278, true, (285191/1000000)⟩⟩, ⟨.polynomial 169, [56, 17, 30, 88, 38, 51, 68], ⟨347, true, (231949/1000000)⟩⟩, ⟨.polynomial 170, [58, 12, 80, 26, 39, 53, 51], ⟨79, true, (284449/1000000)⟩⟩, ⟨.polynomial 171, [38, 23, 29, 86, 14, 35, 64], ⟨156, true, (9153/31250)⟩⟩, ⟨.polynomial 111, [25, 78, 56, 40, 86, 31, 38], ⟨247, true, (124803/500000)⟩⟩, ⟨.polynomial 43, [82, 12, 17, 57, 85, 56, 49], ⟨345, true, (280349/1000000)⟩⟩, ⟨.polynomial 172, [86, 51, 34, 13, 35, 58, 50], ⟨349, true, (159457/500000)⟩⟩, ⟨.polynomial 173, [11, 54, 3, 57, 40, 81, 49], ⟨578, true, (4247/20000)⟩⟩]
def state84 : List Endpoint := [⟨578, true, (4247/20000)⟩, ⟨349, true, (159457/500000)⟩, ⟨345, true, (280349/1000000)⟩, ⟨247, true, (124803/500000)⟩, ⟨156, true, (9153/31250)⟩, ⟨79, true, (284449/1000000)⟩, ⟨347, true, (231949/1000000)⟩, ⟨278, true, (285191/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 49, [96, 13, 10], ⟨34, true, (122573/250000)⟩⟩, ⟨.polynomial 174, [65, 9, 28], ⟨35, true, (729103/1000000)⟩⟩, ⟨.polynomial 50, [98, 96, 17], ⟨37, true, (4403/12500)⟩⟩, ⟨.polynomial 51, [99, 96, 34], ⟨38, true, (87601/200000)⟩⟩, ⟨.polynomial 128, [81, 9, 90], ⟨37, false, (56109/125000)⟩⟩, ⟨.polynomial 128, [2, 82, 91], ⟨79, false, (381081/1000000)⟩⟩, ⟨.polynomial 113, [101, 14, 52], ⟨45, true, (539693/1000000)⟩⟩, ⟨.polynomial 175, [39, 37, 56], ⟨15, false, (14223/25000)⟩⟩]
def state85 : List Endpoint := [⟨15, false, (14223/25000)⟩, ⟨45, true, (539693/1000000)⟩, ⟨79, false, (381081/1000000)⟩, ⟨37, false, (56109/125000)⟩, ⟨38, true, (87601/200000)⟩, ⟨37, true, (4403/12500)⟩, ⟨35, true, (729103/1000000)⟩, ⟨34, true, (122573/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 53, [16, 22, 8], ⟨58, true, (622827/1000000)⟩⟩, ⟨.polynomial 55, [23, 14, 32], ⟨89, true, (83469/125000)⟩⟩, ⟨.polynomial 152, [58, 13, 61], ⟨234, false, (125293/250000)⟩⟩, ⟨.polynomial 153, [14, 73, 37], ⟨124, true, (189533/250000)⟩⟩, ⟨.polynomial 59, [15, 28, 36], ⟨249, true, (39839/62500)⟩⟩, ⟨.polynomial 116, [30, 104, 17], ⟨125, true, (125961/250000)⟩⟩, ⟨.polynomial 61, [105, 104, 23], ⟨127, true, (9009/25000)⟩⟩, ⟨.polynomial 130, [106, 86, 53], ⟨168, false, (24721/50000)⟩⟩]
def state86 : List Endpoint := [⟨168, false, (24721/50000)⟩, ⟨127, true, (9009/25000)⟩, ⟨125, true, (125961/250000)⟩, ⟨249, true, (39839/62500)⟩, ⟨124, true, (189533/250000)⟩, ⟨234, false, (125293/250000)⟩, ⟨89, true, (83469/125000)⟩, ⟨58, true, (622827/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 62, [107, 105, 44], ⟨129, true, (228239/500000)⟩⟩, ⟨.polynomial 63, [88, 24, 99], ⟨127, false, (435239/1000000)⟩⟩, ⟨.polynomial 63, [3, 89, 100], ⟨278, false, (36007/100000)⟩⟩, ⟨.polynomial 64, [26, 35, 42], ⟨289, true, (666897/1000000)⟩⟩, ⟨.polynomial 176, [26, 107, 46], ⟨134, true, (485097/1000000)⟩⟩, ⟨.polynomial 65, [36, 107, 74], ⟨369, true, (416761/1000000)⟩⟩, ⟨.polynomial 66, [48, 82, 31], ⟨146, true, (45353/100000)⟩⟩, ⟨.polynomial 117, [83, 47, 76], ⟨469, true, (247317/500000)⟩⟩]
def state87 : List Endpoint := [⟨469, true, (247317/500000)⟩, ⟨146, true, (45353/100000)⟩, ⟨369, true, (416761/1000000)⟩, ⟨134, true, (485097/1000000)⟩, ⟨289, true, (666897/1000000)⟩, ⟨278, false, (36007/100000)⟩, ⟨127, false, (435239/1000000)⟩, ⟨129, true, (228239/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 131, [83, 24, 79], ⟨568, true, (486643/1000000)⟩⟩, ⟨.polynomial 67, [34, 9, 80], ⟨178, false, (163431/1000000)⟩⟩, ⟨.polynomial 67, [35, 108, 81], ⟨168, true, (423989/1000000)⟩⟩, ⟨.polynomial 177, [1, 88, 50], ⟨189, true, (289623/1000000)⟩⟩, ⟨.polynomial 132, [83, 81, 51], ⟨689, true, (526129/1000000)⟩⟩, ⟨.polynomial 178, [25, 24], ⟨378, true, (245817/1000000)⟩⟩, ⟨.polynomial 71, [82, 55], ⟨468, false, (252841/1000000)⟩⟩, ⟨.polynomial 119, [14, 13], ⟨179, true, (262267/1000000)⟩⟩]
def state88 : List Endpoint := [⟨179, true, (262267/1000000)⟩, ⟨468, false, (252841/1000000)⟩, ⟨378, true, (245817/1000000)⟩, ⟨689, true, (526129/1000000)⟩, ⟨189, true, (289623/1000000)⟩, ⟨168, true, (423989/1000000)⟩, ⟨178, false, (163431/1000000)⟩, ⟨568, true, (486643/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨179, true, (262267/1000000)⟩, ⟨468, false, (252841/1000000)⟩, ⟨378, true, (245817/1000000)⟩, ⟨689, true, (526129/1000000)⟩, ⟨189, true, (289623/1000000)⟩, ⟨168, true, (423989/1000000)⟩, ⟨568, true, (486643/1000000)⟩, ⟨469, true, (247317/500000)⟩, ⟨146, true, (45353/100000)⟩, ⟨369, true, (416761/1000000)⟩, ⟨134, true, (485097/1000000)⟩, ⟨289, true, (666897/1000000)⟩, ⟨278, false, (36007/100000)⟩, ⟨127, false, (435239/1000000)⟩, ⟨129, true, (228239/500000)⟩, ⟨168, false, (24721/50000)⟩, ⟨127, true, (9009/25000)⟩, ⟨125, true, (125961/250000)⟩, ⟨249, true, (39839/62500)⟩, ⟨124, true, (189533/250000)⟩, ⟨234, false, (125293/250000)⟩, ⟨89, true, (83469/125000)⟩, ⟨58, true, (622827/1000000)⟩, ⟨15, false, (14223/25000)⟩, ⟨45, true, (539693/1000000)⟩, ⟨79, false, (381081/1000000)⟩, ⟨38, true, (87601/200000)⟩, ⟨37, true, (4403/12500)⟩, ⟨35, true, (729103/1000000)⟩, ⟨34, true, (122573/250000)⟩, ⟨578, true, (4247/20000)⟩, ⟨349, true, (159457/500000)⟩, ⟨345, true, (280349/1000000)⟩, ⟨247, true, (124803/500000)⟩, ⟨79, true, (284449/1000000)⟩, ⟨278, true, (285191/1000000)⟩, ⟨57, true, (239153/1000000)⟩, ⟨167, true, (4359/25000)⟩, ⟨158, true, (65889/200000)⟩, ⟨145, true, (142659/500000)⟩, ⟨46, true, (30297/250000)⟩, ⟨78, true, (42831/250000)⟩, ⟨367, true, (1039/6250)⟩, ⟨279, true, (169727/1000000)⟩, ⟨256, true, (29487/250000)⟩, ⟨259, true, (191517/1000000)⟩, ⟨358, true, (121827/500000)⟩, ⟨248, true, (124223/1000000)⟩, ⟨48, true, (189177/1000000)⟩, ⟨789, true, (211979/1000000)⟩, ⟨147, true, (40037/250000)⟩, ⟨357, true, (148691/1000000)⟩, ⟨246, true, (218233/1000000)⟩, ⟨368, true, (50401/200000)⟩, ⟨149, true, (237231/1000000)⟩, ⟨589, true, (104027/1000000)⟩, ⟨489, true, (50897/500000)⟩, ⟨268, true, (22601/100000)⟩, ⟨69, true, (225979/1000000)⟩, ⟨456, true, (222113/500000)⟩, ⟨128, true, (756479/1000000)⟩, ⟨39, true, (757371/1000000)⟩, ⟨457, false, (166593/500000)⟩, ⟨347, false, (361213/1000000)⟩, ⟨579, true, (108269/1000000)⟩, ⟨478, true, (107357/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨258, false, (378763439841/500000000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨29, false, (3096001193301/5500000000000)⟩, ⟨28, false, (3100700139201/5500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 58, 59, 61, 63, 65, 66, 68, 70, 71, 73, 76, 77, 79, 83, 86, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 179, [62, 63], ⟨345, false, (128761/250000)⟩⟩, ⟨.polynomial 73, [40], ⟨134, false, (357341/500000)⟩⟩, ⟨.polynomial 73, [12], ⟨145, false, (514903/1000000)⟩⟩, ⟨.polynomial 74, [35], ⟨135, false, (719651/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 61, 97, 102, 99, 37, 69], ⟨467, true, (60601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [86, 94, 63, 103, 41, 97, 69], ⟨567, true, (119669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [86, 57, 42, 33, 54, 94, 92], ⟨478, true, (109499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [86, 60, 100, 103, 35, 29], ⟨56, true, (27471/125000)⟩⟩]
def state89 : List Endpoint := [⟨56, true, (27471/125000)⟩, ⟨478, true, (109499/1000000)⟩, ⟨567, true, (119669/1000000)⟩, ⟨467, true, (60601/500000)⟩, ⟨135, false, (719651/1000000)⟩, ⟨145, false, (514903/1000000)⟩, ⟨134, false, (357341/500000)⟩, ⟨345, false, (128761/250000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [87, 61, 101, 104, 69, 29], ⟨69, true, (115833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [88, 62, 102, 105, 89, 55], ⟨356, false, (13633/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,3, true⟩, [88, 19, 1, 106, 88], ⟨36, false, (88947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [89, 20, 2, 107, 89], ⟨69, false, (3957/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,4, false⟩, [90, 21, 3, 108, 41, 43], ⟨346, true, (11327/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [91, 22, 4, 109, 91], ⟨369, false, (100331/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [92, 23, 5, 110, 62, 102, 70], ⟨468, true, (142497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [93, 102, 49, 42, 39, 47, 100], ⟨457, true, (103883/500000)⟩⟩]
def state90 : List Endpoint := [⟨457, true, (103883/500000)⟩, ⟨468, true, (142497/1000000)⟩, ⟨369, false, (100331/200000)⟩, ⟨346, true, (11327/40000)⟩, ⟨69, false, (3957/12500)⟩, ⟨36, false, (88947/500000)⟩, ⟨356, false, (13633/25000)⟩, ⟨69, true, (115833/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,1, true⟩, [94, 103, 50, 43, 39, 12, 100], ⟨157, false, (178137/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [94, 1, 53, 112, 110, 2, 23], ⟨678, true, (163211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [92, 26, 109, 70, 63, 103, 102], ⟨569, true, (72151/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [93, 69, 35, 52, 64, 104, 103], ⟨579, true, (22223/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 6,9, true⟩, [93, 50, 55, 112, 109, 1, 23], ⟨679, true, (10343/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,8, false⟩, [34, 58, 111, 112, 33, 104], ⟨678, false, (93161/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,8, true⟩, [94, 27, 79, 113, 94], ⟨268, false, (296441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 5,1, false⟩, [95, 28, 80, 114, 40, 61], ⟨156, true, (300287/1000000)⟩⟩]
def state91 : List Endpoint := [⟨156, true, (300287/1000000)⟩, ⟨268, false, (296441/1000000)⟩, ⟨678, false, (93161/500000)⟩, ⟨679, true, (10343/62500)⟩, ⟨579, true, (22223/200000)⟩, ⟨569, true, (72151/500000)⟩, ⟨678, true, (163211/1000000)⟩, ⟨157, false, (178137/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨156, true, (300287/1000000)⟩, ⟨268, false, (296441/1000000)⟩, ⟨678, false, (93161/500000)⟩, ⟨679, true, (10343/62500)⟩, ⟨579, true, (22223/200000)⟩, ⟨678, true, (163211/1000000)⟩, ⟨157, false, (178137/500000)⟩, ⟨468, true, (142497/1000000)⟩, ⟨369, false, (100331/200000)⟩, ⟨346, true, (11327/40000)⟩, ⟨69, false, (3957/12500)⟩, ⟨36, false, (88947/500000)⟩, ⟨356, false, (13633/25000)⟩, ⟨69, true, (115833/500000)⟩, ⟨56, true, (27471/125000)⟩, ⟨478, true, (109499/1000000)⟩, ⟨567, true, (119669/1000000)⟩, ⟨467, true, (60601/500000)⟩, ⟨145, false, (514903/1000000)⟩, ⟨134, false, (357341/500000)⟩, ⟨345, false, (128761/250000)⟩, ⟨179, true, (262267/1000000)⟩, ⟨468, false, (252841/1000000)⟩, ⟨378, true, (245817/1000000)⟩, ⟨189, true, (289623/1000000)⟩, ⟨168, true, (423989/1000000)⟩, ⟨568, true, (486643/1000000)⟩, ⟨469, true, (247317/500000)⟩, ⟨289, true, (666897/1000000)⟩, ⟨278, false, (36007/100000)⟩, ⟨129, true, (228239/500000)⟩, ⟨168, false, (24721/50000)⟩, ⟨127, true, (9009/25000)⟩, ⟨249, true, (39839/62500)⟩, ⟨124, true, (189533/250000)⟩, ⟨234, false, (125293/250000)⟩, ⟨79, false, (381081/1000000)⟩, ⟨38, true, (87601/200000)⟩, ⟨37, true, (4403/12500)⟩, ⟨247, true, (124803/500000)⟩, ⟨278, true, (285191/1000000)⟩, ⟨57, true, (239153/1000000)⟩, ⟨167, true, (4359/25000)⟩, ⟨145, true, (142659/500000)⟩, ⟨46, true, (30297/250000)⟩, ⟨78, true, (42831/250000)⟩, ⟨367, true, (1039/6250)⟩, ⟨279, true, (169727/1000000)⟩, ⟨256, true, (29487/250000)⟩, ⟨358, true, (121827/500000)⟩, ⟨248, true, (124223/1000000)⟩, ⟨789, true, (211979/1000000)⟩, ⟨147, true, (40037/250000)⟩, ⟨357, true, (148691/1000000)⟩, ⟨149, true, (237231/1000000)⟩, ⟨589, true, (104027/1000000)⟩, ⟨489, true, (50897/500000)⟩, ⟨268, true, (22601/100000)⟩, ⟨456, true, (222113/500000)⟩, ⟨128, true, (756479/1000000)⟩, ⟨39, true, (757371/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨129, false, (629178210873/1100000000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 35, 36, 38, 39, 40, 42, 43, 44, 49, 50, 51, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 78, 79, 80, 81, 83, 84, 85, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 1,9, true⟩, [67, 25, 57, 83, 30, 24], ⟨169, true, (54209/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 7, 3,4, true⟩, [68, 76, 41, 33, 36, 20, 81], ⟨347, false, (166229/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [68, 1, 83, 85, 36, 35], ⟨246, true, (226907/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,8, false⟩, [69, 2, 84, 86, 62, 31], ⟨268, true, (231431/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [70, 3, 85, 87, 72, 58], ⟨146, false, (549137/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,3, true⟩, [13, 8, 84, 51, 16, 77], ⟨37, false, (216761/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 0,9, true⟩, [14, 9, 85, 52, 66, 19], ⟨79, true, (36599/125000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 5,8, true⟩, [15, 10, 86, 53, 56, 33, 62], ⟨578, true, (221019/1000000)⟩⟩]
def state92 : List Endpoint := [⟨578, true, (221019/1000000)⟩, ⟨79, true, (36599/125000)⟩, ⟨37, false, (216761/500000)⟩, ⟨146, false, (549137/1000000)⟩, ⟨268, true, (231431/1000000)⟩, ⟨246, true, (226907/1000000)⟩, ⟨347, false, (166229/500000)⟩, ⟨169, true, (54209/200000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,8, false⟩, [3, 50, 25, 60, 58, 67, 4], ⟨278, true, (73759/250000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 2,9, false⟩, [40, 14, 84, 51, 39, 90, 74], ⟨279, false, (2343/10000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,5, false⟩, [41, 15, 85, 52, 53, 68, 88], ⟨457, true, (4451/20000)⟩⟩, ⟨.barycentric ⟨(1,6,8), 7, 4,9, false⟩, [42, 16, 86, 53, 65, 38, 67], ⟨479, true, (44079/200000)⟩⟩, ⟨.polynomial 0, [98, 15], ⟨39, true, (382669/500000)⟩⟩, ⟨.polynomial 1, [95, 18], ⟨128, true, (763061/1000000)⟩⟩, ⟨.polynomial 77, [104, 58, 11], ⟨24, true, (88219/200000)⟩⟩, ⟨.polynomial 78, [105, 29, 63], ⟨25, true, (107679/250000)⟩⟩]
def state93 : List Endpoint := [⟨25, true, (107679/250000)⟩, ⟨24, true, (88219/200000)⟩, ⟨128, true, (763061/1000000)⟩, ⟨39, true, (382669/500000)⟩, ⟨479, true, (44079/200000)⟩, ⟨457, true, (4451/20000)⟩, ⟨279, false, (2343/10000)⟩, ⟨278, true, (73759/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 79, [104, 60, 25], ⟨34, true, (497363/1000000)⟩⟩, ⟨.polynomial 81, [104, 58, 6], ⟨45, true, (554703/1000000)⟩⟩, ⟨.polynomial 144, [105, 11, 6], ⟨49, true, (606187/1000000)⟩⟩, ⟨.polynomial 83, [60, 64, 11], ⟨58, true, (78937/125000)⟩⟩, ⟨.polynomial 3, [59, 104, 9], ⟨245, true, (141289/250000)⟩⟩, ⟨.polynomial 89, [60, 68, 9], ⟨249, true, (39983/62500)⟩⟩, ⟨.polynomial 90, [70, 105, 22], ⟨125, true, (102247/200000)⟩⟩, ⟨.polynomial 91, [107, 14, 15], ⟨258, true, (121811/200000)⟩⟩]
def state94 : List Endpoint := [⟨258, true, (121811/200000)⟩, ⟨125, true, (102247/200000)⟩, ⟨249, true, (39983/62500)⟩, ⟨245, true, (141289/250000)⟩, ⟨58, true, (78937/125000)⟩, ⟨49, true, (606187/1000000)⟩, ⟨45, true, (554703/1000000)⟩, ⟨34, true, (497363/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨258, true, (121811/200000)⟩, ⟨125, true, (102247/200000)⟩, ⟨249, true, (39983/62500)⟩, ⟨245, true, (141289/250000)⟩, ⟨58, true, (78937/125000)⟩, ⟨49, true, (606187/1000000)⟩, ⟨45, true, (554703/1000000)⟩, ⟨34, true, (497363/1000000)⟩, ⟨25, true, (107679/250000)⟩, ⟨24, true, (88219/200000)⟩, ⟨128, true, (763061/1000000)⟩, ⟨39, true, (382669/500000)⟩, ⟨479, true, (44079/200000)⟩, ⟨457, true, (4451/20000)⟩, ⟨279, false, (2343/10000)⟩, ⟨578, true, (221019/1000000)⟩, ⟨79, true, (36599/125000)⟩, ⟨37, false, (216761/500000)⟩, ⟨146, false, (549137/1000000)⟩, ⟨268, true, (231431/1000000)⟩, ⟨347, false, (166229/500000)⟩, ⟨169, true, (54209/200000)⟩, ⟨268, false, (296441/1000000)⟩, ⟨678, false, (93161/500000)⟩, ⟨679, true, (10343/62500)⟩, ⟨579, true, (22223/200000)⟩, ⟨678, true, (163211/1000000)⟩, ⟨157, false, (178137/500000)⟩, ⟨468, true, (142497/1000000)⟩, ⟨69, false, (3957/12500)⟩, ⟨356, false, (13633/25000)⟩, ⟨478, true, (109499/1000000)⟩, ⟨567, true, (119669/1000000)⟩, ⟨467, true, (60601/500000)⟩, ⟨145, false, (514903/1000000)⟩, ⟨345, false, (128761/250000)⟩, ⟨179, true, (262267/1000000)⟩, ⟨468, false, (252841/1000000)⟩, ⟨378, true, (245817/1000000)⟩, ⟨278, false, (36007/100000)⟩, ⟨127, true, (9009/25000)⟩, ⟨79, false, (381081/1000000)⟩, ⟨38, true, (87601/200000)⟩, ⟨37, true, (4403/12500)⟩, ⟨167, true, (4359/25000)⟩, ⟨367, true, (1039/6250)⟩, ⟨789, true, (211979/1000000)⟩, ⟨147, true, (40037/250000)⟩, ⟨357, true, (148691/1000000)⟩, ⟨169, false, (385981/1000000)⟩, ⟨368, false, (386101/1000000)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨358, false, (1724531037/3437500000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨245, false, (67949375909/100000000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 34, 36, 39, 40, 41, 42, 44, 45, 46, 47, 53, 56, 60, 61, 62, 66, 70, 75, 76, 77, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 133, [54, 70, 19], ⟨168, false, (488999/1000000)⟩⟩, ⟨.polynomial 4, [71, 69, 22], ⟨129, true, (91409/200000)⟩⟩, ⟨.polynomial 155, [50, 47, 34], ⟨356, true, (2173/5000)⟩⟩, ⟨.polynomial 94, [48, 69, 27], ⟨369, true, (53091/125000)⟩⟩, ⟨.polynomial 95, [17, 37, 36], ⟨456, true, (463421/1000000)⟩⟩, ⟨.polynomial 156, [52, 38, 49], ⟨146, true, (45571/100000)⟩⟩, ⟨.polynomial 157, [39, 18, 30], ⟨469, true, (101417/200000)⟩⟩, ⟨.polynomial 96, [39, 22, 33], ⟨568, true, (503899/1000000)⟩⟩]
def state95 : List Endpoint := [⟨568, true, (503899/1000000)⟩, ⟨469, true, (101417/200000)⟩, ⟨146, true, (45571/100000)⟩, ⟨456, true, (463421/1000000)⟩, ⟨369, true, (53091/125000)⟩, ⟨356, true, (2173/5000)⟩, ⟨129, true, (91409/200000)⟩, ⟨168, false, (488999/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 134, [52, 70, 34], ⟨168, true, (430571/1000000)⟩⟩, ⟨.polynomial 134, [8, 71, 35], ⟨167, false, (58197/250000)⟩⟩, ⟨.polynomial 97, [36, 34, 56], ⟨689, true, (270339/500000)⟩⟩, ⟨.polynomial 13, [18, 76, 17, 78, 46], ⟨48, true, (11873/62500)⟩⟩, ⟨.polynomial 145, [0, 76, 17, 77, 70], ⟨489, true, (107307/1000000)⟩⟩, ⟨.polynomial 16, [16, 76, 14, 77, 47], ⟨259, true, (97207/500000)⟩⟩, ⟨.polynomial 135, [14, 78, 0, 79, 70], ⟨589, true, (6873/62500)⟩⟩, ⟨.polynomial 161, [90, 7, 87, 12, 65], ⟨56, true, (45211/200000)⟩⟩]
def state96 : List Endpoint := [⟨56, true, (45211/200000)⟩, ⟨589, true, (6873/62500)⟩, ⟨259, true, (97207/500000)⟩, ⟨489, true, (107307/1000000)⟩, ⟨48, true, (11873/62500)⟩, ⟨689, true, (270339/500000)⟩, ⟨167, false, (58197/250000)⟩, ⟨168, true, (430571/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 102, [91, 5, 88, 12, 45], ⟨368, true, (14181/50000)⟩⟩, ⟨.polynomial 180, [90, 45, 89, 50, 40], ⟨46, true, (131621/1000000)⟩⟩, ⟨.polynomial 163, [88, 11, 86, 12, 67], ⟨246, true, (11599/50000)⟩⟩, ⟨.polynomial 146, [89, 8, 87, 10, 41], ⟨169, true, (304701/1000000)⟩⟩, ⟨.polynomial 181, [96, 45, 36, 91, 34], ⟨57, true, (24853/100000)⟩⟩, ⟨.polynomial 182, [64, 52, 95, 59, 41], ⟨78, true, (184777/1000000)⟩⟩, ⟨.polynomial 137, [65, 47, 1, 88, 63], ⟨357, true, (163357/1000000)⟩⟩, ⟨.polynomial 183, [63, 56, 92, 70, 13], ⟨247, true, (125801/500000)⟩⟩]
def state97 : List Endpoint := [⟨247, true, (125801/500000)⟩, ⟨357, true, (163357/1000000)⟩, ⟨78, true, (184777/1000000)⟩, ⟨57, true, (24853/100000)⟩, ⟨169, true, (304701/1000000)⟩, ⟨246, true, (11599/50000)⟩, ⟨46, true, (131621/1000000)⟩, ⟨368, true, (14181/50000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 138, [0, 86, 64, 55, 63], ⟨147, true, (174571/1000000)⟩⟩, ⟨.polynomial 184, [96, 61, 65, 50, 52], ⟨279, true, (3617/20000)⟩⟩, ⟨.polynomial 184, [40, 53, 97, 62, 66], ⟨579, false, (163959/1000000)⟩⟩, ⟨.polynomial 147, [2, 51, 60, 63, 17], ⟨479, true, (65163/250000)⟩⟩, ⟨.polynomial 148, [90, 52, 64, 54, 18], ⟨789, true, (31249/125000)⟩⟩, ⟨.polynomial 104, [71, 94, 33, 96, 81], ⟨48, true, (9913/50000)⟩⟩, ⟨.polynomial 105, [97, 22, 13, 95, 67], ⟨358, true, (57933/200000)⟩⟩, ⟨.polynomial 105, [98, 23, 14, 96, 83], ⟨468, true, (145987/1000000)⟩⟩]
def state98 : List Endpoint := [⟨468, true, (145987/1000000)⟩, ⟨358, true, (57933/200000)⟩, ⟨48, true, (9913/50000)⟩, ⟨789, true, (31249/125000)⟩, ⟨479, true, (65163/250000)⟩, ⟨579, false, (163959/1000000)⟩, ⟨279, true, (3617/20000)⟩, ⟨147, true, (174571/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨468, true, (145987/1000000)⟩, ⟨358, true, (57933/200000)⟩, ⟨48, true, (9913/50000)⟩, ⟨789, true, (31249/125000)⟩, ⟨479, true, (65163/250000)⟩, ⟨579, false, (163959/1000000)⟩, ⟨279, true, (3617/20000)⟩, ⟨147, true, (174571/1000000)⟩, ⟨247, true, (125801/500000)⟩, ⟨357, true, (163357/1000000)⟩, ⟨78, true, (184777/1000000)⟩, ⟨169, true, (304701/1000000)⟩, ⟨246, true, (11599/50000)⟩, ⟨46, true, (131621/1000000)⟩, ⟨368, true, (14181/50000)⟩, ⟨56, true, (45211/200000)⟩, ⟨589, true, (6873/62500)⟩, ⟨489, true, (107307/1000000)⟩, ⟨689, true, (270339/500000)⟩, ⟨168, true, (430571/1000000)⟩, ⟨469, true, (101417/200000)⟩, ⟨456, true, (463421/1000000)⟩, ⟨369, true, (53091/125000)⟩, ⟨129, true, (91409/200000)⟩, ⟨168, false, (488999/1000000)⟩, ⟨258, true, (121811/200000)⟩, ⟨249, true, (39983/62500)⟩, ⟨25, true, (107679/250000)⟩, ⟨24, true, (88219/200000)⟩, ⟨128, true, (763061/1000000)⟩, ⟨39, true, (382669/500000)⟩, ⟨279, false, (2343/10000)⟩, ⟨37, false, (216761/500000)⟩, ⟨146, false, (549137/1000000)⟩, ⟨347, false, (166229/500000)⟩, ⟨678, false, (93161/500000)⟩, ⟨679, true, (10343/62500)⟩, ⟨678, true, (163211/1000000)⟩, ⟨356, false, (13633/25000)⟩, ⟨478, true, (109499/1000000)⟩, ⟨567, true, (119669/1000000)⟩, ⟨467, true, (60601/500000)⟩, ⟨179, true, (262267/1000000)⟩, ⟨468, false, (252841/1000000)⟩, ⟨278, false, (36007/100000)⟩, ⟨127, true, (9009/25000)⟩, ⟨79, false, (381081/1000000)⟩, ⟨38, true, (87601/200000)⟩, ⟨37, true, (4403/12500)⟩, ⟨149, false, (219961273/440000000)⟩, ⟨289, false, (5743189381/6875000000)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨124, false, (5443245371/6250000000)⟩, ⟨89, false, (3347419181/3906250000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 23, 25, 27, 28, 30, 31, 32, 34, 40, 41, 42, 43, 46, 49, 50, 52, 55, 56, 58, 62, 63, 64, 65, 68, 69, 71, 72, 73, 74, 75, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 185, [63, 18, 14, 17, 43], ⟨389, true, (319241/1000000)⟩⟩, ⟨.polynomial 106, [27, 60, 24, 61, 50], ⟨259, true, (40807/200000)⟩⟩, ⟨.polynomial 165, [62, 13, 22, 61, 51], ⟨569, true, (75509/500000)⟩⟩, ⟨.polynomial 186, [63, 45, 7, 62, 8], ⟨149, true, (296607/1000000)⟩⟩, ⟨.polynomial 25, [49, 6, 62, 32, 33, 74, 48], ⟨14, true, (63679/125000)⟩⟩, ⟨.polynomial 167, [41, 52, 67, 73, 27, 15, 58], ⟨367, true, (9313/50000)⟩⟩, ⟨.polynomial 110, [65, 14, 2, 73, 66, 51, 37], ⟨145, true, (72127/200000)⟩⟩, ⟨.polynomial 141, [44, 30, 65, 71, 26, 13, 57], ⟨167, true, (96431/500000)⟩⟩]
def state99 : List Endpoint := [⟨167, true, (96431/500000)⟩, ⟨145, true, (72127/200000)⟩, ⟨367, true, (9313/50000)⟩, ⟨14, true, (63679/125000)⟩, ⟨149, true, (296607/1000000)⟩, ⟨569, true, (75509/500000)⟩, ⟨259, true, (40807/200000)⟩, ⟨389, true, (319241/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 187, [0, 69, 45, 1, 66, 29, 32], ⟨457, true, (122591/500000)⟩⟩, ⟨.polynomial 188, [36, 16, 76, 4, 81, 2, 61], ⟨57, true, (256263/1000000)⟩⟩, ⟨.polynomial 168, [55, 10, 68, 22, 39, 51, 43], ⟨278, true, (151753/500000)⟩⟩, ⟨.polynomial 169, [58, 15, 10, 81, 41, 50, 64], ⟨347, true, (132833/500000)⟩⟩, ⟨.polynomial 170, [60, 9, 74, 27, 42, 52, 50], ⟨79, true, (6081/20000)⟩⟩, ⟨.polynomial 171, [38, 24, 29, 79, 11, 32, 63], ⟨156, true, (169779/500000)⟩⟩, ⟨.polynomial 189, [2, 82, 84, 28, 62, 14, 49], ⟨34, true, (110031/200000)⟩⟩, ⟨.polynomial 173, [8, 52, 1, 54, 36, 73, 48], ⟨578, true, (253377/1000000)⟩⟩]
def state100 : List Endpoint := [⟨578, true, (253377/1000000)⟩, ⟨34, true, (110031/200000)⟩, ⟨156, true, (169779/500000)⟩, ⟨79, true, (6081/20000)⟩, ⟨347, true, (132833/500000)⟩, ⟨278, true, (151753/500000)⟩, ⟨57, true, (256263/1000000)⟩, ⟨457, true, (122591/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨578, true, (253377/1000000)⟩, ⟨34, true, (110031/200000)⟩, ⟨79, true, (6081/20000)⟩, ⟨278, true, (151753/500000)⟩, ⟨57, true, (256263/1000000)⟩, ⟨457, true, (122591/500000)⟩, ⟨167, true, (96431/500000)⟩, ⟨367, true, (9313/50000)⟩, ⟨358, true, (57933/200000)⟩, ⟨48, true, (9913/50000)⟩, ⟨789, true, (31249/125000)⟩, ⟨479, true, (65163/250000)⟩, ⟨357, true, (163357/1000000)⟩, ⟨78, true, (184777/1000000)⟩, ⟨46, true, (131621/1000000)⟩, ⟨368, true, (14181/50000)⟩, ⟨489, true, (107307/1000000)⟩, ⟨37, false, (216761/500000)⟩, ⟨347, false, (166229/500000)⟩, ⟨679, true, (10343/62500)⟩, ⟨678, true, (163211/1000000)⟩, ⟨567, true, (119669/1000000)⟩, ⟨79, false, (381081/1000000)⟩, ⟨37, true, (4403/12500)⟩, ⟨128, false, (5083934969/6250000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨35, false, (86671/100000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 3, 5, 6, 7, 8, 10, 17, 18, 19, 20, 25, 26, 29, 30, 33, 48, 50, 52, 53, 56, 62, 64, 67, 70, 71, 72, 73, 74, 78, 79, 81, 82, 84, 85, 86, 87] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 190, [1, 19, 14, 30, 37, 11, 22], ⟨346, true, (334641/1000000)⟩⟩, ⟨.polynomial 151, [18, 37, 19], ⟨34, false, (33649/50000)⟩⟩, ⟨.polynomial 174, [25, 6, 14], ⟨35, true, (38593/50000)⟩⟩, ⟨.polynomial 50, [40, 38, 10], ⟨37, true, (18613/50000)⟩⟩, ⟨.polynomial 51, [41, 38, 19], ⟨38, true, (23481/50000)⟩⟩, ⟨.polynomial 128, [1, 7, 35], ⟨39, true, (76931/100000)⟩⟩, ⟨.polynomial 113, [42, 10, 11], ⟨45, true, (118889/200000)⟩⟩, ⟨.polynomial 55, [20, 9, 17], ⟨89, true, (738819/1000000)⟩⟩]
def state101 : List Endpoint := [⟨89, true, (738819/1000000)⟩, ⟨45, true, (118889/200000)⟩, ⟨39, true, (76931/100000)⟩, ⟨38, true, (23481/50000)⟩, ⟨37, true, (18613/50000)⟩, ⟨35, true, (38593/50000)⟩, ⟨34, false, (33649/50000)⟩, ⟨346, true, (334641/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 61, [41, 40, 14], ⟨127, true, (189431/500000)⟩⟩, ⟨.polynomial 63, [33, 12, 38], ⟨127, false, (104231/250000)⟩⟩, ⟨.polynomial 63, [1, 34, 39], ⟨278, false, (5337/15625)⟩⟩, ⟨.polynomial 191, [23, 18, 32], ⟨356, true, (234643/500000)⟩⟩, ⟨.polynomial 65, [19, 42, 31], ⟨369, true, (111187/250000)⟩⟩, ⟨.polynomial 131, [34, 13, 33], ⟨568, true, (536257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [12, 13, 28, 51, 11, 7], ⟨56, true, (233107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [43, 3, 0, 52, 10, 23], ⟨368, true, (3567/12500)⟩⟩]
def state102 : List Endpoint := [⟨368, true, (3567/12500)⟩, ⟨56, true, (233107/1000000)⟩, ⟨568, true, (536257/1000000)⟩, ⟨369, true, (111187/250000)⟩, ⟨356, true, (234643/500000)⟩, ⟨278, false, (5337/15625)⟩, ⟨127, false, (104231/250000)⟩, ⟨127, true, (189431/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨368, true, (3567/12500)⟩, ⟨568, true, (536257/1000000)⟩, ⟨369, true, (111187/250000)⟩, ⟨278, false, (5337/15625)⟩, ⟨127, false, (104231/250000)⟩, ⟨89, true, (738819/1000000)⟩, ⟨39, true, (76931/100000)⟩, ⟨57, true, (256263/1000000)⟩, ⟨457, true, (122591/500000)⟩, ⟨167, true, (96431/500000)⟩, ⟨48, true, (9913/50000)⟩, ⟨489, true, (107307/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (181790472973/220000000000)⟩, ⟨38, false, (629311071473/1100000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 2, 3, 5, 6, 8, 10, 20, 21, 22, 25, 32, 41, 42, 43, 45, 47, 48, 49, 50, 52, 53] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,9, true⟩, [14, 0, 19, 21, 6, 5], ⟨69, true, (245159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [14, 3, 0, 22, 11, 17, 12], ⟨468, true, (151263/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [14, 10, 9, 22, 21, 0, 3], ⟨678, true, (174381/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,8, false⟩, [7, 12, 20, 21, 6, 18], ⟨678, false, (84221/500000)⟩⟩]
def state103 : List Endpoint := [⟨678, false, (84221/500000)⟩, ⟨678, true, (174381/1000000)⟩, ⟨468, true, (151263/1000000)⟩, ⟨69, true, (245159/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRpppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 1) (u := 0) (low := (174381/1000000)) (high := (84221/500000))
    hstate103 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds true (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRpppmm.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rpppmmpmp
