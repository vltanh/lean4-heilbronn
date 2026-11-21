module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmppp

/-! The scalar contradiction of the CR/SH route BoundsRppmmmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpppm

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((12418754147/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-42417493597/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((2432130713/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((2893508659/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-654798727/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((25461721521/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-20432050499/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((21238731897/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-21310509/976562500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb19 := (Bracket.fact (3,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((325438323597/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (134572277549/200000000000)⟩, ⟨158, false, (158804242887/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨389, false, (33834639541/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨135, false, (869749/1000000)⟩, ⟨134, false, (871926333339/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨245, false, (325438323597/500000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨14, false, (720653/1000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨39, false, (82094584783/100000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨34, false, (415502399021/500000000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (64040176669/500000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (130251/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (74630313567/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (107371570057/200000000000)⟩, ⟨34, true, (360007658613/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (134572277549/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((134572277549/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (158804242887/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((158804242887/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (230969/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((230969/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (714758216563/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((714758216563/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (33834639541/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((33834639541/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (13721217581/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((13721217581/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (463138660519/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((463138660519/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (869749/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((869749/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (871926333339/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((871926333339/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (231297668887/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((231297668887/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (70200098023/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((70200098023/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (870951/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((870951/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (873841598749/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((873841598749/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (325438323597/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((325438323597/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (105610708997/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((105610708997/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (796615727917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((796615727917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (720653/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((720653/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (319722764723/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((319722764723/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (82094584783/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((82094584783/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (546053109373/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((546053109373/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (869749/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((869749/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (415502399021/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((415502399021/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (28461770047/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((28461770047/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (565981407243/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((565981407243/1000000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (64040176669/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-64040176669/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (130251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-130251/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (174561676403/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-174561676403/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (74630313567/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-74630313567/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107371570057/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107371570057/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (360007658613/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-360007658613/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportPent (3,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (6,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (-1,[367, 28]), (1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [[(-1,[236, 89]), (-1,[369, 28]), (1,[269, 38]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 53, 40], ⟨347, false, (685927/1000000)⟩⟩, ⟨.polynomial 1, [97, 86, 95, 88, 27], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [95, 85, 94, 88, 20], ⟨37, true, (65219/500000)⟩⟩, ⟨.polynomial 3, [101, 71, 99, 76, 29], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [100, 70, 98, 72, 30], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 5, [97, 60, 95, 63, 27], ⟨358, true, (103811/1000000)⟩⟩, ⟨.polynomial 6, [2, 61, 76, 63, 12], ⟨234, true, (21691/200000)⟩⟩, ⟨.polynomial 7, [100, 46, 94, 62, 16], ⟨48, true, (144953/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (144953/1000000)⟩, ⟨234, true, (21691/200000)⟩, ⟨358, true, (103811/1000000)⟩, ⟨128, true, (9161/31250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (65219/500000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨347, false, (685927/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 49, 75, 65, 21], ⟨346, true, (108487/1000000)⟩⟩, ⟨.polynomial 9, [2, 48, 77, 64, 18], ⟨248, true, (4349/40000)⟩⟩, ⟨.polynomial 10, [106, 67, 97, 6, 23], ⟨13, true, (107727/1000000)⟩⟩, ⟨.polynomial 11, [79, 41, 6, 51, 14], ⟨127, true, (64221/500000)⟩⟩, ⟨.polynomial 12, [69, 48, 63, 56, 20], ⟨149, true, (115293/1000000)⟩⟩, ⟨.polynomial 13, [70, 43, 65, 53, 16], ⟨137, true, (633/5000)⟩⟩, ⟨.polynomial 14, [71, 91, 53, 105, 69, 95, 20], ⟨46, true, (144503/1000000)⟩⟩, ⟨.polynomial 15, [84, 92, 78, 7, 82, 97, 39], ⟨456, true, (59357/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (59357/500000)⟩, ⟨46, true, (144503/1000000)⟩, ⟨137, true, (633/5000)⟩, ⟨149, true, (115293/1000000)⟩, ⟨127, true, (64221/500000)⟩, ⟨13, true, (107727/1000000)⟩, ⟨248, true, (4349/40000)⟩, ⟨346, true, (108487/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 113, 92, 9, 105, 83, 28], ⟨36, true, (3773/40000)⟩⟩, ⟨.polynomial 17, [101, 7, 94, 86, 99, 84, 43], ⟨568, true, (60901/500000)⟩⟩, ⟨.polynomial 18, [99, 8, 95, 86, 16, 85, 44], ⟨168, true, (125087/1000000)⟩⟩, ⟨.polynomial 19, [96, 84, 93, 86, 95, 9, 45], ⟨689, true, (119171/1000000)⟩⟩, ⟨.polynomial 20, [51, 13, 68, 88, 71, 87, 32], ⟨136, true, (138639/1000000)⟩⟩, ⟨.polynomial 21, [89, 71, 62, 92, 88, 7, 20], ⟨126, true, (149087/1000000)⟩⟩, ⟨.polynomial 22, [62, 67, 52, 76, 61, 68, 27], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 23, [85, 62, 82, 67, 84, 63, 36], ⟨578, true, (100279/1000000)⟩⟩]
def state2 : List Endpoint := [⟨578, true, (100279/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (149087/1000000)⟩, ⟨136, true, (138639/1000000)⟩, ⟨689, true, (119171/1000000)⟩, ⟨168, true, (125087/1000000)⟩, ⟨568, true, (60901/500000)⟩, ⟨36, true, (3773/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [71, 11, 69, 64, 70, 63, 33], ⟨789, true, (12051/125000)⟩⟩, ⟨.polynomial 25, [16, 55, 75, 64, 81, 6, 31], ⟨467, true, (20679/200000)⟩⟩, ⟨.polynomial 26, [17, 54, 74, 65, 80, 7, 32], ⟨469, true, (132807/1000000)⟩⟩, ⟨.polynomial 27, [20, 59, 95, 77, 23, 1, 36], ⟨267, true, (12271/125000)⟩⟩, ⟨.polynomial 28, [96, 105, 115, 88, 124, 66, 54], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 29, [122, 59, 116, 76, 18, 6, 38], ⟨78, true, (141611/1000000)⟩⟩, ⟨.polynomial 30, [88, 59, 74, 76, 87, 64, 38], ⟨479, true, (10183/100000)⟩⟩, ⟨.polynomial 31, [126, 16, 98], ⟨24, true, (330503/1000000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (330503/1000000)⟩, ⟨479, true, (10183/100000)⟩, ⟨78, true, (141611/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (12271/125000)⟩, ⟨469, true, (132807/1000000)⟩, ⟨467, true, (20679/200000)⟩, ⟨789, true, (12051/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨24, true, (330503/1000000)⟩, ⟨479, true, (10183/100000)⟩, ⟨78, true, (141611/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (12271/125000)⟩, ⟨469, true, (132807/1000000)⟩, ⟨467, true, (20679/200000)⟩, ⟨789, true, (12051/125000)⟩, ⟨578, true, (100279/1000000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨126, true, (149087/1000000)⟩, ⟨136, true, (138639/1000000)⟩, ⟨689, true, (119171/1000000)⟩, ⟨568, true, (60901/500000)⟩, ⟨36, true, (3773/40000)⟩, ⟨456, true, (59357/500000)⟩, ⟨46, true, (144503/1000000)⟩, ⟨137, true, (633/5000)⟩, ⟨149, true, (115293/1000000)⟩, ⟨127, true, (64221/500000)⟩, ⟨13, true, (107727/1000000)⟩, ⟨346, true, (108487/1000000)⟩, ⟨234, true, (21691/200000)⟩, ⟨358, true, (103811/1000000)⟩, ⟨37, true, (65219/500000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨158, false, (158804242887/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨389, false, (33834639541/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨135, false, (869749/1000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨245, false, (325438323597/500000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨14, false, (720653/1000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨39, false, (82094584783/100000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (64040176669/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (130251/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (107371570057/200000000000)⟩, ⟨34, true, (360007658613/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 62, 63, 65, 67, 68, 69, 70, 72, 74, 75, 76, 78, 80, 81, 82, 87, 89, 90, 92, 95, 96, 99, 100, 102, 104, 107, 108, 109, 110, 111, 112, 115, 118, 119, 120, 124, 125, 126, 127, 128, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [14, 78, 64], ⟨38, true, (11213/40000)⟩⟩, ⟨.polynomial 33, [25, 77, 63], ⟨39, true, (158219/500000)⟩⟩, ⟨.polynomial 34, [85, 78, 3], ⟨49, true, (28783/100000)⟩⟩, ⟨.polynomial 35, [85, 5, 11], ⟨58, true, (33489/100000)⟩⟩, ⟨.polynomial 36, [6, 80, 11], ⟨89, true, (331019/1000000)⟩⟩, ⟨.polynomial 37, [77, 75, 20], ⟨245, true, (152357/500000)⟩⟩, ⟨.polynomial 38, [27, 71, 12], ⟨347, true, (152441/500000)⟩⟩, ⟨.polynomial 39, [28, 70, 12], ⟨349, true, (167147/500000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (167147/500000)⟩, ⟨347, true, (152441/500000)⟩, ⟨245, true, (152357/500000)⟩, ⟨89, true, (331019/1000000)⟩, ⟨58, true, (33489/100000)⟩, ⟨49, true, (28783/100000)⟩, ⟨39, true, (158219/500000)⟩, ⟨38, true, (11213/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [19, 72, 11], ⟨138, true, (375317/1000000)⟩⟩, ⟨.polynomial 41, [73, 72, 21], ⟨389, true, (305171/1000000)⟩⟩, ⟨.polynomial 42, [68, 19, 61], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 43, [67, 19, 62], ⟨158, true, (286279/1000000)⟩⟩, ⟨.polynomial 44, [96, 54], ⟨15, true, (20921/200000)⟩⟩, ⟨.polynomial 45, [65, 48], ⟨269, true, (31459/250000)⟩⟩, ⟨.polynomial 46, [7, 48], ⟨357, true, (33403/200000)⟩⟩, ⟨.polynomial 47, [4, 40], ⟨489, true, (102273/1000000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (102273/1000000)⟩, ⟨357, true, (33403/200000)⟩, ⟨269, true, (31459/250000)⟩, ⟨15, true, (20921/200000)⟩, ⟨158, true, (286279/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨389, true, (305171/1000000)⟩, ⟨138, true, (375317/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [38], ⟨123, true, (21691/200000)⟩⟩, ⟨.polynomial 49, [78], ⟨134, false, (10899/12500)⟩⟩, ⟨.polynomial 49, [85], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [68, 91, 35, 108, 67, 61], ⟨56, false, (590187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [69, 92, 36, 109, 66, 60], ⟨69, false, (641627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 93, 37, 110, 20, 95, 87], ⟨368, true, (14781/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 91, 100, 111, 107, 16, 82], ⟨456, true, (3167/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [70, 92, 101, 112, 104, 42, 74], ⟨167, true, (98823/1000000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (98823/1000000)⟩, ⟨456, true, (3167/20000)⟩, ⟨368, true, (14781/125000)⟩, ⟨69, false, (641627/1000000)⟩, ⟨56, false, (590187/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10899/12500)⟩, ⟨123, true, (21691/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 2, 102, 38, 108, 91, 13], ⟨146, true, (176551/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 3, 103, 39, 108, 18, 34], ⟨467, true, (33127/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 4, 104, 40, 23, 18, 10], ⟨469, true, (181971/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [71, 5, 105, 41, 22, 17], ⟨689, true, (15457/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [71, 90, 104, 52, 113, 96, 87], ⟨457, true, (11829/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 91, 105, 53, 25, 52, 82], ⟨578, true, (60813/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [72, 1, 112, 113, 79, 68], ⟨247, false, (291979/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [72, 89, 112, 114, 109, 88, 34], ⟨678, true, (99539/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (99539/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨578, true, (60813/500000)⟩, ⟨457, true, (11829/100000)⟩, ⟨689, true, (15457/125000)⟩, ⟨469, true, (181971/1000000)⟩, ⟨467, true, (33127/250000)⟩, ⟨146, true, (176551/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [12, 86, 111, 114, 112, 87, 84], ⟨179, true, (122309/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [72, 3, 35, 115, 77, 65], ⟨378, false, (9441/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [13, 84, 110, 113, 119, 11, 93], ⟨457, true, (129431/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [14, 85, 111, 114, 31, 48, 88], ⟨578, true, (26447/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [74, 13, 106, 108, 84, 78], ⟨56, false, (584187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [74, 12, 47, 109, 83, 77, 117], ⟨69, false, (305029/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [75, 13, 48, 110, 60, 105], ⟨346, true, (29421/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [76, 14, 49, 111, 22, 21], ⟨136, false, (15319/40000)⟩⟩]
def state8 : List Endpoint := [⟨136, false, (15319/40000)⟩, ⟨346, true, (29421/250000)⟩, ⟨69, false, (305029/500000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨578, true, (26447/200000)⟩, ⟨457, true, (129431/1000000)⟩, ⟨378, false, (9441/20000)⟩, ⟨179, true, (122309/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨136, false, (15319/40000)⟩, ⟨346, true, (29421/250000)⟩, ⟨69, false, (305029/500000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨578, true, (26447/200000)⟩, ⟨457, true, (129431/1000000)⟩, ⟨378, false, (9441/20000)⟩, ⟨179, true, (122309/1000000)⟩, ⟨678, true, (99539/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨689, true, (15457/125000)⟩, ⟨469, true, (181971/1000000)⟩, ⟨467, true, (33127/250000)⟩, ⟨146, true, (176551/500000)⟩, ⟨167, true, (98823/1000000)⟩, ⟨456, true, (3167/20000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10899/12500)⟩, ⟨123, true, (21691/200000)⟩, ⟨489, true, (102273/1000000)⟩, ⟨357, true, (33403/200000)⟩, ⟨269, true, (31459/250000)⟩, ⟨15, true, (20921/200000)⟩, ⟨158, true, (286279/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (375317/1000000)⟩, ⟨347, true, (152441/500000)⟩, ⟨89, true, (331019/1000000)⟩, ⟨39, true, (158219/500000)⟩, ⟨38, true, (11213/40000)⟩, ⟨24, true, (330503/1000000)⟩, ⟨78, true, (141611/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (12271/125000)⟩, ⟨789, true, (12051/125000)⟩, ⟨126, true, (149087/1000000)⟩, ⟨136, true, (138639/1000000)⟩, ⟨568, true, (60901/500000)⟩, ⟨46, true, (144503/1000000)⟩, ⟨137, true, (633/5000)⟩, ⟨149, true, (115293/1000000)⟩, ⟨127, true, (64221/500000)⟩, ⟨13, true, (107727/1000000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨158, false, (158804242887/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨389, false, (33834639541/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨135, false, (869749/1000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (64040176669/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (107371570057/200000000000)⟩, ⟨34, true, (360007658613/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 35, 38, 39, 40, 42, 43, 44, 47, 50, 51, 53, 56, 57, 58, 59, 60, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 126, 127, 128, 130, 131] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [55, 13, 35, 82, 84, 78, 25], ⟨368, true, (61523/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [56, 14, 36, 83, 54, 46], ⟨169, false, (121207/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [11, 14, 35, 84, 99, 95, 92], ⟨16, true, (31067/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [20, 74, 42, 29, 101, 33, 100], ⟨27, true, (31871/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [21, 75, 43, 30, 21], ⟨347, false, (4077/6250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 17, 82, 6, 23, 88, 46], ⟨126, true, (9777/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 75, 45, 26, 84, 79, 30], ⟨478, true, (132521/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 15, 6, 84, 105, 3, 103], ⟨26, true, (138633/1000000)⟩⟩]
def state9 : List Endpoint := [⟨26, true, (138633/1000000)⟩, ⟨478, true, (132521/1000000)⟩, ⟨126, true, (9777/50000)⟩, ⟨347, false, (4077/6250)⟩, ⟨27, true, (31871/250000)⟩, ⟨16, true, (31067/250000)⟩, ⟨169, false, (121207/250000)⟩, ⟨368, true, (61523/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [55, 18, 84, 7, 37, 36], ⟨36, true, (19213/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [55, 74, 2, 80, 39, 106, 105], ⟨27, true, (148103/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [56, 75, 3, 81, 27, 88], ⟨347, false, (316461/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [57, 76, 4, 82, 90, 36], ⟨137, true, (139133/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [56, 77, 16, 81, 106, 54, 41], ⟨37, true, (44551/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [11, 77, 20, 27, 37, 83, 32], ⟨478, true, (134369/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [12, 78, 21, 28, 37, 51, 80], ⟨578, true, (6867/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [58, 49, 22, 80, 12, 103, 102], ⟨67, true, (30797/250000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (30797/250000)⟩, ⟨578, true, (6867/50000)⟩, ⟨478, true, (134369/1000000)⟩, ⟨37, true, (44551/250000)⟩, ⟨137, true, (139133/1000000)⟩, ⟨347, false, (316461/500000)⟩, ⟨27, true, (148103/1000000)⟩, ⟨36, true, (19213/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [8, 54, 98], ⟨24, true, (47017/125000)⟩⟩, ⟨.polynomial 51, [8, 105, 16], ⟨38, true, (312111/1000000)⟩⟩, ⟨.polynomial 52, [5, 104, 93], ⟨39, true, (91051/250000)⟩⟩, ⟨.polynomial 53, [111, 110, 24], ⟨45, true, (315431/1000000)⟩⟩, ⟨.polynomial 54, [111, 4, 87], ⟨56, true, (77297/250000)⟩⟩, ⟨.polynomial 55, [112, 52, 6], ⟨58, true, (371951/1000000)⟩⟩, ⟨.polynomial 56, [6, 108, 86], ⟨69, true, (77297/250000)⟩⟩, ⟨.polynomial 57, [105, 103, 38], ⟨245, true, (6887/20000)⟩⟩]
def state11 : List Endpoint := [⟨245, true, (6887/20000)⟩, ⟨69, true, (77297/250000)⟩, ⟨58, true, (371951/1000000)⟩, ⟨56, true, (77297/250000)⟩, ⟨45, true, (315431/1000000)⟩, ⟨39, true, (91051/250000)⟩, ⟨38, true, (312111/1000000)⟩, ⟨24, true, (47017/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [79, 106, 18], ⟨146, false, (292651/500000)⟩⟩, ⟨.polynomial 59, [107, 46, 36], ⟨249, true, (400807/1000000)⟩⟩, ⟨.polynomial 60, [27, 103, 38], ⟨347, true, (42899/125000)⟩⟩, ⟨.polynomial 61, [28, 103, 38], ⟨349, true, (78531/200000)⟩⟩, ⟨.polynomial 62, [64, 27, 60], ⟨138, true, (405363/1000000)⟩⟩, ⟨.polynomial 63, [17, 104, 36], ⟨139, true, (177221/500000)⟩⟩, ⟨.polynomial 64, [107, 29, 38], ⟨378, true, (63117/200000)⟩⟩, ⟨.polynomial 65, [30, 107, 41], ⟨389, true, (169851/500000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (169851/500000)⟩, ⟨378, true, (63117/200000)⟩, ⟨139, true, (177221/500000)⟩, ⟨138, true, (405363/1000000)⟩, ⟨349, true, (78531/200000)⟩, ⟨347, true, (42899/125000)⟩, ⟨249, true, (400807/1000000)⟩, ⟨146, false, (292651/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨389, true, (169851/500000)⟩, ⟨378, true, (63117/200000)⟩, ⟨139, true, (177221/500000)⟩, ⟨138, true, (405363/1000000)⟩, ⟨349, true, (78531/200000)⟩, ⟨347, true, (42899/125000)⟩, ⟨249, true, (400807/1000000)⟩, ⟨146, false, (292651/500000)⟩, ⟨245, true, (6887/20000)⟩, ⟨69, true, (77297/250000)⟩, ⟨58, true, (371951/1000000)⟩, ⟨56, true, (77297/250000)⟩, ⟨45, true, (315431/1000000)⟩, ⟨39, true, (91051/250000)⟩, ⟨38, true, (312111/1000000)⟩, ⟨24, true, (47017/125000)⟩, ⟨67, true, (30797/250000)⟩, ⟨578, true, (6867/50000)⟩, ⟨478, true, (134369/1000000)⟩, ⟨37, true, (44551/250000)⟩, ⟨347, false, (316461/500000)⟩, ⟨27, true, (148103/1000000)⟩, ⟨26, true, (138633/1000000)⟩, ⟨126, true, (9777/50000)⟩, ⟨16, true, (31067/250000)⟩, ⟨368, true, (61523/500000)⟩, ⟨136, false, (15319/40000)⟩, ⟨69, false, (305029/500000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨457, true, (129431/1000000)⟩, ⟨378, false, (9441/20000)⟩, ⟨179, true, (122309/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨467, true, (33127/250000)⟩, ⟨146, true, (176551/500000)⟩, ⟨167, true, (98823/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10899/12500)⟩, ⟨123, true, (21691/200000)⟩, ⟨15, true, (20921/200000)⟩, ⟨89, true, (331019/1000000)⟩, ⟨149, true, (115293/1000000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨389, false, (33834639541/50000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨135, false, (869749/1000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (64040176669/500000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨34, true, (360007658613/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 29, 31, 32, 34, 35, 37, 38, 39, 41, 44, 45, 46, 48, 49, 50, 54, 59, 72, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 120, 121, 122, 123, 124, 125, 127, 129, 130] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [68, 18, 63], ⟨148, true, (320369/1000000)⟩⟩, ⟨.polynomial 67, [67, 18, 64], ⟨158, true, (16167/50000)⟩⟩, ⟨.polynomial 68, [37, 33, 64], ⟨169, true, (78533/250000)⟩⟩, ⟨.polynomial 69, [17, 76, 16, 28, 48], ⟨36, true, (109119/1000000)⟩⟩, ⟨.polynomial 6, [42, 79, 85, 80, 51], ⟨234, true, (108777/1000000)⟩⟩, ⟨.polynomial 8, [0, 39, 84, 81, 58], ⟨346, true, (58907/500000)⟩⟩, ⟨.polynomial 9, [1, 5, 86, 81, 43], ⟨248, true, (11399/100000)⟩⟩, ⟨.polynomial 70, [77, 48, 76, 6, 43], ⟨489, true, (132407/1000000)⟩⟩]
def state13 : List Endpoint := [⟨489, true, (132407/1000000)⟩, ⟨248, true, (11399/100000)⟩, ⟨346, true, (58907/500000)⟩, ⟨234, true, (108777/1000000)⟩, ⟨36, true, (109119/1000000)⟩, ⟨169, true, (78533/250000)⟩, ⟨158, true, (16167/50000)⟩, ⟨148, true, (320369/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [20, 73, 47, 77, 44], ⟨59, true, (63829/500000)⟩⟩, ⟨.polynomial 72, [79, 74, 78, 7, 45], ⟨589, true, (63267/500000)⟩⟩, ⟨.polynomial 10, [100, 86, 98, 48, 63], ⟨13, true, (108487/1000000)⟩⟩, ⟨.polynomial 73, [91, 46, 34, 79, 18], ⟨127, true, (29649/200000)⟩⟩, ⟨.polynomial 12, [88, 77, 14, 83, 61], ⟨149, true, (126403/1000000)⟩⟩, ⟨.polynomial 13, [89, 76, 16, 81, 57], ⟨137, true, (71521/500000)⟩⟩, ⟨.polynomial 74, [8, 11, 87, 48, 40], ⟨469, true, (182381/1000000)⟩⟩, ⟨.polynomial 75, [20, 6, 87, 27, 19, 101, 73], ⟨479, true, (63043/500000)⟩⟩]
def state14 : List Endpoint := [⟨479, true, (63043/500000)⟩, ⟨469, true, (182381/1000000)⟩, ⟨137, true, (71521/500000)⟩, ⟨149, true, (126403/1000000)⟩, ⟨127, true, (29649/200000)⟩, ⟨13, true, (108487/1000000)⟩, ⟨589, true, (63267/500000)⟩, ⟨59, true, (63829/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [17, 7, 16, 102, 88, 26, 74], ⟨789, true, (24483/200000)⟩⟩, ⟨.polynomial 14, [93, 100, 16, 13, 92, 41, 64], ⟨46, true, (40469/250000)⟩⟩, ⟨.polynomial 77, [83, 105, 5, 104, 87, 103, 54], ⟨79, true, (47473/500000)⟩⟩, ⟨.polynomial 16, [92, 34, 28, 14, 32, 98, 71], ⟨36, true, (117669/1000000)⟩⟩, ⟨.polynomial 17, [31, 13, 103, 28, 30, 99, 81], ⟨568, true, (147623/1000000)⟩⟩, ⟨.polynomial 19, [104, 27, 61, 100, 30, 14, 82], ⟨689, true, (37429/250000)⟩⟩, ⟨.polynomial 78, [57, 17, 96, 102, 8, 101, 54], ⟨136, true, (151713/1000000)⟩⟩, ⟨.polynomial 79, [22, 105, 26, 102, 98, 46, 60], ⟨268, true, (98263/1000000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (98263/1000000)⟩, ⟨136, true, (151713/1000000)⟩, ⟨689, true, (37429/250000)⟩, ⟨568, true, (147623/1000000)⟩, ⟨36, true, (117669/1000000)⟩, ⟨79, true, (47473/500000)⟩, ⟨46, true, (40469/250000)⟩, ⟨789, true, (24483/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [92, 24, 87, 28, 23, 96, 70], ⟨478, true, (141889/1000000)⟩⟩, ⟨.polynomial 27, [20, 60, 105, 99, 63, 58, 62], ⟨267, true, (102833/1000000)⟩⟩, ⟨.polynomial 28, [106, 109, 114, 2, 116, 93, 87], ⟨168, true, (72903/500000)⟩⟩, ⟨.polynomial 29, [116, 90, 115, 28, 16, 2, 64], ⟨78, true, (31407/200000)⟩⟩, ⟨.polynomial 31, [50, 10, 107], ⟨24, true, (393509/1000000)⟩⟩, ⟨.polynomial 80, [51, 112, 5], ⟨28, true, (41237/125000)⟩⟩, ⟨.polynomial 32, [10, 113, 55], ⟨38, true, (66743/200000)⟩⟩, ⟨.polynomial 33, [50, 12, 103], ⟨39, true, (7323/20000)⟩⟩]
def state16 : List Endpoint := [⟨39, true, (7323/20000)⟩, ⟨38, true, (66743/200000)⟩, ⟨28, true, (41237/125000)⟩, ⟨24, true, (393509/1000000)⟩, ⟨78, true, (31407/200000)⟩, ⟨168, true, (72903/500000)⟩, ⟨267, true, (102833/1000000)⟩, ⟨478, true, (141889/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨39, true, (7323/20000)⟩, ⟨38, true, (66743/200000)⟩, ⟨28, true, (41237/125000)⟩, ⟨24, true, (393509/1000000)⟩, ⟨78, true, (31407/200000)⟩, ⟨168, true, (72903/500000)⟩, ⟨267, true, (102833/1000000)⟩, ⟨478, true, (141889/1000000)⟩, ⟨268, true, (98263/1000000)⟩, ⟨136, true, (151713/1000000)⟩, ⟨689, true, (37429/250000)⟩, ⟨568, true, (147623/1000000)⟩, ⟨36, true, (117669/1000000)⟩, ⟨79, true, (47473/500000)⟩, ⟨46, true, (40469/250000)⟩, ⟨789, true, (24483/200000)⟩, ⟨479, true, (63043/500000)⟩, ⟨469, true, (182381/1000000)⟩, ⟨137, true, (71521/500000)⟩, ⟨127, true, (29649/200000)⟩, ⟨13, true, (108487/1000000)⟩, ⟨589, true, (63267/500000)⟩, ⟨489, true, (132407/1000000)⟩, ⟨346, true, (58907/500000)⟩, ⟨234, true, (108777/1000000)⟩, ⟨169, true, (78533/250000)⟩, ⟨158, true, (16167/50000)⟩, ⟨378, true, (63117/200000)⟩, ⟨146, false, (292651/500000)⟩, ⟨245, true, (6887/20000)⟩, ⟨45, true, (315431/1000000)⟩, ⟨67, true, (30797/250000)⟩, ⟨347, false, (316461/500000)⟩, ⟨27, true, (148103/1000000)⟩, ⟨26, true, (138633/1000000)⟩, ⟨126, true, (9777/50000)⟩, ⟨69, false, (305029/500000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨457, true, (129431/1000000)⟩, ⟨378, false, (9441/20000)⟩, ⟨247, false, (291979/500000)⟩, ⟨467, true, (33127/250000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10899/12500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨135, false, (869749/1000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 29, 30, 33, 39, 40, 44, 48, 52, 53, 54, 55, 59, 60, 61, 62, 64, 65, 68, 69, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 34, [88, 13, 16], ⟨49, true, (19627/62500)⟩⟩, ⟨.polynomial 81, [32, 14, 65], ⟨69, true, (155567/500000)⟩⟩, ⟨.polynomial 36, [6, 15, 17], ⟨89, true, (93599/250000)⟩⟩, ⟨.polynomial 38, [26, 78, 44], ⟨347, true, (171661/500000)⟩⟩, ⟨.polynomial 39, [27, 78, 21], ⟨349, true, (78639/200000)⟩⟩, ⟨.polynomial 42, [75, 12, 70], ⟨148, true, (327889/1000000)⟩⟩, ⟨.polynomial 82, [7, 45], ⟨37, true, (89863/500000)⟩⟩, ⟨.polynomial 45, [32, 60], ⟨269, true, (141681/1000000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (141681/1000000)⟩, ⟨37, true, (89863/500000)⟩, ⟨148, true, (327889/1000000)⟩, ⟨349, true, (78639/200000)⟩, ⟨347, true, (171661/500000)⟩, ⟨89, true, (93599/250000)⟩, ⟨69, true, (155567/500000)⟩, ⟨49, true, (19627/62500)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [4, 60], ⟨357, true, (188073/1000000)⟩⟩, ⟨.polynomial 83, [34, 37], ⟨149, true, (134403/1000000)⟩⟩, ⟨.polynomial 48, [34], ⟨123, true, (108777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [74, 91, 25, 45, 12, 93, 87], ⟨368, true, (31361/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 20, 96, 46, 42, 41, 84], ⟨456, true, (86459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 21, 97, 47, 99, 32, 78], ⟨167, true, (102077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [74, 5, 101, 7, 73, 64], ⟨378, false, (117633/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 3, 99, 27, 104, 92, 9], ⟨146, true, (72043/200000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (72043/200000)⟩, ⟨378, false, (117633/250000)⟩, ⟨167, true, (102077/1000000)⟩, ⟨456, true, (86459/500000)⟩, ⟨368, true, (31361/250000)⟩, ⟨123, true, (108777/1000000)⟩, ⟨149, true, (134403/1000000)⟩, ⟨357, true, (188073/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [75, 4, 100, 28, 104, 12, 23], ⟨467, true, (18271/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [76, 5, 101, 29, 16, 12, 39], ⟨469, true, (218547/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [76, 56, 105, 106, 102, 87, 29], ⟨678, true, (6309/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [56, 85, 50, 106, 104, 86, 44], ⟨179, true, (128203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 84, 33, 51, 50, 7, 91], ⟨457, true, (69673/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [76, 5, 56, 101, 82, 78, 106], ⟨69, false, (608207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [77, 6, 57, 102, 46, 99], ⟨346, true, (1187/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [78, 7, 58, 103, 76, 69], ⟨169, false, (47953/100000)⟩⟩]
def state19 : List Endpoint := [⟨169, false, (47953/100000)⟩, ⟨346, true, (1187/10000)⟩, ⟨69, false, (608207/1000000)⟩, ⟨457, true, (69673/500000)⟩, ⟨179, true, (128203/1000000)⟩, ⟨678, true, (6309/62500)⟩, ⟨469, true, (218547/1000000)⟩, ⟨467, true, (18271/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [64, 7, 30, 104, 114, 113, 110], ⟨16, true, (125753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [65, 8, 31, 105, 107, 101, 52], ⟨368, true, (2007/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [69, 10, 35, 3, 78, 68], ⟨456, false, (360787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [59, 10, 102, 4, 16, 108, 46], ⟨126, true, (20217/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [79, 96, 46, 19, 104, 100, 22], ⟨478, true, (143791/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 10, 3, 104, 120, 62, 31], ⟨26, true, (9679/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [58, 16, 13, 100, 107, 39], ⟨137, true, (7257/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [78, 96, 2, 101, 34, 121, 33], ⟨27, true, (162923/1000000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (162923/1000000)⟩, ⟨137, true, (7257/50000)⟩, ⟨26, true, (9679/62500)⟩, ⟨478, true, (143791/1000000)⟩, ⟨126, true, (20217/100000)⟩, ⟨456, false, (360787/1000000)⟩, ⟨368, true, (2007/15625)⟩, ⟨16, true, (125753/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨27, true, (162923/1000000)⟩, ⟨137, true, (7257/50000)⟩, ⟨26, true, (9679/62500)⟩, ⟨126, true, (20217/100000)⟩, ⟨456, false, (360787/1000000)⟩, ⟨368, true, (2007/15625)⟩, ⟨16, true, (125753/1000000)⟩, ⟨169, false, (47953/100000)⟩, ⟨346, true, (1187/10000)⟩, ⟨69, false, (608207/1000000)⟩, ⟨457, true, (69673/500000)⟩, ⟨179, true, (128203/1000000)⟩, ⟨678, true, (6309/62500)⟩, ⟨469, true, (218547/1000000)⟩, ⟨467, true, (18271/125000)⟩, ⟨146, true, (72043/200000)⟩, ⟨378, false, (117633/250000)⟩, ⟨167, true, (102077/1000000)⟩, ⟨456, true, (86459/500000)⟩, ⟨123, true, (108777/1000000)⟩, ⟨149, true, (134403/1000000)⟩, ⟨269, true, (141681/1000000)⟩, ⟨148, true, (327889/1000000)⟩, ⟨89, true, (93599/250000)⟩, ⟨69, true, (155567/500000)⟩, ⟨39, true, (7323/20000)⟩, ⟨38, true, (66743/200000)⟩, ⟨78, true, (31407/200000)⟩, ⟨168, true, (72903/500000)⟩, ⟨136, true, (151713/1000000)⟩, ⟨689, true, (37429/250000)⟩, ⟨568, true, (147623/1000000)⟩, ⟨36, true, (117669/1000000)⟩, ⟨79, true, (47473/500000)⟩, ⟨46, true, (40469/250000)⟩, ⟨789, true, (24483/200000)⟩, ⟨13, true, (108487/1000000)⟩, ⟨589, true, (63267/500000)⟩, ⟨489, true, (132407/1000000)⟩, ⟨158, true, (16167/50000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10899/12500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 29, 30, 32, 33, 36, 37, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 58, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [7, 63, 11, 17, 22, 68, 38], ⟨478, true, (73471/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [8, 64, 12, 18, 40, 32, 38], ⟨578, true, (8517/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [47, 37, 13, 66, 38, 28, 27], ⟨37, true, (187013/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [48, 38, 14, 67, 9, 86, 27], ⟨67, true, (32277/250000)⟩⟩, ⟨.polynomial 50, [6, 38, 83], ⟨24, true, (20487/50000)⟩⟩, ⟨.polynomial 84, [37, 39, 13], ⟨34, true, (79649/200000)⟩⟩, ⟨.polynomial 51, [38, 89, 11], ⟨38, true, (339117/1000000)⟩⟩, ⟨.polynomial 51, [65, 90, 12], ⟨36, false, (162303/500000)⟩⟩]
def state21 : List Endpoint := [⟨36, false, (162303/500000)⟩, ⟨38, true, (339117/1000000)⟩, ⟨34, true, (79649/200000)⟩, ⟨24, true, (20487/50000)⟩, ⟨67, true, (32277/250000)⟩, ⟨37, true, (187013/1000000)⟩, ⟨578, true, (8517/50000)⟩, ⟨478, true, (73471/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [5, 41, 80], ⟨39, true, (374959/1000000)⟩⟩, ⟨.polynomial 53, [96, 95, 19], ⟨45, true, (162673/500000)⟩⟩, ⟨.polynomial 54, [96, 6, 75], ⟨56, true, (78777/250000)⟩⟩, ⟨.polynomial 55, [97, 38, 9], ⟨58, true, (3363/8000)⟩⟩, ⟨.polynomial 56, [8, 45, 75], ⟨69, true, (158527/500000)⟩⟩, ⟨.polynomial 57, [92, 90, 31], ⟨245, true, (179459/500000)⟩⟩, ⟨.polynomial 58, [68, 93, 17], ⟨146, false, (36167/62500)⟩⟩, ⟨.polynomial 59, [94, 36, 28], ⟨249, true, (113307/250000)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (113307/250000)⟩, ⟨146, false, (36167/62500)⟩, ⟨245, true, (179459/500000)⟩, ⟨69, true, (158527/500000)⟩, ⟨58, true, (3363/8000)⟩, ⟨56, true, (78777/250000)⟩, ⟨45, true, (162673/500000)⟩, ⟨39, true, (374959/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [24, 90, 30], ⟨347, true, (89467/250000)⟩⟩, ⟨.polynomial 61, [25, 90, 30], ⟨349, true, (430247/1000000)⟩⟩, ⟨.polynomial 62, [47, 23, 46], ⟨138, true, (425967/1000000)⟩⟩, ⟨.polynomial 63, [20, 91, 30], ⟨139, true, (366343/1000000)⟩⟩, ⟨.polynomial 64, [94, 25, 32], ⟨378, true, (40299/125000)⟩⟩, ⟨.polynomial 65, [26, 94, 51], ⟨389, true, (92791/250000)⟩⟩, ⟨.polynomial 66, [91, 21, 86], ⟨148, true, (166471/500000)⟩⟩, ⟨.polynomial 67, [90, 21, 87], ⟨158, true, (17817/50000)⟩⟩]
def state23 : List Endpoint := [⟨158, true, (17817/50000)⟩, ⟨148, true, (166471/500000)⟩, ⟨389, true, (92791/250000)⟩, ⟨378, true, (40299/125000)⟩, ⟨139, true, (366343/1000000)⟩, ⟨138, true, (425967/1000000)⟩, ⟨349, true, (430247/1000000)⟩, ⟨347, true, (89467/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [41, 35, 87], ⟨169, true, (4041/12500)⟩⟩, ⟨.polynomial 85, [115, 98, 16, 107, 17], ⟨239, true, (13407/100000)⟩⟩, ⟨.polynomial 86, [23, 31, 19, 100, 42], ⟨36, true, (118077/1000000)⟩⟩, ⟨.polynomial 6, [46, 102, 108, 103, 76], ⟨234, true, (108821/1000000)⟩⟩, ⟨.polynomial 8, [0, 43, 107, 104, 82], ⟨346, true, (59359/500000)⟩⟩, ⟨.polynomial 9, [1, 6, 109, 104, 72], ⟨248, true, (14447/125000)⟩⟩, ⟨.polynomial 87, [16, 50, 110, 100, 83], ⟨145, true, (32373/250000)⟩⟩, ⟨.polynomial 70, [102, 51, 101, 8, 73], ⟨489, true, (35509/250000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (35509/250000)⟩, ⟨145, true, (32373/250000)⟩, ⟨248, true, (14447/125000)⟩, ⟨346, true, (59359/500000)⟩, ⟨234, true, (108821/1000000)⟩, ⟨36, true, (118077/1000000)⟩, ⟨239, true, (13407/100000)⟩, ⟨169, true, (4041/12500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [22, 98, 76, 102, 74], ⟨59, true, (130671/1000000)⟩⟩, ⟨.polynomial 72, [104, 99, 103, 9, 75], ⟨589, true, (34141/250000)⟩⟩, ⟨.polynomial 10, [123, 110, 122, 53, 88], ⟨13, true, (10859/100000)⟩⟩, ⟨.polynomial 73, [115, 52, 38, 104, 20], ⟨127, true, (4841/31250)⟩⟩, ⟨.polynomial 88, [112, 53, 65, 105, 21], ⟨137, true, (73401/500000)⟩⟩, ⟨.polynomial 75, [20, 4, 109, 27, 19, 123, 96], ⟨479, true, (134559/1000000)⟩⟩, ⟨.polynomial 76, [17, 5, 16, 124, 110, 26, 97], ⟨789, true, (133073/1000000)⟩⟩, ⟨.polynomial 14, [115, 122, 16, 12, 114, 45, 88], ⟨46, true, (6737/40000)⟩⟩]
def state25 : List Endpoint := [⟨46, true, (6737/40000)⟩, ⟨789, true, (133073/1000000)⟩, ⟨479, true, (134559/1000000)⟩, ⟨137, true, (73401/500000)⟩, ⟨127, true, (4841/31250)⟩, ⟨13, true, (10859/100000)⟩, ⟨589, true, (34141/250000)⟩, ⟨59, true, (130671/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨46, true, (6737/40000)⟩, ⟨789, true, (133073/1000000)⟩, ⟨479, true, (134559/1000000)⟩, ⟨137, true, (73401/500000)⟩, ⟨127, true, (4841/31250)⟩, ⟨13, true, (10859/100000)⟩, ⟨589, true, (34141/250000)⟩, ⟨489, true, (35509/250000)⟩, ⟨145, true, (32373/250000)⟩, ⟨248, true, (14447/125000)⟩, ⟨346, true, (59359/500000)⟩, ⟨234, true, (108821/1000000)⟩, ⟨239, true, (13407/100000)⟩, ⟨169, true, (4041/12500)⟩, ⟨158, true, (17817/50000)⟩, ⟨148, true, (166471/500000)⟩, ⟨389, true, (92791/250000)⟩, ⟨378, true, (40299/125000)⟩, ⟨139, true, (366343/1000000)⟩, ⟨138, true, (425967/1000000)⟩, ⟨349, true, (430247/1000000)⟩, ⟨249, true, (113307/250000)⟩, ⟨146, false, (36167/62500)⟩, ⟨245, true, (179459/500000)⟩, ⟨69, true, (158527/500000)⟩, ⟨58, true, (3363/8000)⟩, ⟨56, true, (78777/250000)⟩, ⟨45, true, (162673/500000)⟩, ⟨39, true, (374959/1000000)⟩, ⟨34, true, (79649/200000)⟩, ⟨24, true, (20487/50000)⟩, ⟨67, true, (32277/250000)⟩, ⟨37, true, (187013/1000000)⟩, ⟨578, true, (8517/50000)⟩, ⟨27, true, (162923/1000000)⟩, ⟨26, true, (9679/62500)⟩, ⟨126, true, (20217/100000)⟩, ⟨456, false, (360787/1000000)⟩, ⟨368, true, (2007/15625)⟩, ⟨69, false, (608207/1000000)⟩, ⟨457, true, (69673/500000)⟩, ⟨469, true, (218547/1000000)⟩, ⟨467, true, (18271/125000)⟩, ⟨167, true, (102077/1000000)⟩, ⟨123, true, (108777/1000000)⟩, ⟨149, true, (134403/1000000)⟩, ⟨89, true, (93599/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (10899/12500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 40, 42, 43, 44, 45, 49, 50, 53, 54, 57, 59, 60, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 77, [72, 93, 45, 92, 76, 91, 49], ⟨79, true, (97377/1000000)⟩⟩, ⟨.polynomial 16, [80, 31, 25, 12, 29, 86, 61], ⟨36, true, (30851/250000)⟩⟩, ⟨.polynomial 17, [28, 11, 91, 25, 27, 87, 71], ⟨568, true, (19727/125000)⟩⟩, ⟨.polynomial 19, [92, 24, 49, 88, 27, 12, 72], ⟨689, true, (10291/62500)⟩⟩, ⟨.polynomial 20, [17, 15, 83, 90, 22, 89, 64], ⟨136, true, (30723/200000)⟩⟩, ⟨.polynomial 79, [20, 93, 24, 90, 86, 41, 55], ⟨268, true, (102509/1000000)⟩⟩, ⟨.polynomial 22, [81, 22, 77, 26, 21, 84, 61], ⟨478, true, (152891/1000000)⟩⟩, ⟨.polynomial 27, [18, 50, 93, 87, 51, 49, 57], ⟨267, true, (104997/1000000)⟩⟩]
def state26 : List Endpoint := [⟨267, true, (104997/1000000)⟩, ⟨478, true, (152891/1000000)⟩, ⟨268, true, (102509/1000000)⟩, ⟨136, true, (30723/200000)⟩, ⟨689, true, (10291/62500)⟩, ⟨568, true, (19727/125000)⟩, ⟨36, true, (30851/250000)⟩, ⟨79, true, (97377/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 28, [94, 97, 102, 2, 103, 82, 77], ⟨168, true, (147523/1000000)⟩⟩, ⟨.polynomial 29, [38, 80, 103, 26, 14, 2, 59], ⟨78, true, (82339/500000)⟩⟩, ⟨.polynomial 31, [45, 10, 95], ⟨24, true, (416289/1000000)⟩⟩, ⟨.polynomial 80, [46, 100, 5], ⟨28, true, (350373/1000000)⟩⟩, ⟨.polynomial 32, [10, 101, 50], ⟨38, true, (86213/250000)⟩⟩, ⟨.polynomial 33, [45, 12, 91], ⟨39, true, (37739/100000)⟩⟩, ⟨.polynomial 34, [107, 13, 16], ⟨49, true, (40617/125000)⟩⟩, ⟨.polynomial 81, [46, 14, 85], ⟨69, true, (63897/200000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (63897/200000)⟩, ⟨49, true, (40617/125000)⟩, ⟨39, true, (37739/100000)⟩, ⟨38, true, (86213/250000)⟩, ⟨28, true, (350373/1000000)⟩, ⟨24, true, (416289/1000000)⟩, ⟨78, true, (82339/500000)⟩, ⟨168, true, (147523/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [6, 15, 17], ⟨89, true, (49391/125000)⟩⟩, ⟨.polynomial 38, [27, 97, 59], ⟨347, true, (178943/500000)⟩⟩, ⟨.polynomial 39, [28, 97, 59], ⟨349, true, (86053/200000)⟩⟩, ⟨.polynomial 42, [94, 12, 90], ⟨148, true, (338891/1000000)⟩⟩, ⟨.polynomial 45, [33, 79], ⟨269, true, (145807/1000000)⟩⟩, ⟨.polynomial 83, [34, 43], ⟨149, true, (35103/250000)⟩⟩, ⟨.polynomial 89, [64, 59], ⟨567, true, (47309/500000)⟩⟩, ⟨.polynomial 48, [34], ⟨123, true, (108821/1000000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (108821/1000000)⟩, ⟨567, true, (47309/500000)⟩, ⟨149, true, (35103/250000)⟩, ⟨269, true, (145807/1000000)⟩, ⟨148, true, (338891/1000000)⟩, ⟨349, true, (86053/200000)⟩, ⟨347, true, (178943/500000)⟩, ⟨89, true, (49391/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [32], ⟨134, false, (217627/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 19, 114, 60, 52, 48, 102], ⟨456, true, (22347/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 20, 115, 61, 120, 112, 6], ⟨146, true, (181789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 21, 116, 62, 118, 31, 98], ⟨167, true, (103173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [93, 66, 117, 26, 121, 10, 21], ⟨467, true, (4739/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [94, 67, 118, 27, 14, 10, 36], ⟨469, true, (58537/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [94, 70, 122, 123, 119, 104, 27], ⟨678, true, (51213/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [78, 8, 62, 123, 121, 103, 44], ⟨179, true, (129659/1000000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (129659/1000000)⟩, ⟨678, true, (51213/500000)⟩, ⟨469, true, (58537/250000)⟩, ⟨467, true, (4739/31250)⟩, ⟨167, true, (103173/1000000)⟩, ⟨146, true, (181789/500000)⟩, ⟨456, true, (22347/125000)⟩, ⟨134, false, (217627/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨179, true, (129659/1000000)⟩, ⟨678, true, (51213/500000)⟩, ⟨469, true, (58537/250000)⟩, ⟨467, true, (4739/31250)⟩, ⟨167, true, (103173/1000000)⟩, ⟨146, true, (181789/500000)⟩, ⟨456, true, (22347/125000)⟩, ⟨134, false, (217627/250000)⟩, ⟨123, true, (108821/1000000)⟩, ⟨567, true, (47309/500000)⟩, ⟨149, true, (35103/250000)⟩, ⟨269, true, (145807/1000000)⟩, ⟨148, true, (338891/1000000)⟩, ⟨347, true, (178943/500000)⟩, ⟨89, true, (49391/125000)⟩, ⟨69, true, (63897/200000)⟩, ⟨39, true, (37739/100000)⟩, ⟨38, true, (86213/250000)⟩, ⟨28, true, (350373/1000000)⟩, ⟨24, true, (416289/1000000)⟩, ⟨78, true, (82339/500000)⟩, ⟨168, true, (147523/1000000)⟩, ⟨267, true, (104997/1000000)⟩, ⟨478, true, (152891/1000000)⟩, ⟨268, true, (102509/1000000)⟩, ⟨136, true, (30723/200000)⟩, ⟨689, true, (10291/62500)⟩, ⟨568, true, (19727/125000)⟩, ⟨36, true, (30851/250000)⟩, ⟨79, true, (97377/1000000)⟩, ⟨46, true, (6737/40000)⟩, ⟨789, true, (133073/1000000)⟩, ⟨137, true, (73401/500000)⟩, ⟨127, true, (4841/31250)⟩, ⟨13, true, (10859/100000)⟩, ⟨589, true, (34141/250000)⟩, ⟨234, true, (108821/1000000)⟩, ⟨239, true, (13407/100000)⟩, ⟨158, true, (17817/50000)⟩, ⟨378, true, (40299/125000)⟩, ⟨146, false, (36167/62500)⟩, ⟨45, true, (162673/500000)⟩, ⟨67, true, (32277/250000)⟩, ⟨578, true, (8517/50000)⟩, ⟨27, true, (162923/1000000)⟩, ⟨126, true, (20217/100000)⟩, ⟨69, false, (608207/1000000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 43, 44, 46, 49, 54, 59, 63, 65, 66, 68, 71, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 43, 20, 91, 64, 56], ⟨378, false, (234893/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 70, 30, 43, 42, 7, 76], ⟨457, true, (7113/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [62, 7, 47, 86, 68, 64, 91], ⟨69, false, (151833/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [63, 8, 48, 87, 39, 84], ⟨346, true, (119137/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [64, 9, 49, 88, 62, 56], ⟨169, false, (239387/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [53, 8, 27, 89, 99, 98, 95], ⟨16, true, (126443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 9, 28, 90, 92, 86, 45], ⟨368, true, (32383/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 32, 3, 64, 56], ⟨456, false, (89883/250000)⟩⟩]
def state30 : List Endpoint := [⟨456, false, (89883/250000)⟩, ⟨368, true, (32383/250000)⟩, ⟨16, true, (126443/1000000)⟩, ⟨169, false, (239387/500000)⟩, ⟨346, true, (119137/1000000)⟩, ⟨69, false, (151833/250000)⟩, ⟨457, true, (7113/50000)⟩, ⟨378, false, (234893/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 82, 40, 21, 15], ⟨347, false, (315353/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 12, 88, 5, 17, 94, 42], ⟨126, true, (101907/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 89, 105, 54, 28], ⟨26, true, (163229/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [51, 15, 14, 85, 92, 36], ⟨137, true, (148423/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [65, 82, 35, 86, 31, 106, 30], ⟨27, true, (21069/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 82, 13, 17, 21, 100, 50], ⟨237, true, (104923/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 83, 14, 18, 52, 41, 49], ⟨578, true, (185009/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [66, 46, 15, 85, 49, 32, 31], ⟨37, true, (191269/1000000)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (191269/1000000)⟩, ⟨578, true, (185009/1000000)⟩, ⟨237, true, (104923/1000000)⟩, ⟨27, true, (21069/125000)⟩, ⟨137, true, (148423/1000000)⟩, ⟨26, true, (163229/1000000)⟩, ⟨126, true, (101907/500000)⟩, ⟨347, false, (315353/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [67, 47, 16, 86, 10, 104, 31], ⟨67, true, (130917/1000000)⟩⟩, ⟨.polynomial 50, [6, 47, 101], ⟨24, true, (212327/500000)⟩⟩, ⟨.polynomial 90, [7, 106, 42], ⟨28, true, (179369/500000)⟩⟩, ⟨.polynomial 84, [47, 49, 15], ⟨34, true, (205483/500000)⟩⟩, ⟨.polynomial 51, [84, 108, 13], ⟨36, false, (161761/500000)⟩⟩, ⟨.polynomial 52, [5, 50, 98], ⟨39, true, (190823/500000)⟩⟩, ⟨.polynomial 53, [114, 113, 20], ⟨45, true, (16413/50000)⟩⟩, ⟨.polynomial 54, [114, 6, 32], ⟨56, true, (63707/200000)⟩⟩]
def state32 : List Endpoint := [⟨56, true, (63707/200000)⟩, ⟨45, true, (16413/50000)⟩, ⟨39, true, (190823/500000)⟩, ⟨36, false, (161761/500000)⟩, ⟨34, true, (205483/500000)⟩, ⟨28, true, (179369/500000)⟩, ⟨24, true, (212327/500000)⟩, ⟨67, true, (130917/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [115, 44, 9], ⟨58, true, (442687/1000000)⟩⟩, ⟨.polynomial 56, [8, 54, 94], ⟨69, true, (160647/500000)⟩⟩, ⟨.polynomial 57, [110, 108, 32], ⟨245, true, (45597/125000)⟩⟩, ⟨.polynomial 58, [87, 111, 17], ⟨146, false, (144257/250000)⟩⟩, ⟨.polynomial 59, [112, 39, 30], ⟨249, true, (94591/200000)⟩⟩, ⟨.polynomial 60, [25, 108, 32], ⟨347, true, (72757/200000)⟩⟩, ⟨.polynomial 61, [26, 108, 32], ⟨349, true, (89257/200000)⟩⟩, ⟨.polynomial 62, [56, 24, 52], ⟨138, true, (43067/100000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (43067/100000)⟩, ⟨349, true, (89257/200000)⟩, ⟨347, true, (72757/200000)⟩, ⟨249, true, (94591/200000)⟩, ⟨146, false, (144257/250000)⟩, ⟨245, true, (45597/125000)⟩, ⟨69, true, (160647/500000)⟩, ⟨58, true, (442687/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨138, true, (43067/100000)⟩, ⟨349, true, (89257/200000)⟩, ⟨347, true, (72757/200000)⟩, ⟨249, true, (94591/200000)⟩, ⟨146, false, (144257/250000)⟩, ⟨245, true, (45597/125000)⟩, ⟨69, true, (160647/500000)⟩, ⟨58, true, (442687/1000000)⟩, ⟨56, true, (63707/200000)⟩, ⟨45, true, (16413/50000)⟩, ⟨39, true, (190823/500000)⟩, ⟨36, false, (161761/500000)⟩, ⟨34, true, (205483/500000)⟩, ⟨28, true, (179369/500000)⟩, ⟨24, true, (212327/500000)⟩, ⟨67, true, (130917/1000000)⟩, ⟨37, true, (191269/1000000)⟩, ⟨578, true, (185009/1000000)⟩, ⟨237, true, (104923/1000000)⟩, ⟨27, true, (21069/125000)⟩, ⟨137, true, (148423/1000000)⟩, ⟨26, true, (163229/1000000)⟩, ⟨126, true, (101907/500000)⟩, ⟨456, false, (89883/250000)⟩, ⟨368, true, (32383/250000)⟩, ⟨16, true, (126443/1000000)⟩, ⟨69, false, (151833/250000)⟩, ⟨457, true, (7113/50000)⟩, ⟨179, true, (129659/1000000)⟩, ⟨678, true, (51213/500000)⟩, ⟨469, true, (58537/250000)⟩, ⟨467, true, (4739/31250)⟩, ⟨167, true, (103173/1000000)⟩, ⟨146, true, (181789/500000)⟩, ⟨134, false, (217627/250000)⟩, ⟨123, true, (108821/1000000)⟩, ⟨149, true, (35103/250000)⟩, ⟨148, true, (338891/1000000)⟩, ⟨89, true, (49391/125000)⟩, ⟨78, true, (82339/500000)⟩, ⟨136, true, (30723/200000)⟩, ⟨689, true, (10291/62500)⟩, ⟨36, true, (30851/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 42, 44, 46, 52, 57, 58, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 63, [20, 73, 28], ⟨139, true, (185541/500000)⟩⟩, ⟨.polynomial 64, [76, 25, 30], ⟨378, true, (162479/500000)⟩⟩, ⟨.polynomial 65, [26, 76, 43], ⟨389, true, (96797/250000)⟩⟩, ⟨.polynomial 67, [71, 20, 69], ⟨158, true, (371009/1000000)⟩⟩, ⟨.polynomial 68, [36, 32, 69], ⟨169, true, (40729/125000)⟩⟩, ⟨.polynomial 85, [96, 79, 15, 88, 16], ⟨239, true, (68221/500000)⟩⟩, ⟨.polynomial 6, [41, 82, 88, 83, 57], ⟨234, true, (108827/1000000)⟩⟩, ⟨.polynomial 8, [0, 40, 87, 84, 63], ⟨346, true, (119139/1000000)⟩⟩]
def state34 : List Endpoint := [⟨346, true, (119139/1000000)⟩, ⟨234, true, (108827/1000000)⟩, ⟨239, true, (68221/500000)⟩, ⟨169, true, (40729/125000)⟩, ⟨158, true, (371009/1000000)⟩, ⟨389, true, (96797/250000)⟩, ⟨378, true, (162479/500000)⟩, ⟨139, true, (185541/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [1, 45, 89, 84, 42], ⟨248, true, (116509/1000000)⟩⟩, ⟨.polynomial 87, [14, 45, 90, 80, 64], ⟨145, true, (132913/1000000)⟩⟩, ⟨.polynomial 70, [82, 46, 81, 47, 55], ⟨489, true, (14567/100000)⟩⟩, ⟨.polynomial 71, [20, 78, 57, 82, 56], ⟨59, true, (131557/1000000)⟩⟩, ⟨.polynomial 91, [17, 79, 91, 83, 57], ⟨259, true, (216969/1000000)⟩⟩, ⟨.polynomial 72, [85, 80, 84, 9, 58], ⟨589, true, (70511/500000)⟩⟩, ⟨.polynomial 10, [104, 91, 103, 49, 70], ⟨13, true, (27151/250000)⟩⟩, ⟨.polynomial 73, [96, 47, 37, 85, 19], ⟨127, true, (19617/125000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (19617/125000)⟩, ⟨13, true, (27151/250000)⟩, ⟨589, true, (70511/500000)⟩, ⟨259, true, (216969/1000000)⟩, ⟨59, true, (131557/1000000)⟩, ⟨489, true, (14567/100000)⟩, ⟨145, true, (132913/1000000)⟩, ⟨248, true, (116509/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 88, [93, 48, 56, 86, 20], ⟨137, true, (29769/200000)⟩⟩, ⟨.polynomial 75, [19, 5, 90, 26, 18, 104, 78], ⟨479, true, (27569/200000)⟩⟩, ⟨.polynomial 76, [16, 6, 15, 105, 91, 25, 79], ⟨789, true, (137889/1000000)⟩⟩, ⟨.polynomial 14, [96, 103, 56, 61, 95, 44, 70], ⟨46, true, (172173/1000000)⟩⟩, ⟨.polynomial 77, [87, 108, 56, 107, 91, 106, 65], ⟨79, true, (99203/1000000)⟩⟩, ⟨.polynomial 92, [104, 60, 96, 34, 39, 105, 81], ⟨267, true, (53507/500000)⟩⟩, ⟨.polynomial 93, [105, 60, 96, 35, 16, 106, 82], ⟨269, true, (151631/1000000)⟩⟩, ⟨.polynomial 16, [97, 37, 29, 16, 33, 103, 78], ⟨36, true, (63121/500000)⟩⟩]
def state36 : List Endpoint := [⟨36, true, (63121/500000)⟩, ⟨269, true, (151631/1000000)⟩, ⟨267, true, (53507/500000)⟩, ⟨79, true, (99203/1000000)⟩, ⟨46, true, (172173/1000000)⟩, ⟨789, true, (137889/1000000)⟩, ⟨479, true, (27569/200000)⟩, ⟨137, true, (29769/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 17, [32, 15, 108, 29, 31, 104, 88], ⟨568, true, (162617/1000000)⟩⟩, ⟨.polynomial 19, [109, 28, 63, 105, 31, 16, 89], ⟨689, true, (85627/500000)⟩⟩, ⟨.polynomial 20, [21, 19, 100, 107, 25, 106, 81], ⟨136, true, (77221/500000)⟩⟩, ⟨.polynomial 79, [64, 110, 27, 107, 103, 49, 61], ⟨268, true, (103989/1000000)⟩⟩, ⟨.polynomial 22, [98, 25, 94, 29, 65, 101, 78], ⟨478, true, (79007/500000)⟩⟩, ⟨.polynomial 94, [34, 57, 100, 13, 16, 99, 84], ⟨157, true, (94229/1000000)⟩⟩, ⟨.polynomial 28, [111, 114, 119, 2, 120, 99, 94], ⟨168, true, (148121/1000000)⟩⟩, ⟨.polynomial 29, [43, 97, 120, 29, 16, 2, 65], ⟨78, true, (20971/125000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (20971/125000)⟩, ⟨168, true, (148121/1000000)⟩, ⟨157, true, (94229/1000000)⟩, ⟨478, true, (79007/500000)⟩, ⟨268, true, (103989/1000000)⟩, ⟨136, true, (77221/500000)⟩, ⟨689, true, (85627/500000)⟩, ⟨568, true, (162617/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨78, true, (20971/125000)⟩, ⟨168, true, (148121/1000000)⟩, ⟨157, true, (94229/1000000)⟩, ⟨478, true, (79007/500000)⟩, ⟨268, true, (103989/1000000)⟩, ⟨136, true, (77221/500000)⟩, ⟨689, true, (85627/500000)⟩, ⟨568, true, (162617/1000000)⟩, ⟨36, true, (63121/500000)⟩, ⟨269, true, (151631/1000000)⟩, ⟨267, true, (53507/500000)⟩, ⟨79, true, (99203/1000000)⟩, ⟨46, true, (172173/1000000)⟩, ⟨789, true, (137889/1000000)⟩, ⟨479, true, (27569/200000)⟩, ⟨137, true, (29769/200000)⟩, ⟨127, true, (19617/125000)⟩, ⟨13, true, (27151/250000)⟩, ⟨589, true, (70511/500000)⟩, ⟨489, true, (14567/100000)⟩, ⟨145, true, (132913/1000000)⟩, ⟨346, true, (119139/1000000)⟩, ⟨234, true, (108827/1000000)⟩, ⟨239, true, (68221/500000)⟩, ⟨169, true, (40729/125000)⟩, ⟨378, true, (162479/500000)⟩, ⟨146, false, (144257/250000)⟩, ⟨245, true, (45597/125000)⟩, ⟨45, true, (16413/50000)⟩, ⟨67, true, (130917/1000000)⟩, ⟨37, true, (191269/1000000)⟩, ⟨578, true, (185009/1000000)⟩, ⟨27, true, (21069/125000)⟩, ⟨26, true, (163229/1000000)⟩, ⟨126, true, (101907/500000)⟩, ⟨456, false, (89883/250000)⟩, ⟨368, true, (32383/250000)⟩, ⟨69, false, (151833/250000)⟩, ⟨457, true, (7113/50000)⟩, ⟨469, true, (58537/250000)⟩, ⟨467, true, (4739/31250)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 26, 27, 30, 36, 37, 41, 47, 48, 49, 51, 53, 54, 55, 56, 58, 59, 62, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [33, 12, 77], ⟨24, true, (214201/500000)⟩⟩, ⟨.polynomial 80, [34, 82, 5], ⟨28, true, (180109/500000)⟩⟩, ⟨.polynomial 32, [10, 83, 38], ⟨38, true, (174387/500000)⟩⟩, ⟨.polynomial 33, [33, 14, 73], ⟨39, true, (23967/62500)⟩⟩, ⟨.polynomial 34, [89, 15, 18], ⟨49, true, (5157/15625)⟩⟩, ⟨.polynomial 81, [34, 16, 68], ⟨69, true, (4039/12500)⟩⟩, ⟨.polynomial 36, [6, 17, 19], ⟨89, true, (20243/50000)⟩⟩, ⟨.polynomial 95, [84, 17, 47], ⟨247, true, (175831/500000)⟩⟩]
def state38 : List Endpoint := [⟨247, true, (175831/500000)⟩, ⟨89, true, (20243/50000)⟩, ⟨69, true, (4039/12500)⟩, ⟨49, true, (5157/15625)⟩, ⟨39, true, (23967/62500)⟩, ⟨38, true, (174387/500000)⟩, ⟨28, true, (180109/500000)⟩, ⟨24, true, (214201/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [29, 80, 48], ⟨347, true, (363787/1000000)⟩⟩, ⟨.polynomial 39, [30, 80, 48], ⟨349, true, (446287/1000000)⟩⟩, ⟨.polynomial 42, [77, 13, 74], ⟨148, true, (172007/500000)⟩⟩, ⟨.polynomial 43, [13, 42, 75], ⟨158, true, (186119/500000)⟩⟩, ⟨.polynomial 46, [3, 63], ⟨357, true, (49821/250000)⟩⟩, ⟨.polynomial 83, [37, 39], ⟨149, true, (35511/250000)⟩⟩, ⟨.polynomial 89, [54, 49], ⟨567, true, (98351/1000000)⟩⟩, ⟨.polynomial 48, [37], ⟨123, true, (108827/1000000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (108827/1000000)⟩, ⟨567, true, (98351/1000000)⟩, ⟨149, true, (35511/250000)⟩, ⟨357, true, (49821/250000)⟩, ⟨158, true, (186119/500000)⟩, ⟨148, true, (172007/500000)⟩, ⟨349, true, (446287/1000000)⟩, ⟨347, true, (363787/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 49, [36], ⟨134, false, (867087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 21, 98, 50, 45, 44, 86], ⟨456, true, (90441/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 22, 99, 51, 104, 96, 7], ⟨146, true, (365941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 23, 100, 52, 104, 11, 22], ⟨467, true, (38563/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 24, 101, 53, 103, 36, 84], ⟨167, true, (20701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [80, 8, 105, 51, 79, 71], ⟨378, false, (58679/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [80, 58, 103, 30, 17, 12, 41], ⟨469, true, (120303/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [80, 61, 107, 108, 104, 89, 30], ⟨678, true, (25781/250000)⟩⟩]
def state40 : List Endpoint := [⟨678, true, (25781/250000)⟩, ⟨469, true, (120303/500000)⟩, ⟨378, false, (58679/125000)⟩, ⟨167, true, (20701/200000)⟩, ⟨467, true, (38563/250000)⟩, ⟨146, true, (365941/1000000)⟩, ⟨456, true, (90441/500000)⟩, ⟨134, false, (867087/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [65, 9, 53, 108, 106, 89, 48], ⟨179, true, (26013/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 88, 36, 54, 53, 7, 93], ⟨457, true, (143379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [80, 7, 60, 103, 86, 82, 108], ⟨69, false, (606717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [81, 8, 61, 104, 49, 101], ⟨346, true, (119433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [82, 9, 62, 105, 80, 74], ⟨169, false, (478587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [71, 9, 39, 106, 116, 115, 112], ⟨16, true, (25417/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [72, 10, 40, 107, 109, 103, 55], ⟨368, true, (129941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 36, 3, 82, 74], ⟨456, false, (358631/1000000)⟩⟩]
def state41 : List Endpoint := [⟨456, false, (358631/1000000)⟩, ⟨368, true, (129941/1000000)⟩, ⟨16, true, (25417/200000)⟩, ⟨169, false, (478587/1000000)⟩, ⟨346, true, (119433/1000000)⟩, ⟨69, false, (606717/1000000)⟩, ⟨457, true, (143379/1000000)⟩, ⟨179, true, (26013/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 99, 47, 23, 15], ⟨347, false, (312621/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 13, 105, 5, 17, 111, 49], ⟨126, true, (3204/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 10, 3, 106, 122, 66, 32], ⟨26, true, (41713/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [61, 14, 15, 102, 109, 40], ⟨137, true, (74689/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [83, 100, 39, 103, 35, 123, 34], ⟨27, true, (171409/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 100, 12, 16, 21, 117, 60], ⟨237, true, (10547/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 101, 13, 17, 26, 45, 56], ⟨578, true, (191821/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [84, 52, 14, 103, 56, 36, 35], ⟨37, true, (9651/50000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (9651/50000)⟩, ⟨578, true, (191821/1000000)⟩, ⟨237, true, (10547/100000)⟩, ⟨27, true, (171409/1000000)⟩, ⟨137, true, (74689/500000)⟩, ⟨26, true, (41713/250000)⟩, ⟨126, true, (3204/15625)⟩, ⟨347, false, (312621/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨37, true, (9651/50000)⟩, ⟨578, true, (191821/1000000)⟩, ⟨237, true, (10547/100000)⟩, ⟨27, true, (171409/1000000)⟩, ⟨137, true, (74689/500000)⟩, ⟨26, true, (41713/250000)⟩, ⟨126, true, (3204/15625)⟩, ⟨456, false, (358631/1000000)⟩, ⟨368, true, (129941/1000000)⟩, ⟨16, true, (25417/200000)⟩, ⟨346, true, (119433/1000000)⟩, ⟨69, false, (606717/1000000)⟩, ⟨457, true, (143379/1000000)⟩, ⟨179, true, (26013/200000)⟩, ⟨678, true, (25781/250000)⟩, ⟨469, true, (120303/500000)⟩, ⟨167, true, (20701/200000)⟩, ⟨467, true, (38563/250000)⟩, ⟨146, true, (365941/1000000)⟩, ⟨456, true, (90441/500000)⟩, ⟨134, false, (867087/1000000)⟩, ⟨123, true, (108827/1000000)⟩, ⟨567, true, (98351/1000000)⟩, ⟨149, true, (35511/250000)⟩, ⟨148, true, (172007/500000)⟩, ⟨89, true, (20243/50000)⟩, ⟨69, true, (4039/12500)⟩, ⟨78, true, (20971/125000)⟩, ⟨168, true, (148121/1000000)⟩, ⟨157, true, (94229/1000000)⟩, ⟨268, true, (103989/1000000)⟩, ⟨136, true, (77221/500000)⟩, ⟨689, true, (85627/500000)⟩, ⟨36, true, (63121/500000)⟩, ⟨269, true, (151631/1000000)⟩, ⟨79, true, (99203/1000000)⟩, ⟨46, true, (172173/1000000)⟩, ⟨789, true, (137889/1000000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 33, 34, 40, 41, 42, 44, 45, 46, 48, 49, 51, 52, 53, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [42, 37, 13, 61, 9, 78, 26], ⟨67, true, (131791/1000000)⟩⟩, ⟨.polynomial 50, [6, 37, 75], ⟨24, true, (17281/40000)⟩⟩, ⟨.polynomial 90, [7, 80, 32], ⟨28, true, (363841/1000000)⟩⟩, ⟨.polynomial 84, [36, 39, 13], ⟨34, true, (52231/125000)⟩⟩, ⟨.polynomial 51, [59, 82, 12], ⟨36, false, (323113/1000000)⟩⟩, ⟨.polynomial 52, [5, 40, 72], ⟨39, true, (385223/1000000)⟩⟩, ⟨.polynomial 53, [88, 87, 18], ⟨45, true, (329379/1000000)⟩⟩, ⟨.polynomial 54, [88, 6, 29], ⟨56, true, (161571/500000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (161571/500000)⟩, ⟨45, true, (329379/1000000)⟩, ⟨39, true, (385223/1000000)⟩, ⟨36, false, (323113/1000000)⟩, ⟨34, true, (52231/125000)⟩, ⟨28, true, (363841/1000000)⟩, ⟨24, true, (17281/40000)⟩, ⟨67, true, (131791/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 55, [89, 35, 9], ⟨58, true, (452589/1000000)⟩⟩, ⟨.polynomial 56, [8, 44, 69], ⟨69, true, (161997/500000)⟩⟩, ⟨.polynomial 57, [84, 82, 29], ⟨245, true, (183441/500000)⟩⟩, ⟨.polynomial 58, [62, 85, 17], ⟨146, false, (287893/500000)⟩⟩, ⟨.polynomial 59, [86, 46, 27], ⟨249, true, (485237/1000000)⟩⟩, ⟨.polynomial 60, [23, 82, 30], ⟨347, true, (73337/200000)⟩⟩, ⟨.polynomial 61, [24, 82, 29], ⟨349, true, (453039/1000000)⟩⟩, ⟨.polynomial 62, [46, 23, 43], ⟨138, true, (54063/125000)⟩⟩]
def state44 : List Endpoint := [⟨138, true, (54063/125000)⟩, ⟨349, true, (453039/1000000)⟩, ⟨347, true, (73337/200000)⟩, ⟨249, true, (485237/1000000)⟩, ⟨146, false, (287893/500000)⟩, ⟨245, true, (183441/500000)⟩, ⟨69, true, (161997/500000)⟩, ⟨58, true, (452589/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 63, [20, 83, 29], ⟨139, true, (372443/1000000)⟩⟩, ⟨.polynomial 64, [86, 25, 31], ⟨378, true, (65213/200000)⟩⟩, ⟨.polynomial 65, [26, 86, 50], ⟨389, true, (78839/200000)⟩⟩, ⟨.polynomial 67, [48, 20, 80], ⟨158, true, (7581/20000)⟩⟩, ⟨.polynomial 68, [36, 33, 80], ⟨169, true, (32657/100000)⟩⟩, ⟨.polynomial 85, [106, 89, 15, 98, 16], ⟨239, true, (34411/250000)⟩⟩, ⟨.polynomial 6, [43, 92, 98, 93, 68], ⟨234, true, (27207/250000)⟩⟩, ⟨.polynomial 8, [0, 41, 97, 94, 74], ⟨346, true, (59717/500000)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (59717/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨239, true, (34411/250000)⟩, ⟨169, true, (32657/100000)⟩, ⟨158, true, (7581/20000)⟩, ⟨389, true, (78839/200000)⟩, ⟨378, true, (65213/200000)⟩, ⟨139, true, (372443/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 9, [1, 48, 99, 94, 44], ⟨248, true, (29403/250000)⟩⟩, ⟨.polynomial 87, [14, 48, 100, 90, 75], ⟨145, true, (6697/50000)⟩⟩, ⟨.polynomial 70, [92, 49, 91, 50, 66], ⟨489, true, (147723/1000000)⟩⟩, ⟨.polynomial 71, [20, 89, 68, 92, 67], ⟨59, true, (131897/1000000)⟩⟩, ⟨.polynomial 91, [17, 90, 101, 93, 68], ⟨259, true, (217609/1000000)⟩⟩, ⟨.polynomial 72, [95, 91, 94, 9, 69], ⟨589, true, (71733/500000)⟩⟩, ⟨.polynomial 10, [114, 101, 113, 51, 81], ⟨13, true, (54303/500000)⟩⟩, ⟨.polynomial 73, [106, 47, 37, 95, 19], ⟨127, true, (1263/8000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (1263/8000)⟩, ⟨13, true, (54303/500000)⟩, ⟨589, true, (71733/500000)⟩, ⟨259, true, (217609/1000000)⟩, ⟨59, true, (131897/1000000)⟩, ⟨489, true, (147723/1000000)⟩, ⟨145, true, (6697/50000)⟩, ⟨248, true, (29403/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 88, [103, 48, 63, 96, 20], ⟨137, true, (1497/10000)⟩⟩, ⟨.polynomial 75, [19, 5, 100, 26, 18, 114, 89], ⟨479, true, (139269/1000000)⟩⟩, ⟨.polynomial 76, [16, 6, 15, 115, 101, 25, 90], ⟨789, true, (17499/125000)⟩⟩, ⟨.polynomial 14, [106, 113, 59, 68, 105, 44, 81], ⟨46, true, (34921/200000)⟩⟩, ⟨.polynomial 77, [98, 118, 59, 117, 101, 116, 76], ⟨79, true, (99699/1000000)⟩⟩, ⟨.polynomial 92, [114, 64, 106, 34, 39, 115, 92], ⟨267, true, (54251/500000)⟩⟩, ⟨.polynomial 93, [115, 63, 106, 35, 16, 116, 93], ⟨269, true, (77181/500000)⟩⟩, ⟨.polynomial 16, [107, 37, 29, 16, 33, 113, 89], ⟨36, true, (127749/1000000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (127749/1000000)⟩, ⟨269, true, (77181/500000)⟩, ⟨267, true, (54251/500000)⟩, ⟨79, true, (99699/1000000)⟩, ⟨46, true, (34921/200000)⟩, ⟨789, true, (17499/125000)⟩, ⟨479, true, (139269/1000000)⟩, ⟨137, true, (1497/10000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 17, [32, 15, 118, 29, 31, 114, 99], ⟨568, true, (16553/100000)⟩⟩, ⟨.polynomial 19, [119, 28, 66, 115, 31, 16, 100], ⟨689, true, (35039/200000)⟩⟩, ⟨.polynomial 20, [21, 19, 110, 117, 25, 116, 92], ⟨136, true, (3867/25000)⟩⟩, ⟨.polynomial 79, [67, 120, 27, 117, 113, 49, 63], ⟨268, true, (105279/1000000)⟩⟩, ⟨.polynomial 22, [108, 25, 105, 29, 68, 111, 89], ⟨478, true, (160559/1000000)⟩⟩, ⟨.polynomial 94, [34, 58, 110, 13, 16, 109, 95], ⟨157, true, (94883/1000000)⟩⟩, ⟨.polynomial 28, [121, 124, 129, 2, 130, 109, 105], ⟨168, true, (148643/1000000)⟩⟩, ⟨.polynomial 29, [43, 108, 130, 29, 16, 2, 67], ⟨78, true, (42461/250000)⟩⟩]
def state48 : List Endpoint := [⟨78, true, (42461/250000)⟩, ⟨168, true, (148643/1000000)⟩, ⟨157, true, (94883/1000000)⟩, ⟨478, true, (160559/1000000)⟩, ⟨268, true, (105279/1000000)⟩, ⟨136, true, (3867/25000)⟩, ⟨689, true, (35039/200000)⟩, ⟨568, true, (16553/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨78, true, (42461/250000)⟩, ⟨168, true, (148643/1000000)⟩, ⟨157, true, (94883/1000000)⟩, ⟨478, true, (160559/1000000)⟩, ⟨268, true, (105279/1000000)⟩, ⟨136, true, (3867/25000)⟩, ⟨689, true, (35039/200000)⟩, ⟨568, true, (16553/100000)⟩, ⟨36, true, (127749/1000000)⟩, ⟨269, true, (77181/500000)⟩, ⟨267, true, (54251/500000)⟩, ⟨79, true, (99699/1000000)⟩, ⟨46, true, (34921/200000)⟩, ⟨789, true, (17499/125000)⟩, ⟨479, true, (139269/1000000)⟩, ⟨137, true, (1497/10000)⟩, ⟨127, true, (1263/8000)⟩, ⟨13, true, (54303/500000)⟩, ⟨589, true, (71733/500000)⟩, ⟨489, true, (147723/1000000)⟩, ⟨145, true, (6697/50000)⟩, ⟨346, true, (59717/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨239, true, (34411/250000)⟩, ⟨169, true, (32657/100000)⟩, ⟨378, true, (65213/200000)⟩, ⟨146, false, (287893/500000)⟩, ⟨245, true, (183441/500000)⟩, ⟨45, true, (329379/1000000)⟩, ⟨67, true, (131791/1000000)⟩, ⟨37, true, (9651/50000)⟩, ⟨578, true, (191821/1000000)⟩, ⟨27, true, (171409/1000000)⟩, ⟨26, true, (41713/250000)⟩, ⟨126, true, (3204/15625)⟩, ⟨456, false, (358631/1000000)⟩, ⟨368, true, (129941/1000000)⟩, ⟨69, false, (606717/1000000)⟩, ⟨457, true, (143379/1000000)⟩, ⟨469, true, (120303/500000)⟩, ⟨467, true, (38563/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 26, 27, 30, 36, 37, 41, 47, 48, 49, 51, 53, 54, 55, 56, 59, 60, 63, 65, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [33, 12, 77], ⟨24, true, (434457/1000000)⟩⟩, ⟨.polynomial 80, [34, 82, 5], ⟨28, true, (365131/1000000)⟩⟩, ⟨.polynomial 32, [10, 83, 38], ⟨38, true, (35069/100000)⟩⟩, ⟨.polynomial 33, [33, 14, 73], ⟨39, true, (385719/1000000)⟩⟩, ⟨.polynomial 34, [89, 15, 18], ⟨49, true, (5187/15625)⟩⟩, ⟨.polynomial 81, [34, 16, 68], ⟨69, true, (32449/100000)⟩⟩, ⟨.polynomial 36, [6, 17, 19], ⟨89, true, (81907/200000)⟩⟩, ⟨.polynomial 95, [84, 17, 47], ⟨247, true, (177877/500000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (177877/500000)⟩, ⟨89, true, (81907/200000)⟩, ⟨69, true, (32449/100000)⟩, ⟨49, true, (5187/15625)⟩, ⟨39, true, (385719/1000000)⟩, ⟨38, true, (35069/100000)⟩, ⟨28, true, (365131/1000000)⟩, ⟨24, true, (434457/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 38, [29, 80, 48], ⟨347, true, (183343/500000)⟩⟩, ⟨.polynomial 39, [30, 80, 48], ⟨349, true, (5663/12500)⟩⟩, ⟨.polynomial 42, [77, 13, 74], ⟨148, true, (346559/1000000)⟩⟩, ⟨.polynomial 43, [13, 42, 75], ⟨158, true, (47463/125000)⟩⟩, ⟨.polynomial 46, [3, 63], ⟨357, true, (25109/125000)⟩⟩, ⟨.polynomial 83, [37, 39], ⟨149, true, (142763/1000000)⟩⟩, ⟨.polynomial 89, [54, 49], ⟨567, true, (6261/62500)⟩⟩, ⟨.polynomial 48, [37], ⟨123, true, (27207/250000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (27207/250000)⟩, ⟨567, true, (6261/62500)⟩, ⟨149, true, (142763/1000000)⟩, ⟨357, true, (25109/125000)⟩, ⟨158, true, (47463/125000)⟩, ⟨148, true, (346559/1000000)⟩, ⟨349, true, (5663/12500)⟩, ⟨347, true, (183343/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 49, [36], ⟨134, false, (43303/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 21, 98, 50, 45, 44, 86], ⟨456, true, (45493/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 22, 99, 51, 104, 96, 7], ⟨146, true, (367107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 23, 100, 52, 104, 11, 22], ⟨467, true, (156091/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 24, 101, 53, 103, 36, 84], ⟨167, true, (5183/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [80, 8, 105, 51, 79, 71], ⟨378, false, (93853/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [80, 58, 103, 30, 17, 12, 41], ⟨469, true, (121783/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [80, 61, 107, 108, 104, 89, 30], ⟨678, true, (25887/250000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (25887/250000)⟩, ⟨469, true, (121783/500000)⟩, ⟨378, false, (93853/200000)⟩, ⟨167, true, (5183/50000)⟩, ⟨467, true, (156091/1000000)⟩, ⟨146, true, (367107/1000000)⟩, ⟨456, true, (45493/250000)⟩, ⟨134, false, (43303/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [65, 9, 53, 108, 106, 89, 48], ⟨179, true, (130183/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 88, 36, 54, 53, 7, 93], ⟨457, true, (143853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [80, 7, 60, 103, 86, 82, 108], ⟨69, false, (606413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [81, 8, 61, 104, 49, 101], ⟨346, true, (119579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [82, 9, 62, 105, 80, 74], ⟨169, false, (95689/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [71, 9, 39, 106, 116, 115, 112], ⟨16, true, (127559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [72, 10, 40, 107, 109, 103, 55], ⟨368, true, (130117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 36, 3, 82, 74], ⟨456, false, (179177/500000)⟩⟩]
def state52 : List Endpoint := [⟨456, false, (179177/500000)⟩, ⟨368, true, (130117/1000000)⟩, ⟨16, true, (127559/1000000)⟩, ⟨169, false, (95689/200000)⟩, ⟨346, true, (119579/1000000)⟩, ⟨69, false, (606413/1000000)⟩, ⟨457, true, (143853/1000000)⟩, ⟨179, true, (130183/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 99, 47, 23, 15], ⟨347, false, (1948/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 13, 105, 5, 17, 111, 49], ⟨126, true, (205539/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 10, 3, 106, 122, 66, 32], ⟨26, true, (5271/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [61, 14, 15, 102, 109, 40], ⟨137, true, (5997/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [83, 100, 39, 103, 35, 123, 34], ⟨27, true, (43209/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 100, 12, 16, 21, 117, 60], ⟨237, true, (105749/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 101, 13, 17, 26, 45, 56], ⟨578, true, (195389/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [84, 52, 14, 103, 56, 36, 35], ⟨37, true, (12109/62500)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (12109/62500)⟩, ⟨578, true, (195389/1000000)⟩, ⟨237, true, (105749/1000000)⟩, ⟨27, true, (43209/250000)⟩, ⟨137, true, (5997/40000)⟩, ⟨26, true, (5271/31250)⟩, ⟨126, true, (205539/1000000)⟩, ⟨347, false, (1948/3125)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨37, true, (12109/62500)⟩, ⟨578, true, (195389/1000000)⟩, ⟨237, true, (105749/1000000)⟩, ⟨27, true, (43209/250000)⟩, ⟨137, true, (5997/40000)⟩, ⟨26, true, (5271/31250)⟩, ⟨126, true, (205539/1000000)⟩, ⟨456, false, (179177/500000)⟩, ⟨368, true, (130117/1000000)⟩, ⟨16, true, (127559/1000000)⟩, ⟨346, true, (119579/1000000)⟩, ⟨69, false, (606413/1000000)⟩, ⟨457, true, (143853/1000000)⟩, ⟨179, true, (130183/1000000)⟩, ⟨678, true, (25887/250000)⟩, ⟨469, true, (121783/500000)⟩, ⟨167, true, (5183/50000)⟩, ⟨467, true, (156091/1000000)⟩, ⟨456, true, (45493/250000)⟩, ⟨134, false, (43303/50000)⟩, ⟨123, true, (27207/250000)⟩, ⟨567, true, (6261/62500)⟩, ⟨149, true, (142763/1000000)⟩, ⟨148, true, (346559/1000000)⟩, ⟨89, true, (81907/200000)⟩, ⟨69, true, (32449/100000)⟩, ⟨78, true, (42461/250000)⟩, ⟨168, true, (148643/1000000)⟩, ⟨157, true, (94883/1000000)⟩, ⟨268, true, (105279/1000000)⟩, ⟨136, true, (3867/25000)⟩, ⟨689, true, (35039/200000)⟩, ⟨36, true, (127749/1000000)⟩, ⟨269, true, (77181/500000)⟩, ⟨79, true, (99699/1000000)⟩, ⟨46, true, (34921/200000)⟩, ⟨789, true, (17499/125000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 29, 33, 34, 40, 41, 42, 44, 45, 46, 48, 49, 51, 52, 53, 57, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [43, 36, 13, 62, 9, 79, 25], ⟨67, true, (26437/200000)⟩⟩, ⟨.polynomial 50, [6, 36, 76], ⟨24, true, (436277/1000000)⟩⟩, ⟨.polynomial 90, [7, 81, 31], ⟨28, true, (366951/1000000)⟩⟩, ⟨.polynomial 84, [35, 38, 13], ⟨34, true, (421933/1000000)⟩⟩, ⟨.polynomial 51, [60, 83, 12], ⟨36, false, (322937/1000000)⟩⟩, ⟨.polynomial 52, [5, 39, 73], ⟨39, true, (386443/1000000)⟩⟩, ⟨.polynomial 53, [89, 88, 18], ⟨45, true, (329853/1000000)⟩⟩, ⟨.polynomial 54, [89, 6, 28], ⟨56, true, (325361/1000000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (325361/1000000)⟩, ⟨45, true, (329853/1000000)⟩, ⟨39, true, (386443/1000000)⟩, ⟨36, false, (322937/1000000)⟩, ⟨34, true, (421933/1000000)⟩, ⟨28, true, (366951/1000000)⟩, ⟨24, true, (436277/1000000)⟩, ⟨67, true, (26437/200000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 55, [90, 34, 9], ⟨58, true, (458233/1000000)⟩⟩, ⟨.polynomial 56, [8, 43, 70], ⟨69, true, (81221/250000)⟩⟩, ⟨.polynomial 57, [85, 83, 28], ⟨245, true, (91993/250000)⟩⟩, ⟨.polynomial 58, [63, 86, 17], ⟨146, false, (575303/1000000)⟩⟩, ⟨.polynomial 59, [87, 45, 27], ⟨249, true, (30683/62500)⟩⟩, ⟨.polynomial 60, [23, 83, 30], ⟨347, true, (36867/100000)⟩⟩, ⟨.polynomial 61, [24, 83, 29], ⟨349, true, (91229/200000)⟩⟩, ⟨.polynomial 62, [45, 23, 42], ⟨138, true, (2709/6250)⟩⟩]
def state55 : List Endpoint := [⟨138, true, (2709/6250)⟩, ⟨349, true, (91229/200000)⟩, ⟨347, true, (36867/100000)⟩, ⟨249, true, (30683/62500)⟩, ⟨146, false, (575303/1000000)⟩, ⟨245, true, (91993/250000)⟩, ⟨69, true, (81221/250000)⟩, ⟨58, true, (458233/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 63, [20, 84, 29], ⟨139, true, (93277/250000)⟩⟩, ⟨.polynomial 64, [87, 25, 31], ⟨378, true, (65333/200000)⟩⟩, ⟨.polynomial 65, [26, 87, 49], ⟨389, true, (49789/125000)⟩⟩, ⟨.polynomial 67, [47, 20, 81], ⟨158, true, (47909/125000)⟩⟩, ⟨.polynomial 68, [36, 33, 81], ⟨169, true, (326843/1000000)⟩⟩, ⟨.polynomial 85, [107, 90, 15, 99, 16], ⟨239, true, (13807/100000)⟩⟩, ⟨.polynomial 9, [60, 45, 98, 93, 41], ⟨248, true, (118071/1000000)⟩⟩, ⟨.polynomial 87, [12, 45, 99, 89, 74], ⟨145, true, (134421/1000000)⟩⟩]
def state56 : List Endpoint := [⟨145, true, (134421/1000000)⟩, ⟨248, true, (118071/1000000)⟩, ⟨239, true, (13807/100000)⟩, ⟨169, true, (326843/1000000)⟩, ⟨158, true, (47909/125000)⟩, ⟨389, true, (49789/125000)⟩, ⟨378, true, (65333/200000)⟩, ⟨139, true, (93277/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 70, [91, 46, 90, 47, 65], ⟨489, true, (29743/200000)⟩⟩, ⟨.polynomial 71, [18, 88, 67, 91, 66], ⟨59, true, (132041/1000000)⟩⟩, ⟨.polynomial 91, [15, 89, 100, 92, 67], ⟨259, true, (10897/50000)⟩⟩, ⟨.polynomial 72, [94, 90, 93, 7, 68], ⟨589, true, (144749/1000000)⟩⟩, ⟨.polynomial 73, [104, 44, 34, 93, 16], ⟨127, true, (158273/1000000)⟩⟩, ⟨.polynomial 88, [101, 45, 59, 94, 17], ⟨137, true, (150051/1000000)⟩⟩, ⟨.polynomial 75, [16, 4, 98, 23, 15, 112, 87], ⟨479, true, (70007/500000)⟩⟩, ⟨.polynomial 76, [13, 5, 12, 113, 99, 22, 88], ⟨789, true, (7059/50000)⟩⟩]
def state57 : List Endpoint := [⟨789, true, (7059/50000)⟩, ⟨479, true, (70007/500000)⟩, ⟨137, true, (150051/1000000)⟩, ⟨127, true, (158273/1000000)⟩, ⟨589, true, (144749/1000000)⟩, ⟨259, true, (10897/50000)⟩, ⟨59, true, (132041/1000000)⟩, ⟨489, true, (29743/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 14, [104, 111, 55, 64, 103, 41, 79], ⟨46, true, (175899/1000000)⟩⟩, ⟨.polynomial 77, [96, 116, 55, 115, 99, 114, 74], ⟨79, true, (49959/500000)⟩⟩, ⟨.polynomial 92, [112, 60, 104, 31, 36, 113, 90], ⟨267, true, (109433/1000000)⟩⟩, ⟨.polynomial 93, [113, 59, 104, 32, 13, 114, 91], ⟨269, true, (1947/12500)⟩⟩, ⟨.polynomial 16, [105, 34, 26, 74, 30, 111, 87], ⟨36, true, (25689/200000)⟩⟩, ⟨.polynomial 17, [29, 14, 116, 26, 28, 112, 97], ⟨568, true, (20879/125000)⟩⟩, ⟨.polynomial 19, [117, 25, 62, 113, 28, 15, 98], ⟨689, true, (553/3125)⟩⟩, ⟨.polynomial 20, [18, 77, 108, 115, 22, 114, 90], ⟨136, true, (30957/200000)⟩⟩]
def state58 : List Endpoint := [⟨136, true, (30957/200000)⟩, ⟨689, true, (553/3125)⟩, ⟨568, true, (20879/125000)⟩, ⟨36, true, (25689/200000)⟩, ⟨269, true, (1947/12500)⟩, ⟨267, true, (109433/1000000)⟩, ⟨79, true, (49959/500000)⟩, ⟨46, true, (175899/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨136, true, (30957/200000)⟩, ⟨689, true, (553/3125)⟩, ⟨568, true, (20879/125000)⟩, ⟨36, true, (25689/200000)⟩, ⟨269, true, (1947/12500)⟩, ⟨267, true, (109433/1000000)⟩, ⟨79, true, (49959/500000)⟩, ⟨46, true, (175899/1000000)⟩, ⟨789, true, (7059/50000)⟩, ⟨479, true, (70007/500000)⟩, ⟨137, true, (150051/1000000)⟩, ⟨127, true, (158273/1000000)⟩, ⟨589, true, (144749/1000000)⟩, ⟨259, true, (10897/50000)⟩, ⟨489, true, (29743/200000)⟩, ⟨145, true, (134421/1000000)⟩, ⟨239, true, (13807/100000)⟩, ⟨169, true, (326843/1000000)⟩, ⟨389, true, (49789/125000)⟩, ⟨378, true, (65333/200000)⟩, ⟨138, true, (2709/6250)⟩, ⟨349, true, (91229/200000)⟩, ⟨347, true, (36867/100000)⟩, ⟨146, false, (575303/1000000)⟩, ⟨245, true, (91993/250000)⟩, ⟨45, true, (329853/1000000)⟩, ⟨34, true, (421933/1000000)⟩, ⟨67, true, (26437/200000)⟩, ⟨37, true, (12109/62500)⟩, ⟨578, true, (195389/1000000)⟩, ⟨27, true, (43209/250000)⟩, ⟨26, true, (5271/31250)⟩, ⟨126, true, (205539/1000000)⟩, ⟨456, false, (179177/500000)⟩, ⟨368, true, (130117/1000000)⟩, ⟨69, false, (606413/1000000)⟩, ⟨457, true, (143853/1000000)⟩, ⟨179, true, (130183/1000000)⟩, ⟨467, true, (156091/1000000)⟩, ⟨134, false, (43303/50000)⟩, ⟨123, true, (27207/250000)⟩, ⟨148, true, (346559/1000000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 26, 28, 29, 33, 36, 39, 40, 41, 43, 45, 46, 47, 48, 51, 52, 53, 57, 59, 60, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 79, [41, 83, 20, 80, 76, 32, 39], ⟨268, true, (105829/1000000)⟩⟩, ⟨.polynomial 22, [71, 19, 68, 22, 42, 74, 52], ⟨478, true, (40469/250000)⟩⟩, ⟨.polynomial 94, [26, 39, 73, 13, 15, 72, 58], ⟨157, true, (95173/1000000)⟩⟩, ⟨.polynomial 28, [84, 87, 92, 2, 93, 72, 68], ⟨168, true, (29773/200000)⟩⟩, ⟨.polynomial 29, [30, 71, 93, 23, 46, 2, 43], ⟨78, true, (85421/500000)⟩⟩, ⟨.polynomial 31, [36, 12, 85], ⟨24, true, (437571/1000000)⟩⟩, ⟨.polynomial 80, [37, 90, 5], ⟨28, true, (367501/1000000)⟩⟩, ⟨.polynomial 32, [10, 91, 41], ⟨38, true, (175781/500000)⟩⟩]
def state59 : List Endpoint := [⟨38, true, (175781/500000)⟩, ⟨28, true, (367501/1000000)⟩, ⟨24, true, (437571/1000000)⟩, ⟨78, true, (85421/500000)⟩, ⟨168, true, (29773/200000)⟩, ⟨157, true, (95173/1000000)⟩, ⟨478, true, (40469/250000)⟩, ⟨268, true, (105829/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 33, [36, 14, 81], ⟨39, true, (193331/500000)⟩⟩, ⟨.polynomial 34, [97, 15, 18], ⟨49, true, (83233/250000)⟩⟩, ⟨.polynomial 81, [37, 16, 76], ⟨69, true, (325103/1000000)⟩⟩, ⟨.polynomial 36, [6, 17, 19], ⟨89, true, (20597/50000)⟩⟩, ⟨.polynomial 95, [92, 17, 50], ⟨247, true, (89631/250000)⟩⟩, ⟨.polynomial 42, [83, 11, 80], ⟨148, true, (86969/250000)⟩⟩, ⟨.polynomial 43, [11, 43, 81], ⟨158, true, (191781/500000)⟩⟩, ⟨.polynomial 83, [32, 38], ⟨149, true, (35759/250000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (35759/250000)⟩, ⟨158, true, (191781/500000)⟩, ⟨148, true, (86969/250000)⟩, ⟨247, true, (89631/250000)⟩, ⟨89, true, (20597/50000)⟩, ⟨69, true, (325103/1000000)⟩, ⟨49, true, (83233/250000)⟩, ⟨39, true, (193331/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 89, [54, 49], ⟨567, true, (25353/250000)⟩⟩, ⟨.polynomial 49, [32], ⟨134, false, (865579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 17, 102, 49, 43, 42, 90], ⟨456, true, (182469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 18, 103, 50, 108, 100, 5], ⟨146, true, (367717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 19, 104, 51, 108, 7, 18], ⟨467, true, (39289/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [85, 20, 105, 52, 107, 32, 88], ⟨167, true, (4149/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [83, 56, 106, 25, 12, 43, 36], ⟨469, true, (24497/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [83, 59, 110, 111, 107, 92, 25], ⟨678, true, (103767/1000000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (103767/1000000)⟩, ⟨469, true, (24497/100000)⟩, ⟨167, true, (4149/40000)⟩, ⟨467, true, (39289/250000)⟩, ⟨146, true, (367717/1000000)⟩, ⟨456, true, (182469/1000000)⟩, ⟨134, false, (865579/1000000)⟩, ⟨567, true, (25353/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [68, 7, 51, 111, 109, 92, 41], ⟨179, true, (65113/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [83, 54, 20, 112, 86, 78], ⟨378, false, (469181/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [61, 92, 32, 53, 51, 7, 97], ⟨457, true, (28813/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [84, 7, 59, 107, 90, 86, 112], ⟨69, false, (121251/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [85, 8, 60, 108, 71, 105], ⟨346, true, (23931/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [86, 9, 61, 109, 84, 78], ⟨169, false, (47839/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [75, 9, 35, 110, 120, 119, 116], ⟨16, true, (7991/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [76, 10, 36, 111, 113, 107, 50], ⟨368, true, (130213/1000000)⟩⟩]
def state62 : List Endpoint := [⟨368, true, (130213/1000000)⟩, ⟨16, true, (7991/62500)⟩, ⟨169, false, (47839/100000)⟩, ⟨346, true, (23931/200000)⟩, ⟨69, false, (121251/200000)⟩, ⟨457, true, (28813/200000)⟩, ⟨378, false, (469181/1000000)⟩, ⟨179, true, (65113/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 32, 3, 86, 78], ⟨456, false, (179113/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 103, 43, 55, 15], ⟨347, false, (9727/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 13, 109, 5, 74, 115, 45], ⟨126, true, (205751/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 110, 126, 65, 28], ⟨26, true, (5299/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [59, 14, 15, 106, 113, 36], ⟨137, true, (150147/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [87, 104, 35, 107, 31, 127, 30], ⟨27, true, (173549/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 104, 13, 16, 78, 121, 54], ⟨237, true, (105849/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 105, 14, 17, 24, 41, 51], ⟨578, true, (4931/25000)⟩⟩]
def state63 : List Endpoint := [⟨578, true, (4931/25000)⟩, ⟨237, true, (105849/1000000)⟩, ⟨27, true, (173549/1000000)⟩, ⟨137, true, (150147/1000000)⟩, ⟨26, true, (5299/31250)⟩, ⟨126, true, (205751/1000000)⟩, ⟨347, false, (9727/15625)⟩, ⟨456, false, (179113/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨578, true, (4931/25000)⟩, ⟨237, true, (105849/1000000)⟩, ⟨27, true, (173549/1000000)⟩, ⟨137, true, (150147/1000000)⟩, ⟨26, true, (5299/31250)⟩, ⟨126, true, (205751/1000000)⟩, ⟨456, false, (179113/500000)⟩, ⟨368, true, (130213/1000000)⟩, ⟨16, true, (7991/62500)⟩, ⟨346, true, (23931/200000)⟩, ⟨69, false, (121251/200000)⟩, ⟨457, true, (28813/200000)⟩, ⟨179, true, (65113/500000)⟩, ⟨678, true, (103767/1000000)⟩, ⟨469, true, (24497/100000)⟩, ⟨167, true, (4149/40000)⟩, ⟨467, true, (39289/250000)⟩, ⟨456, true, (182469/1000000)⟩, ⟨134, false, (865579/1000000)⟩, ⟨567, true, (25353/250000)⟩, ⟨149, true, (35759/250000)⟩, ⟨148, true, (86969/250000)⟩, ⟨89, true, (20597/50000)⟩, ⟨69, true, (325103/1000000)⟩, ⟨39, true, (193331/500000)⟩, ⟨38, true, (175781/500000)⟩, ⟨78, true, (85421/500000)⟩, ⟨168, true, (29773/200000)⟩, ⟨157, true, (95173/1000000)⟩, ⟨268, true, (105829/1000000)⟩, ⟨136, true, (30957/200000)⟩, ⟨689, true, (553/3125)⟩, ⟨36, true, (25689/200000)⟩, ⟨269, true, (1947/12500)⟩, ⟨79, true, (49959/500000)⟩, ⟨46, true, (175899/1000000)⟩, ⟨789, true, (7059/50000)⟩, ⟨123, true, (27207/250000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 31, 32, 35, 36, 37, 39, 40, 41, 43, 44, 46, 47, 48, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [44, 36, 12, 63, 38, 25, 24], ⟨37, true, (194059/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [45, 37, 13, 64, 9, 81, 24], ⟨67, true, (132393/1000000)⟩⟩, ⟨.polynomial 50, [6, 37, 78], ⟨24, true, (438467/1000000)⟩⟩, ⟨.polynomial 90, [7, 83, 32], ⟨28, true, (368397/1000000)⟩⟩, ⟨.polynomial 84, [36, 39, 13], ⟨34, true, (423999/1000000)⟩⟩, ⟨.polynomial 51, [62, 85, 12], ⟨36, false, (322841/1000000)⟩⟩, ⟨.polynomial 52, [5, 40, 75], ⟨39, true, (386977/1000000)⟩⟩, ⟨.polynomial 53, [91, 90, 18], ⟨45, true, (66013/200000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (66013/200000)⟩, ⟨39, true, (386977/1000000)⟩, ⟨36, false, (322841/1000000)⟩, ⟨34, true, (423999/1000000)⟩, ⟨28, true, (368397/1000000)⟩, ⟨24, true, (438467/1000000)⟩, ⟨67, true, (132393/1000000)⟩, ⟨37, true, (194059/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 54, [91, 6, 27], ⟨56, true, (65361/200000)⟩⟩, ⟨.polynomial 55, [92, 35, 9], ⟨58, true, (230541/500000)⟩⟩, ⟨.polynomial 56, [8, 44, 72], ⟨69, true, (325311/1000000)⟩⟩, ⟨.polynomial 57, [87, 85, 28], ⟨245, true, (368469/1000000)⟩⟩, ⟨.polynomial 58, [65, 88, 17], ⟨146, false, (575091/1000000)⟩⟩, ⟨.polynomial 59, [89, 46, 27], ⟨249, true, (49373/100000)⟩⟩, ⟨.polynomial 60, [23, 85, 30], ⟨347, true, (369811/1000000)⟩⟩, ⟨.polynomial 61, [24, 85, 29], ⟨349, true, (3661/8000)⟩⟩]
def state65 : List Endpoint := [⟨349, true, (3661/8000)⟩, ⟨347, true, (369811/1000000)⟩, ⟨249, true, (49373/100000)⟩, ⟨146, false, (575091/1000000)⟩, ⟨245, true, (368469/1000000)⟩, ⟨69, true, (325311/1000000)⟩, ⟨58, true, (230541/500000)⟩, ⟨56, true, (65361/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 62, [46, 23, 43], ⟨138, true, (433863/1000000)⟩⟩, ⟨.polynomial 63, [20, 86, 29], ⟨139, true, (373373/1000000)⟩⟩, ⟨.polynomial 64, [89, 25, 31], ⟨378, true, (16349/50000)⟩⟩, ⟨.polynomial 65, [26, 89, 50], ⟨389, true, (400173/1000000)⟩⟩, ⟨.polynomial 67, [48, 20, 83], ⟨158, true, (385413/1000000)⟩⟩, ⟨.polynomial 68, [36, 33, 83], ⟨169, true, (326951/1000000)⟩⟩, ⟨.polynomial 85, [109, 92, 15, 101, 16], ⟨239, true, (27653/200000)⟩⟩, ⟨.polynomial 9, [62, 44, 100, 95, 41], ⟨248, true, (118303/1000000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (118303/1000000)⟩, ⟨239, true, (27653/200000)⟩, ⟨169, true, (326951/1000000)⟩, ⟨158, true, (385413/1000000)⟩, ⟨389, true, (400173/1000000)⟩, ⟨378, true, (16349/50000)⟩, ⟨139, true, (373373/1000000)⟩, ⟨138, true, (433863/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 87, [12, 44, 101, 91, 76], ⟨145, true, (67309/500000)⟩⟩, ⟨.polynomial 70, [93, 45, 92, 46, 67], ⟨489, true, (74599/500000)⟩⟩, ⟨.polynomial 71, [18, 90, 69, 93, 68], ⟨59, true, (26421/200000)⟩⟩, ⟨.polynomial 91, [15, 91, 102, 94, 69], ⟨259, true, (218091/1000000)⟩⟩, ⟨.polynomial 72, [96, 92, 95, 7, 70], ⟨589, true, (727/5000)⟩⟩, ⟨.polynomial 73, [106, 44, 34, 95, 16], ⟨127, true, (39611/250000)⟩⟩, ⟨.polynomial 88, [103, 45, 60, 96, 17], ⟨137, true, (75101/500000)⟩⟩, ⟨.polynomial 75, [16, 4, 100, 23, 15, 114, 89], ⟨479, true, (28079/200000)⟩⟩]
def state67 : List Endpoint := [⟨479, true, (28079/200000)⟩, ⟨137, true, (75101/500000)⟩, ⟨127, true, (39611/250000)⟩, ⟨589, true, (727/5000)⟩, ⟨259, true, (218091/1000000)⟩, ⟨59, true, (26421/200000)⟩, ⟨489, true, (74599/500000)⟩, ⟨145, true, (67309/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 76, [13, 5, 12, 115, 101, 22, 90], ⟨789, true, (35439/250000)⟩⟩, ⟨.polynomial 14, [106, 113, 54, 65, 105, 41, 81], ⟨46, true, (176537/1000000)⟩⟩, ⟨.polynomial 77, [98, 118, 54, 117, 101, 116, 76], ⟨79, true, (100001/1000000)⟩⟩, ⟨.polynomial 92, [114, 61, 106, 31, 36, 115, 92], ⟨267, true, (54933/500000)⟩⟩, ⟨.polynomial 93, [115, 58, 106, 32, 13, 116, 93], ⟨269, true, (156449/1000000)⟩⟩, ⟨.polynomial 16, [107, 34, 26, 76, 30, 113, 89], ⟨36, true, (128789/1000000)⟩⟩, ⟨.polynomial 17, [29, 14, 118, 26, 28, 114, 99], ⟨568, true, (1049/6250)⟩⟩, ⟨.polynomial 19, [119, 25, 61, 115, 28, 15, 100], ⟨689, true, (44461/250000)⟩⟩]
def state68 : List Endpoint := [⟨689, true, (44461/250000)⟩, ⟨568, true, (1049/6250)⟩, ⟨36, true, (128789/1000000)⟩, ⟨269, true, (156449/1000000)⟩, ⟨267, true, (54933/500000)⟩, ⟨79, true, (100001/1000000)⟩, ⟨46, true, (176537/1000000)⟩, ⟨789, true, (35439/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨689, true, (44461/250000)⟩, ⟨568, true, (1049/6250)⟩, ⟨36, true, (128789/1000000)⟩, ⟨269, true, (156449/1000000)⟩, ⟨267, true, (54933/500000)⟩, ⟨79, true, (100001/1000000)⟩, ⟨46, true, (176537/1000000)⟩, ⟨789, true, (35439/250000)⟩, ⟨479, true, (28079/200000)⟩, ⟨137, true, (75101/500000)⟩, ⟨127, true, (39611/250000)⟩, ⟨589, true, (727/5000)⟩, ⟨259, true, (218091/1000000)⟩, ⟨489, true, (74599/500000)⟩, ⟨145, true, (67309/500000)⟩, ⟨239, true, (27653/200000)⟩, ⟨169, true, (326951/1000000)⟩, ⟨389, true, (400173/1000000)⟩, ⟨378, true, (16349/50000)⟩, ⟨139, true, (373373/1000000)⟩, ⟨138, true, (433863/1000000)⟩, ⟨349, true, (3661/8000)⟩, ⟨347, true, (369811/1000000)⟩, ⟨146, false, (575091/1000000)⟩, ⟨245, true, (368469/1000000)⟩, ⟨45, true, (66013/200000)⟩, ⟨34, true, (423999/1000000)⟩, ⟨67, true, (132393/1000000)⟩, ⟨37, true, (194059/1000000)⟩, ⟨578, true, (4931/25000)⟩, ⟨27, true, (173549/1000000)⟩, ⟨26, true, (5299/31250)⟩, ⟨126, true, (205751/1000000)⟩, ⟨456, false, (179113/500000)⟩, ⟨368, true, (130213/1000000)⟩, ⟨69, false, (121251/200000)⟩, ⟨457, true, (28813/200000)⟩, ⟨179, true, (65113/500000)⟩, ⟨467, true, (39289/250000)⟩, ⟨134, false, (865579/1000000)⟩, ⟨148, true, (86969/250000)⟩, ⟨123, true, (27207/250000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨49, false, (796615727917/1000000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨29, false, (28461770047/50000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 32, 35, 38, 39, 40, 42, 44, 45, 46, 47, 50, 51, 52, 56, 58, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 20, [16, 43, 74, 81, 19, 80, 56], ⟨136, true, (154827/1000000)⟩⟩, ⟨.polynomial 79, [41, 84, 21, 81, 77, 33, 40], ⟨268, true, (53049/500000)⟩⟩, ⟨.polynomial 22, [72, 19, 69, 23, 42, 75, 53], ⟨478, true, (162503/1000000)⟩⟩, ⟨.polynomial 94, [27, 40, 74, 13, 15, 73, 59], ⟨157, true, (953/10000)⟩⟩, ⟨.polynomial 28, [85, 88, 93, 2, 94, 73, 69], ⟨168, true, (74487/500000)⟩⟩, ⟨.polynomial 29, [31, 72, 94, 23, 47, 2, 44], ⟨78, true, (171339/1000000)⟩⟩, ⟨.polynomial 31, [37, 12, 86], ⟨24, true, (87821/200000)⟩⟩, ⟨.polynomial 80, [38, 91, 5], ⟨28, true, (184333/500000)⟩⟩]
def state69 : List Endpoint := [⟨28, true, (184333/500000)⟩, ⟨24, true, (87821/200000)⟩, ⟨78, true, (171339/1000000)⟩, ⟨168, true, (74487/500000)⟩, ⟨157, true, (953/10000)⟩, ⟨478, true, (162503/1000000)⟩, ⟨268, true, (53049/500000)⟩, ⟨136, true, (154827/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 32, [10, 92, 42], ⟨38, true, (176001/500000)⟩⟩, ⟨.polynomial 33, [37, 14, 82], ⟨39, true, (19353/50000)⟩⟩, ⟨.polynomial 34, [98, 15, 18], ⟨49, true, (83349/250000)⟩⟩, ⟨.polynomial 81, [38, 16, 77], ⟨69, true, (162697/500000)⟩⟩, ⟨.polynomial 36, [6, 17, 19], ⟨89, true, (51637/125000)⟩⟩, ⟨.polynomial 95, [93, 17, 51], ⟨247, true, (180011/500000)⟩⟩, ⟨.polynomial 42, [84, 11, 81], ⟨148, true, (348503/1000000)⟩⟩, ⟨.polynomial 43, [11, 44, 82], ⟨158, true, (19277/50000)⟩⟩]
def state70 : List Endpoint := [⟨158, true, (19277/50000)⟩, ⟨148, true, (348503/1000000)⟩, ⟨247, true, (180011/500000)⟩, ⟨89, true, (51637/125000)⟩, ⟨69, true, (162697/500000)⟩, ⟨49, true, (83349/250000)⟩, ⟨39, true, (19353/50000)⟩, ⟨38, true, (176001/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 83, [32, 39], ⟨149, true, (143151/1000000)⟩⟩, ⟨.polynomial 89, [55, 50], ⟨567, true, (25531/250000)⟩⟩, ⟨.polynomial 49, [32], ⟨134, false, (432691/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 17, 103, 50, 44, 43, 91], ⟨456, true, (182703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 18, 104, 51, 109, 101, 5], ⟨146, true, (184007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 19, 105, 52, 109, 7, 18], ⟨467, true, (157699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [86, 20, 106, 53, 108, 32, 89], ⟨167, true, (103753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [84, 57, 107, 25, 12, 44, 36], ⟨469, true, (245651/1000000)⟩⟩]
def state71 : List Endpoint := [⟨469, true, (245651/1000000)⟩, ⟨167, true, (103753/1000000)⟩, ⟨467, true, (157699/1000000)⟩, ⟨146, true, (184007/500000)⟩, ⟨456, true, (182703/1000000)⟩, ⟨134, false, (432691/500000)⟩, ⟨567, true, (25531/250000)⟩, ⟨149, true, (143151/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [84, 60, 111, 112, 108, 93, 25], ⟨678, true, (25971/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [69, 7, 52, 112, 110, 93, 41], ⟨179, true, (130243/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [84, 55, 20, 113, 87, 79], ⟨378, false, (469133/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 93, 32, 54, 52, 7, 98], ⟨457, true, (72081/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [85, 7, 60, 108, 91, 87, 113], ⟨69, false, (606177/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [86, 8, 61, 109, 72, 106], ⟨346, true, (29923/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [87, 9, 62, 110, 85, 79], ⟨169, false, (239183/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [76, 9, 35, 111, 121, 120, 117], ⟨16, true, (63997/500000)⟩⟩]
def state72 : List Endpoint := [⟨16, true, (63997/500000)⟩, ⟨169, false, (239183/500000)⟩, ⟨346, true, (29923/250000)⟩, ⟨69, false, (606177/1000000)⟩, ⟨457, true, (72081/500000)⟩, ⟨378, false, (469133/1000000)⟩, ⟨179, true, (130243/1000000)⟩, ⟨678, true, (25971/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [77, 10, 36, 112, 114, 108, 50], ⟨368, true, (130263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 32, 3, 87, 79], ⟨456, false, (358173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 104, 43, 56, 15], ⟨347, false, (31109/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 13, 110, 5, 76, 116, 45], ⟨126, true, (205841/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 111, 127, 66, 28], ⟨26, true, (170013/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [60, 14, 15, 107, 114, 36], ⟨137, true, (150243/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [61, 15, 16, 108, 84, 4], ⟨457, false, (17453/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [89, 106, 36, 109, 32, 129, 31], ⟨27, true, (173901/1000000)⟩⟩]
def state73 : List Endpoint := [⟨27, true, (173901/1000000)⟩, ⟨457, false, (17453/62500)⟩, ⟨137, true, (150243/1000000)⟩, ⟨26, true, (170013/1000000)⟩, ⟨126, true, (205841/1000000)⟩, ⟨347, false, (31109/50000)⟩, ⟨456, false, (358173/1000000)⟩, ⟨368, true, (130263/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨27, true, (173901/1000000)⟩, ⟨457, false, (17453/62500)⟩, ⟨137, true, (150243/1000000)⟩, ⟨26, true, (170013/1000000)⟩, ⟨126, true, (205841/1000000)⟩, ⟨456, false, (358173/1000000)⟩, ⟨368, true, (130263/1000000)⟩, ⟨16, true, (63997/500000)⟩, ⟨169, false, (239183/500000)⟩, ⟨346, true, (29923/250000)⟩, ⟨69, false, (606177/1000000)⟩, ⟨457, true, (72081/500000)⟩, ⟨179, true, (130243/1000000)⟩, ⟨678, true, (25971/250000)⟩, ⟨469, true, (245651/1000000)⟩, ⟨167, true, (103753/1000000)⟩, ⟨467, true, (157699/1000000)⟩, ⟨456, true, (182703/1000000)⟩, ⟨134, false, (432691/500000)⟩, ⟨567, true, (25531/250000)⟩, ⟨149, true, (143151/1000000)⟩, ⟨158, true, (19277/50000)⟩, ⟨148, true, (348503/1000000)⟩, ⟨89, true, (51637/125000)⟩, ⟨69, true, (162697/500000)⟩, ⟨39, true, (19353/50000)⟩, ⟨38, true, (176001/500000)⟩, ⟨78, true, (171339/1000000)⟩, ⟨168, true, (74487/500000)⟩, ⟨157, true, (953/10000)⟩, ⟨268, true, (53049/500000)⟩, ⟨136, true, (154827/1000000)⟩, ⟨689, true, (44461/250000)⟩, ⟨568, true, (1049/6250)⟩, ⟨36, true, (128789/1000000)⟩, ⟨269, true, (156449/1000000)⟩, ⟨79, true, (100001/1000000)⟩, ⟨46, true, (176537/1000000)⟩, ⟨789, true, (35439/250000)⟩, ⟨589, true, (727/5000)⟩, ⟨239, true, (27653/200000)⟩, ⟨123, true, (27207/250000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (174561676403/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 55, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 64, 12, 15, 41, 81, 40], ⟨237, true, (52947/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 65, 13, 16, 22, 34, 40], ⟨578, true, (39639/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [50, 40, 14, 67, 44, 28, 27], ⟨37, true, (38841/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [51, 41, 15, 68, 10, 85, 27], ⟨67, true, (33123/250000)⟩⟩, ⟨.polynomial 50, [7, 41, 82], ⟨24, true, (8791/20000)⟩⟩, ⟨.polynomial 90, [8, 87, 35], ⟨28, true, (369111/1000000)⟩⟩, ⟨.polynomial 84, [40, 43, 15], ⟨34, true, (212509/500000)⟩⟩, ⟨.polynomial 51, [67, 89, 13], ⟨36, false, (322791/1000000)⟩⟩]
def state74 : List Endpoint := [⟨36, false, (322791/1000000)⟩, ⟨34, true, (212509/500000)⟩, ⟨28, true, (369111/1000000)⟩, ⟨24, true, (8791/20000)⟩, ⟨67, true, (33123/250000)⟩, ⟨37, true, (38841/200000)⟩, ⟨578, true, (39639/200000)⟩, ⟨237, true, (52947/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 52, [5, 44, 79], ⟨39, true, (193603/500000)⟩⟩, ⟨.polynomial 53, [95, 94, 20], ⟨45, true, (165081/500000)⟩⟩, ⟨.polynomial 54, [95, 6, 29], ⟨56, true, (5119/15625)⟩⟩, ⟨.polynomial 55, [96, 38, 9], ⟨58, true, (231267/500000)⟩⟩, ⟨.polynomial 56, [8, 48, 76], ⟨69, true, (325493/1000000)⟩⟩, ⟨.polynomial 57, [91, 89, 30], ⟨245, true, (368703/1000000)⟩⟩, ⟨.polynomial 58, [71, 92, 18], ⟨146, false, (575001/1000000)⟩⟩, ⟨.polynomial 59, [93, 50, 29], ⟨249, true, (4951/10000)⟩⟩]
def state75 : List Endpoint := [⟨249, true, (4951/10000)⟩, ⟨146, false, (575001/1000000)⟩, ⟨245, true, (368703/1000000)⟩, ⟨69, true, (325493/1000000)⟩, ⟨58, true, (231267/500000)⟩, ⟨56, true, (5119/15625)⟩, ⟨45, true, (165081/500000)⟩, ⟨39, true, (193603/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 60, [25, 89, 32], ⟨347, true, (370391/1000000)⟩⟩, ⟨.polynomial 61, [26, 89, 31], ⟨349, true, (458343/1000000)⟩⟩, ⟨.polynomial 62, [49, 24, 46], ⟨138, true, (27129/62500)⟩⟩, ⟨.polynomial 63, [21, 90, 31], ⟨139, true, (186743/500000)⟩⟩, ⟨.polynomial 64, [93, 26, 33], ⟨378, true, (327147/1000000)⟩⟩, ⟨.polynomial 65, [27, 93, 53], ⟨389, true, (401107/1000000)⟩⟩, ⟨.polynomial 67, [51, 20, 87], ⟨158, true, (77299/200000)⟩⟩, ⟨.polynomial 68, [38, 35, 87], ⟨169, true, (81749/250000)⟩⟩]
def state76 : List Endpoint := [⟨169, true, (81749/250000)⟩, ⟨158, true, (77299/200000)⟩, ⟨389, true, (401107/1000000)⟩, ⟨378, true, (327147/1000000)⟩, ⟨139, true, (186743/500000)⟩, ⟨138, true, (27129/62500)⟩, ⟨349, true, (458343/1000000)⟩, ⟨347, true, (370391/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 85, [113, 96, 15, 105, 16], ⟨239, true, (138353/1000000)⟩⟩, ⟨.polynomial 9, [68, 47, 104, 99, 43], ⟨248, true, (14801/125000)⟩⟩, ⟨.polynomial 87, [12, 46, 105, 95, 82], ⟨145, true, (26941/200000)⟩⟩, ⟨.polynomial 70, [97, 47, 96, 49, 73], ⟨489, true, (9339/62500)⟩⟩, ⟨.polynomial 71, [18, 94, 75, 97, 74], ⟨59, true, (26427/200000)⟩⟩, ⟨.polynomial 91, [15, 95, 106, 98, 75], ⟨259, true, (109081/500000)⟩⟩, ⟨.polynomial 72, [100, 96, 99, 7, 76], ⟨589, true, (2277/15625)⟩⟩, ⟨.polynomial 73, [110, 46, 35, 99, 16], ⟨127, true, (158517/1000000)⟩⟩]
def state77 : List Endpoint := [⟨127, true, (158517/1000000)⟩, ⟨589, true, (2277/15625)⟩, ⟨259, true, (109081/500000)⟩, ⟨59, true, (26427/200000)⟩, ⟨489, true, (9339/62500)⟩, ⟨145, true, (26941/200000)⟩, ⟨248, true, (14801/125000)⟩, ⟨239, true, (138353/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 88, [107, 47, 63, 100, 17], ⟨137, true, (75133/500000)⟩⟩, ⟨.polynomial 75, [16, 4, 104, 23, 15, 118, 94], ⟨479, true, (140583/1000000)⟩⟩, ⟨.polynomial 76, [13, 5, 12, 119, 105, 22, 95], ⟨789, true, (4439/31250)⟩⟩, ⟨.polynomial 14, [110, 117, 57, 69, 109, 42, 87], ⟨46, true, (11053/62500)⟩⟩, ⟨.polynomial 77, [102, 122, 56, 121, 105, 120, 82], ⟨79, true, (25009/250000)⟩⟩, ⟨.polynomial 92, [118, 64, 110, 31, 36, 119, 97], ⟨267, true, (344/3125)⟩⟩, ⟨.polynomial 93, [119, 61, 110, 32, 13, 120, 98], ⟨269, true, (156783/1000000)⟩⟩, ⟨.polynomial 16, [111, 34, 26, 82, 30, 117, 95], ⟨36, true, (16119/125000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (16119/125000)⟩, ⟨269, true, (156783/1000000)⟩, ⟨267, true, (344/3125)⟩, ⟨79, true, (25009/250000)⟩, ⟨46, true, (11053/62500)⟩, ⟨789, true, (4439/31250)⟩, ⟨479, true, (140583/1000000)⟩, ⟨137, true, (75133/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨36, true, (16119/125000)⟩, ⟨269, true, (156783/1000000)⟩, ⟨267, true, (344/3125)⟩, ⟨79, true, (25009/250000)⟩, ⟨46, true, (11053/62500)⟩, ⟨789, true, (4439/31250)⟩, ⟨479, true, (140583/1000000)⟩, ⟨137, true, (75133/500000)⟩, ⟨127, true, (158517/1000000)⟩, ⟨589, true, (2277/15625)⟩, ⟨259, true, (109081/500000)⟩, ⟨489, true, (9339/62500)⟩, ⟨145, true, (26941/200000)⟩, ⟨248, true, (14801/125000)⟩, ⟨239, true, (138353/1000000)⟩, ⟨169, true, (81749/250000)⟩, ⟨389, true, (401107/1000000)⟩, ⟨378, true, (327147/1000000)⟩, ⟨139, true, (186743/500000)⟩, ⟨138, true, (27129/62500)⟩, ⟨349, true, (458343/1000000)⟩, ⟨347, true, (370391/1000000)⟩, ⟨249, true, (4951/10000)⟩, ⟨146, false, (575001/1000000)⟩, ⟨245, true, (368703/1000000)⟩, ⟨69, true, (325493/1000000)⟩, ⟨58, true, (231267/500000)⟩, ⟨56, true, (5119/15625)⟩, ⟨45, true, (165081/500000)⟩, ⟨34, true, (212509/500000)⟩, ⟨67, true, (33123/250000)⟩, ⟨37, true, (38841/200000)⟩, ⟨578, true, (39639/200000)⟩, ⟨27, true, (173901/1000000)⟩, ⟨457, false, (17453/62500)⟩, ⟨26, true, (170013/1000000)⟩, ⟨126, true, (205841/1000000)⟩, ⟨456, false, (358173/1000000)⟩, ⟨368, true, (130263/1000000)⟩, ⟨69, false, (606177/1000000)⟩, ⟨457, true, (72081/500000)⟩, ⟨179, true, (130243/1000000)⟩, ⟨467, true, (157699/1000000)⟩, ⟨134, false, (432691/500000)⟩, ⟨148, true, (348503/1000000)⟩, ⟨89, true, (51637/125000)⟩, ⟨123, true, (27207/250000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨149, false, (230969/500000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨129, false, (70200098023/125000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 37, 38, 40, 41, 43, 44, 45, 46, 50, 51, 52, 56, 58, 62, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 17, [27, 13, 86, 24, 26, 82, 68], ⟨568, true, (168257/1000000)⟩⟩, ⟨.polynomial 19, [87, 23, 46, 83, 26, 14, 69], ⟨689, true, (35653/200000)⟩⟩, ⟨.polynomial 20, [17, 50, 79, 85, 20, 84, 63], ⟨136, true, (30969/200000)⟩⟩, ⟨.polynomial 79, [47, 88, 22, 85, 82, 39, 46], ⟨268, true, (106221/1000000)⟩⟩, ⟨.polynomial 22, [77, 20, 74, 24, 48, 80, 60], ⟨478, true, (162811/1000000)⟩⟩, ⟨.polynomial 94, [29, 46, 79, 13, 15, 78, 66], ⟨157, true, (95357/1000000)⟩⟩, ⟨.polynomial 28, [89, 92, 97, 2, 98, 78, 74], ⟨168, true, (4657/31250)⟩⟩, ⟨.polynomial 29, [36, 77, 98, 24, 54, 2, 50], ⟨78, true, (8579/50000)⟩⟩]
def state79 : List Endpoint := [⟨78, true, (8579/50000)⟩, ⟨168, true, (4657/31250)⟩, ⟨157, true, (95357/1000000)⟩, ⟨478, true, (162811/1000000)⟩, ⟨268, true, (106221/1000000)⟩, ⟨136, true, (30969/200000)⟩, ⟨689, true, (35653/200000)⟩, ⟨568, true, (168257/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 31, [43, 12, 90], ⟨24, true, (439861/1000000)⟩⟩, ⟨.polynomial 80, [44, 95, 5], ⟨28, true, (184617/500000)⟩⟩, ⟨.polynomial 32, [10, 96, 48], ⟨38, true, (70443/200000)⟩⟩, ⟨.polynomial 33, [42, 14, 87], ⟨39, true, (387241/1000000)⟩⟩, ⟨.polynomial 34, [102, 15, 18], ⟨49, true, (333619/1000000)⟩⟩, ⟨.polynomial 81, [43, 16, 82], ⟨69, true, (40691/125000)⟩⟩, ⟨.polynomial 36, [6, 17, 19], ⟨89, true, (12927/31250)⟩⟩, ⟨.polynomial 95, [97, 17, 57], ⟨247, true, (360779/1000000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (360779/1000000)⟩, ⟨89, true, (12927/31250)⟩, ⟨69, true, (40691/125000)⟩, ⟨49, true, (333619/1000000)⟩, ⟨39, true, (387241/1000000)⟩, ⟨38, true, (70443/200000)⟩, ⟨28, true, (184617/500000)⟩, ⟨24, true, (439861/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 42, [89, 11, 86], ⟨148, true, (348811/1000000)⟩⟩, ⟨.polynomial 43, [11, 49, 87], ⟨158, true, (48319/125000)⟩⟩, ⟨.polynomial 83, [33, 41], ⟨149, true, (179/1250)⟩⟩, ⟨.polynomial 89, [61, 56], ⟨567, true, (20497/200000)⟩⟩, ⟨.polynomial 49, [32], ⟨134, false, (173059/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [88, 17, 107, 56, 49, 45, 96], ⟨456, true, (45703/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 18, 108, 57, 113, 105, 5], ⟨146, true, (368161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 19, 109, 58, 113, 7, 18], ⟨467, true, (15797/100000)⟩⟩]
def state81 : List Endpoint := [⟨467, true, (15797/100000)⟩, ⟨146, true, (368161/1000000)⟩, ⟨456, true, (45703/250000)⟩, ⟨134, false, (173059/200000)⟩, ⟨567, true, (20497/200000)⟩, ⟨149, true, (179/1250)⟩, ⟨158, true, (48319/125000)⟩, ⟨148, true, (348811/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 20, 110, 59, 112, 32, 94], ⟨167, true, (20753/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [90, 63, 111, 25, 12, 45, 36], ⟨469, true, (245977/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [90, 66, 115, 116, 112, 98, 25], ⟨678, true, (20789/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [76, 7, 57, 116, 114, 98, 42], ⟨179, true, (130251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [91, 60, 20, 117, 93, 86], ⟨378, false, (469109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [68, 98, 32, 59, 57, 7, 103], ⟨457, true, (72103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [92, 7, 66, 112, 78, 110], ⟨346, true, (11971/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [93, 8, 67, 113, 91, 85], ⟨169, false, (119589/250000)⟩⟩]
def state82 : List Endpoint := [⟨169, false, (119589/250000)⟩, ⟨346, true, (11971/100000)⟩, ⟨457, true, (72103/500000)⟩, ⟨378, false, (469109/1000000)⟩, ⟨179, true, (130251/1000000)⟩, ⟨678, true, (20789/200000)⟩, ⟨469, true, (245977/1000000)⟩, ⟨167, true, (20753/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨169, false, (119589/250000)⟩, ⟨346, true, (11971/100000)⟩, ⟨457, true, (72103/500000)⟩, ⟨378, false, (469109/1000000)⟩, ⟨179, true, (130251/1000000)⟩, ⟨678, true, (20789/200000)⟩, ⟨469, true, (245977/1000000)⟩, ⟨167, true, (20753/200000)⟩, ⟨467, true, (15797/100000)⟩, ⟨456, true, (45703/250000)⟩, ⟨134, false, (173059/200000)⟩, ⟨567, true, (20497/200000)⟩, ⟨149, true, (179/1250)⟩, ⟨158, true, (48319/125000)⟩, ⟨148, true, (348811/1000000)⟩, ⟨89, true, (12927/31250)⟩, ⟨69, true, (40691/125000)⟩, ⟨39, true, (387241/1000000)⟩, ⟨38, true, (70443/200000)⟩, ⟨28, true, (184617/500000)⟩, ⟨24, true, (439861/1000000)⟩, ⟨78, true, (8579/50000)⟩, ⟨168, true, (4657/31250)⟩, ⟨478, true, (162811/1000000)⟩, ⟨268, true, (106221/1000000)⟩, ⟨136, true, (30969/200000)⟩, ⟨689, true, (35653/200000)⟩, ⟨568, true, (168257/1000000)⟩, ⟨36, true, (16119/125000)⟩, ⟨269, true, (156783/1000000)⟩, ⟨267, true, (344/3125)⟩, ⟨79, true, (25009/250000)⟩, ⟨46, true, (11053/62500)⟩, ⟨789, true, (4439/31250)⟩, ⟨137, true, (75133/500000)⟩, ⟨127, true, (158517/1000000)⟩, ⟨589, true, (2277/15625)⟩, ⟨239, true, (138353/1000000)⟩, ⟨378, true, (327147/1000000)⟩, ⟨347, true, (370391/1000000)⟩, ⟨146, false, (575001/1000000)⟩, ⟨27, true, (173901/1000000)⟩, ⟨457, false, (17453/62500)⟩, ⟨123, true, (27207/250000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨148, false, (714758216563/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨345, false, (231297668887/500000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 46, 49, 53, 55, 65, 66, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [47, 8, 30, 77, 87, 86, 83], ⟨16, true, (64031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [48, 9, 31, 78, 80, 75, 39], ⟨368, true, (130289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [12, 70, 36, 41, 12], ⟨347, false, (622029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 11, 76, 4, 46, 81, 38], ⟨126, true, (5147/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 12, 77, 5, 59, 46], ⟨456, false, (89537/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [8, 10, 3, 78, 93, 46, 24], ⟨26, true, (21279/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [46, 13, 14, 74, 81, 31], ⟨137, true, (37571/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [58, 72, 30, 75, 27, 94, 26], ⟨27, true, (174073/1000000)⟩⟩]
def state83 : List Endpoint := [⟨27, true, (174073/1000000)⟩, ⟨137, true, (37571/250000)⟩, ⟨26, true, (21279/125000)⟩, ⟨456, false, (89537/250000)⟩, ⟨126, true, (5147/25000)⟩, ⟨347, false, (622029/1000000)⟩, ⟨368, true, (130289/1000000)⟩, ⟨16, true, (64031/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 72, 12, 15, 51, 88, 45], ⟨237, true, (21183/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 73, 13, 16, 22, 36, 45], ⟨578, true, (99341/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [60, 43, 14, 75, 54, 28, 27], ⟨37, true, (7771/40000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [61, 44, 15, 76, 10, 92, 27], ⟨67, true, (6627/50000)⟩⟩, ⟨.polynomial 50, [6, 44, 89], ⟨24, true, (5501/12500)⟩⟩, ⟨.polynomial 90, [7, 94, 37], ⟨28, true, (369453/1000000)⟩⟩, ⟨.polynomial 84, [42, 46, 15], ⟨34, true, (42551/100000)⟩⟩, ⟨.polynomial 52, [4, 46, 86], ⟨39, true, (387311/1000000)⟩⟩]
def state84 : List Endpoint := [⟨39, true, (387311/1000000)⟩, ⟨34, true, (42551/100000)⟩, ⟨28, true, (369453/1000000)⟩, ⟨24, true, (5501/12500)⟩, ⟨67, true, (6627/50000)⟩, ⟨37, true, (7771/40000)⟩, ⟨578, true, (99341/500000)⟩, ⟨237, true, (21183/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 53, [101, 100, 18], ⟨45, true, (165103/500000)⟩⟩, ⟨.polynomial 54, [101, 5, 28], ⟨56, true, (13121/40000)⟩⟩, ⟨.polynomial 55, [102, 39, 8], ⟨58, true, (231631/500000)⟩⟩, ⟨.polynomial 56, [7, 50, 83], ⟨69, true, (40697/125000)⟩⟩, ⟨.polynomial 57, [97, 96, 29], ⟨245, true, (92203/250000)⟩⟩, ⟨.polynomial 58, [78, 98, 17], ⟨146, false, (287481/500000)⟩⟩, ⟨.polynomial 59, [99, 51, 28], ⟨249, true, (6197/12500)⟩⟩, ⟨.polynomial 60, [24, 96, 31], ⟨347, true, (9267/25000)⟩⟩]
def state85 : List Endpoint := [⟨347, true, (9267/25000)⟩, ⟨249, true, (6197/12500)⟩, ⟨146, false, (287481/500000)⟩, ⟨245, true, (92203/250000)⟩, ⟨69, true, (40697/125000)⟩, ⟨58, true, (231631/500000)⟩, ⟨56, true, (13121/40000)⟩, ⟨45, true, (165103/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 61, [25, 96, 30], ⟨349, true, (458687/1000000)⟩⟩, ⟨.polynomial 62, [50, 23, 47], ⟨138, true, (217079/500000)⟩⟩, ⟨.polynomial 63, [19, 97, 30], ⟨139, true, (74707/200000)⟩⟩, ⟨.polynomial 64, [100, 25, 32], ⟨378, true, (163617/500000)⟩⟩, ⟨.polynomial 65, [26, 100, 54], ⟨389, true, (200777/500000)⟩⟩, ⟨.polynomial 68, [36, 33, 93], ⟨169, true, (40877/125000)⟩⟩, ⟨.polynomial 9, [75, 44, 108, 104, 40], ⟨248, true, (118459/1000000)⟩⟩, ⟨.polynomial 87, [10, 43, 109, 100, 87], ⟨145, true, (16843/125000)⟩⟩]
def state86 : List Endpoint := [⟨145, true, (16843/125000)⟩, ⟨248, true, (118459/1000000)⟩, ⟨169, true, (40877/125000)⟩, ⟨389, true, (200777/500000)⟩, ⟨378, true, (163617/500000)⟩, ⟨139, true, (74707/200000)⟩, ⟨138, true, (217079/500000)⟩, ⟨349, true, (458687/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨145, true, (16843/125000)⟩, ⟨248, true, (118459/1000000)⟩, ⟨169, true, (40877/125000)⟩, ⟨389, true, (200777/500000)⟩, ⟨378, true, (163617/500000)⟩, ⟨139, true, (74707/200000)⟩, ⟨138, true, (217079/500000)⟩, ⟨349, true, (458687/1000000)⟩, ⟨347, true, (9267/25000)⟩, ⟨249, true, (6197/12500)⟩, ⟨146, false, (287481/500000)⟩, ⟨245, true, (92203/250000)⟩, ⟨69, true, (40697/125000)⟩, ⟨58, true, (231631/500000)⟩, ⟨56, true, (13121/40000)⟩, ⟨45, true, (165103/500000)⟩, ⟨39, true, (387311/1000000)⟩, ⟨34, true, (42551/100000)⟩, ⟨28, true, (369453/1000000)⟩, ⟨24, true, (5501/12500)⟩, ⟨67, true, (6627/50000)⟩, ⟨37, true, (7771/40000)⟩, ⟨578, true, (99341/500000)⟩, ⟨237, true, (21183/200000)⟩, ⟨27, true, (174073/1000000)⟩, ⟨26, true, (21279/125000)⟩, ⟨456, false, (89537/250000)⟩, ⟨126, true, (5147/25000)⟩, ⟨368, true, (130289/1000000)⟩, ⟨16, true, (64031/500000)⟩, ⟨457, true, (72103/500000)⟩, ⟨167, true, (20753/200000)⟩, ⟨467, true, (15797/100000)⟩, ⟨134, false, (173059/200000)⟩, ⟨149, true, (179/1250)⟩, ⟨148, true, (348811/1000000)⟩, ⟨89, true, (12927/31250)⟩, ⟨78, true, (8579/50000)⟩, ⟨136, true, (30969/200000)⟩, ⟨36, true, (16119/125000)⟩, ⟨123, true, (27207/250000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (20921/200000)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (13721217581/20000000000)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨35, false, (869749/1000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 34, 39, 40, 42, 44, 46, 47, 53, 57, 60, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 70, [65, 34, 64, 35, 45], ⟨489, true, (37383/250000)⟩⟩, ⟨.polynomial 71, [16, 62, 47, 65, 46], ⟨59, true, (33037/250000)⟩⟩, ⟨.polynomial 73, [74, 33, 29, 65, 12], ⟨127, true, (158549/1000000)⟩⟩, ⟨.polynomial 88, [73, 34, 41, 66, 13], ⟨137, true, (75147/500000)⟩⟩, ⟨.polynomial 75, [12, 2, 70, 19, 11, 82, 60], ⟨479, true, (70337/500000)⟩⟩, ⟨.polynomial 76, [9, 3, 8, 83, 71, 18, 61], ⟨789, true, (142191/1000000)⟩⟩, ⟨.polynomial 14, [76, 81, 41, 45, 75, 35, 55], ⟨46, true, (88499/500000)⟩⟩, ⟨.polynomial 77, [68, 86, 41, 85, 71, 84, 52], ⟨79, true, (2001/20000)⟩⟩]
def state87 : List Endpoint := [⟨79, true, (2001/20000)⟩, ⟨46, true, (88499/500000)⟩, ⟨789, true, (142191/1000000)⟩, ⟨479, true, (70337/500000)⟩, ⟨137, true, (75147/500000)⟩, ⟨127, true, (158549/1000000)⟩, ⟨59, true, (33037/250000)⟩, ⟨489, true, (37383/250000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 92, [82, 45, 76, 26, 31, 83, 63], ⟨267, true, (110183/1000000)⟩⟩, ⟨.polynomial 16, [76, 28, 21, 51, 25, 80, 60], ⟨36, true, (12903/100000)⟩⟩, ⟨.polynomial 17, [24, 11, 85, 21, 23, 81, 68], ⟨568, true, (10529/62500)⟩⟩, ⟨.polynomial 19, [86, 20, 47, 82, 23, 12, 69], ⟨689, true, (178469/1000000)⟩⟩, ⟨.polynomial 20, [14, 54, 79, 84, 17, 83, 63], ⟨136, true, (38713/250000)⟩⟩, ⟨.polynomial 79, [48, 87, 19, 84, 82, 40, 46], ⟨268, true, (106279/1000000)⟩⟩, ⟨.polynomial 22, [77, 17, 74, 21, 49, 80, 62], ⟨478, true, (162959/1000000)⟩⟩, ⟨.polynomial 28, [87, 90, 95, 1, 96, 77, 73], ⟨168, true, (149047/1000000)⟩⟩]
def state88 : List Endpoint := [⟨168, true, (149047/1000000)⟩, ⟨478, true, (162959/1000000)⟩, ⟨268, true, (106279/1000000)⟩, ⟨136, true, (38713/250000)⟩, ⟨689, true, (178469/1000000)⟩, ⟨568, true, (10529/62500)⟩, ⟨36, true, (12903/100000)⟩, ⟨267, true, (110183/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 29, [33, 76, 96, 20, 57, 1, 49], ⟨78, true, (171697/1000000)⟩⟩, ⟨.polynomial 80, [42, 92, 3], ⟨28, true, (369511/1000000)⟩⟩, ⟨.polynomial 32, [8, 93, 46], ⟨38, true, (352319/1000000)⟩⟩, ⟨.polynomial 33, [40, 11, 85], ⟨39, true, (15493/40000)⟩⟩, ⟨.polynomial 34, [99, 12, 15], ⟨49, true, (83431/250000)⟩⟩, ⟨.polynomial 81, [41, 13, 80], ⟨69, true, (32559/100000)⟩⟩, ⟨.polynomial 95, [93, 13, 54], ⟨247, true, (361153/1000000)⟩⟩, ⟨.polynomial 42, [86, 8, 83], ⟨148, true, (348959/1000000)⟩⟩]
def state89 : List Endpoint := [⟨148, true, (348959/1000000)⟩, ⟨247, true, (361153/1000000)⟩, ⟨69, true, (32559/100000)⟩, ⟨49, true, (83431/250000)⟩, ⟨39, true, (15493/40000)⟩, ⟨38, true, (352319/1000000)⟩, ⟨28, true, (369511/1000000)⟩, ⟨78, true, (171697/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨148, true, (348959/1000000)⟩, ⟨247, true, (361153/1000000)⟩, ⟨69, true, (32559/100000)⟩, ⟨49, true, (83431/250000)⟩, ⟨39, true, (15493/40000)⟩, ⟨38, true, (352319/1000000)⟩, ⟨28, true, (369511/1000000)⟩, ⟨78, true, (171697/1000000)⟩, ⟨168, true, (149047/1000000)⟩, ⟨478, true, (162959/1000000)⟩, ⟨268, true, (106279/1000000)⟩, ⟨136, true, (38713/250000)⟩, ⟨689, true, (178469/1000000)⟩, ⟨568, true, (10529/62500)⟩, ⟨36, true, (12903/100000)⟩, ⟨267, true, (110183/1000000)⟩, ⟨79, true, (2001/20000)⟩, ⟨46, true, (88499/500000)⟩, ⟨789, true, (142191/1000000)⟩, ⟨137, true, (75147/500000)⟩, ⟨127, true, (158549/1000000)⟩, ⟨489, true, (37383/250000)⟩, ⟨145, true, (16843/125000)⟩, ⟨169, true, (40877/125000)⟩, ⟨378, true, (163617/500000)⟩, ⟨349, true, (458687/1000000)⟩, ⟨347, true, (9267/25000)⟩, ⟨67, true, (6627/50000)⟩, ⟨578, true, (99341/500000)⟩, ⟨27, true, (174073/1000000)⟩, ⟨26, true, (21279/125000)⟩, ⟨456, false, (89537/250000)⟩, ⟨126, true, (5147/25000)⟩, ⟨368, true, (130289/1000000)⟩, ⟨457, true, (72103/500000)⟩, ⟨467, true, (15797/100000)⟩, ⟨123, true, (27207/250000)⟩, ⟨13, true, (54303/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨56, false, (584187/1000000)⟩, ⟨247, false, (291979/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (134572277549/200000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (463138660519/1000000000000)⟩, ⟨249, false, (870951/1000000)⟩, ⟨124, false, (873841598749/1000000000000)⟩, ⟨58, false, (105610708997/125000000000)⟩, ⟨45, false, (319722764723/500000000000)⟩, ⟨38, false, (546053109373/1000000000000)⟩, ⟨28, false, (565981407243/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 28, 31, 32, 44, 46, 48, 49, 50, 51, 52, 54, 56, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 89, [35, 31], ⟨567, true, (20533/200000)⟩⟩, ⟨.polynomial 49, [23], ⟨134, false, (108157/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [52, 12, 67, 32, 72, 64, 2], ⟨146, true, (368233/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [53, 13, 68, 33, 72, 4, 12], ⟨467, true, (158103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [53, 37, 69, 18, 7, 29, 25], ⟨469, true, (246133/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [53, 39, 73, 74, 70, 59, 18], ⟨678, true, (4159/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [45, 5, 33, 74, 72, 59, 29], ⟨179, true, (65127/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [54, 35, 14, 75, 56, 51], ⟨378, false, (234549/500000)⟩⟩]
def state90 : List Endpoint := [⟨378, false, (234549/500000)⟩, ⟨179, true, (65127/500000)⟩, ⟨678, true, (4159/40000)⟩, ⟨469, true, (246133/1000000)⟩, ⟨467, true, (158103/1000000)⟩, ⟨146, true, (368233/1000000)⟩, ⟨134, false, (108157/125000)⟩, ⟨567, true, (20533/200000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 5, 40, 69, 46, 68], ⟨346, true, (119719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [49, 5, 24, 70, 80, 79, 76], ⟨16, true, (25619/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [50, 6, 25, 71, 73, 69, 34], ⟨368, true, (130303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [9, 66, 30, 37, 9], ⟨347, false, (310981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 8, 70, 3, 48, 74, 32], ⟨126, true, (205897/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [5, 7, 2, 71, 85, 42, 19], ⟨26, true, (170339/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [56, 32, 7, 66, 51, 19, 18], ⟨37, true, (194307/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [57, 33, 8, 67, 5, 80, 17], ⟨67, true, (132563/1000000)⟩⟩]
def state91 : List Endpoint := [⟨67, true, (132563/1000000)⟩, ⟨37, true, (194307/1000000)⟩, ⟨26, true, (170339/1000000)⟩, ⟨126, true, (205897/1000000)⟩, ⟨347, false, (310981/500000)⟩, ⟨368, true, (130303/1000000)⟩, ⟨16, true, (25619/200000)⟩, ⟨346, true, (119719/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨67, true, (132563/1000000)⟩, ⟨37, true, (194307/1000000)⟩, ⟨26, true, (170339/1000000)⟩, ⟨126, true, (205897/1000000)⟩, ⟨368, true, (130303/1000000)⟩, ⟨346, true, (119719/1000000)⟩, ⟨469, true, (246133/1000000)⟩, ⟨467, true, (158103/1000000)⟩, ⟨134, false, (108157/125000)⟩, ⟨148, true, (348959/1000000)⟩, ⟨168, true, (149047/1000000)⟩, ⟨136, true, (38713/250000)⟩, ⟨689, true, (178469/1000000)⟩, ⟨79, true, (2001/20000)⟩, ⟨46, true, (88499/500000)⟩, ⟨234, true, (27207/250000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (870951/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 5, 7, 11, 12, 14, 16, 24, 27, 28, 32, 33, 54, 57, 59, 61, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 87] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 50, [2, 14, 28], ⟨24, true, (440337/1000000)⟩⟩, ⟨.polynomial 52, [2, 14, 24], ⟨39, true, (387357/1000000)⟩⟩, ⟨.polynomial 56, [2, 15, 21], ⟨69, true, (325613/1000000)⟩⟩, ⟨.polynomial 60, [8, 28, 10], ⟨347, true, (185411/500000)⟩⟩, ⟨.polynomial 61, [9, 28, 10], ⟨349, true, (114713/250000)⟩⟩, ⟨.polynomial 62, [16, 9, 15], ⟨138, true, (217101/500000)⟩⟩, ⟨.polynomial 65, [10, 30, 18], ⟨389, true, (100443/250000)⟩⟩, ⟨.polynomial 16, [31, 6, 4, 22, 5, 35, 25], ⟨36, true, (129067/1000000)⟩⟩]
def state92 : List Endpoint := [⟨36, true, (129067/1000000)⟩, ⟨389, true, (100443/250000)⟩, ⟨138, true, (217101/500000)⟩, ⟨349, true, (114713/250000)⟩, ⟨347, true, (185411/500000)⟩, ⟨69, true, (325613/1000000)⟩, ⟨39, true, (387357/1000000)⟩, ⟨24, true, (440337/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 79, [17, 37, 2, 36, 34, 11, 16], ⟨268, true, (53153/500000)⟩⟩, ⟨.polynomial 22, [31, 2, 29, 4, 18, 32, 26], ⟨478, true, (16303/100000)⟩⟩, ⟨.polynomial 80, [12, 40, 1], ⟨28, true, (73929/200000)⟩⟩, ⟨.polynomial 32, [3, 41, 15], ⟨38, true, (35237/100000)⟩⟩, ⟨.polynomial 42, [34, 2, 32], ⟨148, true, (34903/100000)⟩⟩]
def state93 : List Endpoint := [⟨148, true, (34903/100000)⟩, ⟨38, true, (35237/100000)⟩, ⟨28, true, (73929/200000)⟩, ⟨478, true, (16303/100000)⟩, ⟨268, true, (53153/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-73929/200000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-35237/100000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-114713/250000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-34903/100000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-185411/500000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor23 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (73929/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((73929/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (35237/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((35237/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (114713/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((114713/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (34903/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((34903/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (185411/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((185411/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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

def terminalBox : Box := [((20999/125000),(142819/250000)), ((32949/250000),(142819/250000)), ((540167/1000000),(867691/1000000)), ((108199/200000),(867691/1000000)), ((108199/200000),(867691/1000000)), ((108199/200000),(873627/1000000)), ((446951/1000000),(760531/1000000)), ((126373/1000000),(455709/1000000)), ((131787/1000000),(69923/125000)), ((435383/1000000),(31197/40000)), ((742057/1000000),1), ((82541/500000),(520441/1000000)), ((32949/250000),(135727/250000)), ((742057/1000000),1)]

def box0 : Box := [((163917/1000000),(572291/1000000)), ((16361/125000),(572291/1000000)), ((536639/1000000),(868509/1000000)), ((33637/62500),(869749/1000000)), ((269031/500000),(869749/1000000)), ((269031/500000),(54653/62500)), ((437179/1000000),(763709/1000000)), ((7847/62500),(458197/1000000)), ((64517/500000),(562713/1000000)), ((430273/1000000),(780981/1000000)), ((732663/1000000),1), ((162479/1000000),(65247/125000)), ((16361/125000),(27251/50000)), ((732663/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(163917/1000000)⟩, ⟨1,1,true,(16361/125000)⟩, ⟨2,11,true,(162479/1000000)⟩, ⟨3,12,true,(16361/125000)⟩, ⟨4,2,false,(868509/1000000)⟩, ⟨5,12,false,(27251/50000)⟩, ⟨6,3,true,(33637/62500)⟩, ⟨7,11,false,(65247/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((163917/1000000),(572291/1000000)), ((16361/125000),(572291/1000000)), ((536639/1000000),(868509/1000000)), ((539081/1000000),(869749/1000000)), ((269031/500000),(869749/1000000)), ((269031/500000),(874131/1000000)), ((437179/1000000),(152519/200000)), ((126081/1000000),(91459/200000)), ((65473/500000),(22409/40000)), ((430273/1000000),(390279/500000)), ((732663/1000000),1), ((162479/1000000),(65247/125000)), ((16361/125000),(27251/50000)), ((732663/1000000),1)]
def cutGroup1 : List Cut := [⟨8,3,true,(539081/1000000)⟩, ⟨9,5,false,(874131/1000000)⟩, ⟨10,7,true,(126081/1000000)⟩, ⟨11,8,true,(65473/500000)⟩, ⟨12,8,false,(22409/40000)⟩, ⟨13,9,false,(390279/500000)⟩, ⟨14,7,false,(91459/200000)⟩, ⟨15,6,false,(152519/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((163917/1000000),(572291/1000000)), ((26197/200000),(572291/1000000)), ((269031/500000),(868509/1000000)), ((539081/1000000),(868509/1000000)), ((539081/1000000),(868509/1000000)), ((539081/1000000),(873919/1000000)), ((437179/1000000),(152519/200000)), ((126081/1000000),(91459/200000)), ((65473/500000),(22409/40000)), ((430273/1000000),(390279/500000)), ((732663/1000000),1), ((162479/1000000),(65247/125000)), ((26197/200000),(27251/50000)), ((732663/1000000),1)]
def cutGroup2 : List Cut := [⟨16,5,true,(539081/1000000)⟩, ⟨17,2,true,(269031/500000)⟩, ⟨17,4,false,(868509/1000000)⟩, ⟨18,5,false,(873919/1000000)⟩, ⟨19,12,true,(26197/200000)⟩, ⟨20,1,true,(26197/200000)⟩, ⟨21,3,false,(868509/1000000)⟩, ⟨21,4,true,(539081/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((20791/125000),(3573/6250)), ((131431/1000000),(3573/6250)), ((269031/500000),(868509/1000000)), ((539081/1000000),(868509/1000000)), ((539081/1000000),(868509/1000000)), ((539081/1000000),(873919/1000000)), ((110949/250000),(152519/200000)), ((126081/1000000),(91459/200000)), ((65473/500000),(22409/40000)), ((27077/62500),(390279/500000)), ((739049/1000000),1), ((162479/1000000),(65247/125000)), ((26197/200000),(27251/50000)), ((739049/1000000),1)]
def cutGroup3 : List Cut := [⟨22,1,false,(3573/6250)⟩, ⟨23,0,false,(3573/6250)⟩, ⟨24,6,true,(110949/250000)⟩, ⟨25,9,true,(27077/62500)⟩, ⟨26,10,true,(739049/1000000)⟩, ⟨26,13,true,(739049/1000000)⟩, ⟨0,0,true,(20791/125000)⟩, ⟨1,1,true,(131431/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((20791/125000),(3573/6250)), ((131431/1000000),(3573/6250)), ((269031/500000),(867977/1000000)), ((540167/1000000),(868509/1000000)), ((539081/1000000),(868509/1000000)), ((539081/1000000),(873827/1000000)), ((110949/250000),(152519/200000)), ((126081/1000000),(91459/200000)), ((65473/500000),(22409/40000)), ((27077/62500),(390279/500000)), ((739049/1000000),1), ((164087/1000000),(520891/1000000)), ((131431/1000000),(543787/1000000)), ((739049/1000000),1)]
def cutGroup4 : List Cut := [⟨2,11,true,(164087/1000000)⟩, ⟨3,12,true,(131431/1000000)⟩, ⟨4,2,false,(867977/1000000)⟩, ⟨5,12,false,(543787/1000000)⟩, ⟨6,3,true,(107907/200000)⟩, ⟨7,11,false,(520891/1000000)⟩, ⟨8,3,true,(540167/1000000)⟩, ⟨9,5,false,(873827/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((20791/125000),(3573/6250)), ((131431/1000000),(3573/6250)), ((539081/1000000),(867977/1000000)), ((540167/1000000),(868509/1000000)), ((539081/1000000),(868509/1000000)), ((540167/1000000),(873827/1000000)), ((110949/250000),(190301/250000)), ((25253/200000),(456141/1000000)), ((16431/125000),(559667/1000000)), ((27077/62500),(24379/31250)), ((739049/1000000),1), ((164087/1000000),(520891/1000000)), ((131431/1000000),(543787/1000000)), ((739049/1000000),1)]
def cutGroup5 : List Cut := [⟨10,7,true,(25253/200000)⟩, ⟨11,8,true,(16431/125000)⟩, ⟨12,8,false,(559667/1000000)⟩, ⟨13,9,false,(24379/31250)⟩, ⟨14,7,false,(456141/1000000)⟩, ⟨15,6,false,(190301/250000)⟩, ⟨16,5,true,(540167/1000000)⟩, ⟨17,2,true,(539081/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((20791/125000),(285709/500000)), ((65733/500000),(285709/500000)), ((539081/1000000),(867977/1000000)), ((540167/1000000),(867977/1000000)), ((540167/1000000),(867977/1000000)), ((540167/1000000),(174747/200000)), ((110949/250000),(190301/250000)), ((25253/200000),(456141/1000000)), ((16431/125000),(559667/1000000)), ((27077/62500),(24379/31250)), ((739049/1000000),1), ((164087/1000000),(520891/1000000)), ((65733/500000),(543787/1000000)), ((739049/1000000),1)]
def cutGroup6 : List Cut := [⟨17,4,false,(867977/1000000)⟩, ⟨18,5,false,(174747/200000)⟩, ⟨19,12,true,(65733/500000)⟩, ⟨20,1,true,(65733/500000)⟩, ⟨21,3,false,(867977/1000000)⟩, ⟨21,4,true,(540167/1000000)⟩, ⟨22,1,false,(285709/500000)⟩, ⟨23,0,false,(285709/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((20999/125000),(285709/500000)), ((2059/15625),(285709/500000)), ((539081/1000000),(867977/1000000)), ((540167/1000000),(867977/1000000)), ((540167/1000000),(867977/1000000)), ((540167/1000000),(174747/200000)), ((222741/500000),(190301/250000)), ((25253/200000),(456141/1000000)), ((16431/125000),(559667/1000000)), ((434391/1000000),(24379/31250)), ((37033/50000),1), ((82541/500000),(520891/1000000)), ((2059/15625),(543787/1000000)), ((37033/50000),1)]
def cutGroup7 : List Cut := [⟨24,6,true,(222741/500000)⟩, ⟨25,9,true,(434391/1000000)⟩, ⟨26,10,true,(37033/50000)⟩, ⟨26,13,true,(37033/50000)⟩, ⟨0,0,true,(20999/125000)⟩, ⟨1,1,true,(2059/15625)⟩, ⟨2,11,true,(82541/500000)⟩, ⟨3,12,true,(2059/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((20999/125000),(285709/500000)), ((2059/15625),(285709/500000)), ((539081/1000000),(867691/1000000)), ((108199/200000),(867977/1000000)), ((540167/1000000),(867977/1000000)), ((540167/1000000),(218419/250000)), ((222741/500000),(190301/250000)), ((126373/1000000),(456141/1000000)), ((131787/1000000),(559667/1000000)), ((434391/1000000),(24379/31250)), ((37033/50000),1), ((82541/500000),(520441/1000000)), ((2059/15625),(135727/250000)), ((37033/50000),1)]
def cutGroup8 : List Cut := [⟨4,2,false,(867691/1000000)⟩, ⟨5,12,false,(135727/250000)⟩, ⟨6,3,true,(135081/250000)⟩, ⟨7,11,false,(520441/1000000)⟩, ⟨8,3,true,(108199/200000)⟩, ⟨9,5,false,(218419/250000)⟩, ⟨10,7,true,(126373/1000000)⟩, ⟨11,8,true,(131787/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((20999/125000),(285709/500000)), ((2059/15625),(285709/500000)), ((540167/1000000),(867691/1000000)), ((108199/200000),(867977/1000000)), ((540167/1000000),(867691/1000000)), ((108199/200000),(873627/1000000)), ((222741/500000),(760531/1000000)), ((126373/1000000),(455709/1000000)), ((131787/1000000),(69923/125000)), ((434391/1000000),(31197/40000)), ((37033/50000),1), ((82541/500000),(520441/1000000)), ((2059/15625),(135727/250000)), ((37033/50000),1)]
def cutGroup9 : List Cut := [⟨12,8,false,(69923/125000)⟩, ⟨13,9,false,(31197/40000)⟩, ⟨14,7,false,(455709/1000000)⟩, ⟨15,6,false,(760531/1000000)⟩, ⟨16,5,true,(108199/200000)⟩, ⟨17,2,true,(540167/1000000)⟩, ⟨17,4,false,(867691/1000000)⟩, ⟨18,5,false,(873627/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((20999/125000),(142819/250000)), ((32949/250000),(142819/250000)), ((540167/1000000),(867691/1000000)), ((108199/200000),(867691/1000000)), ((108199/200000),(867691/1000000)), ((108199/200000),(873627/1000000)), ((446951/1000000),(760531/1000000)), ((126373/1000000),(455709/1000000)), ((131787/1000000),(69923/125000)), ((435383/1000000),(31197/40000)), ((37033/50000),1), ((82541/500000),(520441/1000000)), ((32949/250000),(135727/250000)), ((37033/50000),1)]
def cutGroup10 : List Cut := [⟨19,12,true,(32949/250000)⟩, ⟨20,1,true,(32949/250000)⟩, ⟨21,3,false,(867691/1000000)⟩, ⟨21,4,true,(108199/200000)⟩, ⟨22,1,false,(142819/250000)⟩, ⟨23,0,false,(142819/250000)⟩, ⟨24,6,true,(446951/1000000)⟩, ⟨25,9,true,(435383/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨26,10,true,(742057/1000000)⟩, ⟨26,13,true,(742057/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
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
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  exact coordinate_bounds p hbox hs hstate93


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((42626382851/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-91562007063/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-873375353/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((36419814827/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-8632587731/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((4714125719/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-8713166439/100000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((36929160503/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-7223853137/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb19 := (Bracket.fact (3,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((129365877399/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (165772793751/250000000000)⟩, ⟨158, false, (785181326883/1000000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨389, false, (672366011611/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨135, false, (867691/1000000)⟩, ⟨134, false, (54401285543/62500000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨245, false, (129365877399/200000000000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨14, false, (141127/200000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨39, false, (101641256783/125000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨34, false, (165694525553/200000000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1619804329/12500000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (132309/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨249, true, (71884668309/250000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (311580535197/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨34, true, (369475911501/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (165772793751/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((165772793751/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (785181326883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((785181326883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (91801/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((91801/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (44008759353/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((44008759353/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (672366011611/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((672366011611/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (341423788969/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((341423788969/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (57462039013/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((57462039013/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (867691/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((867691/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (54401285543/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((54401285543/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (22969252807/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((22969252807/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6949113173/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6949113173/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (217051/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((217051/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (3409549449/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((3409549449/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (129365877399/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((129365877399/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (83453298081/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((83453298081/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (195711924153/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((195711924153/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (141127/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((141127/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (126043048403/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((126043048403/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (101641256783/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((101641256783/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (108763322111/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((108763322111/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (867691/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((867691/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (165694525553/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((165694525553/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (4425862523/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((4425862523/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (28228807517/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((28228807517/50000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1619804329/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1619804329/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (132309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-132309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (70634122601/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-70634122601/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (71884668309/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-71884668309/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (311580535197/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-311580535197/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (16884565543/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-16884565543/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (369475911501/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-369475911501/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (3,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (1,[36, 239]), (-1,[39, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportPent (6,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (-1,[367, 28]), (1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 2 3 6 9
def clause : Clause := [[(-1,[236, 89]), (-1,[369, 28]), (1,[269, 38]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [94, 83, 92, 85, 26], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 1, [92, 82, 91, 85, 19], ⟨37, true, (26851/200000)⟩⟩, ⟨.polynomial 2, [98, 69, 96, 73, 28], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [97, 68, 95, 70, 29], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 4, [71, 66, 70, 67, 18], ⟨126, true, (941/6250)⟩⟩, ⟨.polynomial 5, [95, 59, 93, 62, 27], ⟨358, true, (13151/125000)⟩⟩, ⟨.polynomial 6, [3, 60, 75, 62, 12], ⟨234, true, (21793/200000)⟩⟩, ⟨.polynomial 7, [98, 46, 92, 61, 16], ⟨48, true, (148239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (148239/1000000)⟩, ⟨234, true, (21793/200000)⟩, ⟨358, true, (13151/125000)⟩, ⟨126, true, (941/6250)⟩, ⟨128, true, (9161/31250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (26851/200000)⟩, ⟨18, true, (125347/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 49, 74, 64, 21], ⟨346, true, (54387/500000)⟩⟩, ⟨.polynomial 9, [2, 48, 76, 63, 18], ⟨248, true, (109077/1000000)⟩⟩, ⟨.polynomial 10, [104, 66, 95, 7, 23], ⟨13, true, (2157/20000)⟩⟩, ⟨.polynomial 11, [78, 41, 7, 51, 14], ⟨127, true, (130379/1000000)⟩⟩, ⟨.polynomial 12, [68, 48, 63, 56, 20], ⟨149, true, (2321/20000)⟩⟩, ⟨.polynomial 13, [69, 43, 65, 53, 16], ⟨137, true, (128509/1000000)⟩⟩, ⟨.polynomial 14, [70, 89, 53, 103, 68, 93, 20], ⟨46, true, (145183/1000000)⟩⟩, ⟨.polynomial 15, [83, 90, 77, 7, 81, 95, 39], ⟨456, true, (60851/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (60851/500000)⟩, ⟨46, true, (145183/1000000)⟩, ⟨137, true, (128509/1000000)⟩, ⟨149, true, (2321/20000)⟩, ⟨127, true, (130379/1000000)⟩, ⟨13, true, (2157/20000)⟩, ⟨248, true, (109077/1000000)⟩, ⟨346, true, (54387/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 111, 90, 9, 103, 82, 28], ⟨36, true, (94787/1000000)⟩⟩, ⟨.polynomial 17, [99, 7, 92, 85, 97, 83, 43], ⟨568, true, (24741/200000)⟩⟩, ⟨.polynomial 18, [97, 8, 93, 85, 17, 84, 44], ⟨168, true, (25027/200000)⟩⟩, ⟨.polynomial 19, [94, 83, 91, 85, 93, 9, 45], ⟨689, true, (7529/62500)⟩⟩, ⟨.polynomial 20, [51, 13, 68, 87, 71, 86, 32], ⟨136, true, (139241/1000000)⟩⟩, ⟨.polynomial 21, [61, 66, 51, 74, 60, 67, 26], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 22, [83, 61, 80, 66, 82, 62, 35], ⟨578, true, (50437/500000)⟩⟩, ⟨.polynomial 23, [70, 10, 68, 63, 69, 62, 32], ⟨789, true, (96817/1000000)⟩⟩]
def state2 : List Endpoint := [⟨789, true, (96817/1000000)⟩, ⟨578, true, (50437/500000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨136, true, (139241/1000000)⟩, ⟨689, true, (7529/62500)⟩, ⟨168, true, (25027/200000)⟩, ⟨568, true, (24741/200000)⟩, ⟨36, true, (94787/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 54, 74, 63, 79, 5, 30], ⟨467, true, (5197/50000)⟩⟩, ⟨.polynomial 25, [16, 53, 73, 64, 78, 6, 31], ⟨469, true, (133569/1000000)⟩⟩, ⟨.polynomial 26, [19, 58, 93, 76, 23, 1, 35], ⟨267, true, (98459/1000000)⟩⟩, ⟨.polynomial 27, [94, 102, 112, 86, 121, 65, 53], ⟨168, true, (71839/500000)⟩⟩, ⟨.polynomial 28, [119, 58, 113, 75, 17, 6, 37], ⟨78, true, (142883/1000000)⟩⟩, ⟨.polynomial 29, [86, 58, 73, 75, 85, 63, 37], ⟨479, true, (102453/1000000)⟩⟩, ⟨.polynomial 30, [123, 15, 96], ⟨24, true, (331183/1000000)⟩⟩, ⟨.polynomial 31, [14, 106, 80], ⟨38, true, (280787/1000000)⟩⟩]
def state3 : List Endpoint := [⟨38, true, (280787/1000000)⟩, ⟨24, true, (331183/1000000)⟩, ⟨479, true, (102453/1000000)⟩, ⟨78, true, (142883/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (98459/1000000)⟩, ⟨469, true, (133569/1000000)⟩, ⟨467, true, (5197/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨38, true, (280787/1000000)⟩, ⟨24, true, (331183/1000000)⟩, ⟨479, true, (102453/1000000)⟩, ⟨78, true, (142883/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (98459/1000000)⟩, ⟨469, true, (133569/1000000)⟩, ⟨467, true, (5197/50000)⟩, ⟨789, true, (96817/1000000)⟩, ⟨578, true, (50437/500000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨136, true, (139241/1000000)⟩, ⟨689, true, (7529/62500)⟩, ⟨568, true, (24741/200000)⟩, ⟨36, true, (94787/1000000)⟩, ⟨456, true, (60851/500000)⟩, ⟨46, true, (145183/1000000)⟩, ⟨137, true, (128509/1000000)⟩, ⟨149, true, (2321/20000)⟩, ⟨127, true, (130379/1000000)⟩, ⟨13, true, (2157/20000)⟩, ⟨346, true, (54387/500000)⟩, ⟨234, true, (21793/200000)⟩, ⟨358, true, (13151/125000)⟩, ⟨126, true, (941/6250)⟩, ⟨37, true, (26851/200000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨158, false, (785181326883/1000000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨389, false, (672366011611/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨135, false, (867691/1000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨245, false, (129365877399/200000000000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨14, false, (141127/200000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨39, false, (101641256783/125000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1619804329/12500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (132309/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨34, true, (369475911501/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 62, 63, 65, 67, 68, 69, 70, 72, 74, 75, 76, 78, 80, 81, 82, 86, 88, 89, 91, 94, 95, 98, 99, 101, 102, 105, 106, 107, 108, 109, 110, 113, 116, 117, 118, 122, 123, 124, 125, 126, 128] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [25, 77, 63], ⟨39, true, (64051/200000)⟩⟩, ⟨.polynomial 33, [85, 78, 3], ⟨49, true, (288453/1000000)⟩⟩, ⟨.polynomial 34, [85, 5, 11], ⟨58, true, (336757/1000000)⟩⟩, ⟨.polynomial 35, [6, 80, 11], ⟨89, true, (3327/10000)⟩⟩, ⟨.polynomial 36, [77, 75, 19], ⟨245, true, (153851/500000)⟩⟩, ⟨.polynomial 37, [26, 71, 12], ⟨347, true, (152857/500000)⟩⟩, ⟨.polynomial 38, [27, 70, 12], ⟨349, true, (335343/1000000)⟩⟩, ⟨.polynomial 39, [18, 72, 11], ⟨138, true, (375919/1000000)⟩⟩]
def state4 : List Endpoint := [⟨138, true, (375919/1000000)⟩, ⟨349, true, (335343/1000000)⟩, ⟨347, true, (152857/500000)⟩, ⟨245, true, (153851/500000)⟩, ⟨89, true, (3327/10000)⟩, ⟨58, true, (336757/1000000)⟩, ⟨49, true, (288453/1000000)⟩, ⟨39, true, (64051/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [73, 72, 20], ⟨389, true, (9577/31250)⟩⟩, ⟨.polynomial 41, [68, 19, 61], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 42, [67, 19, 62], ⟨158, true, (143437/500000)⟩⟩, ⟨.polynomial 43, [96, 54], ⟨15, true, (107123/1000000)⟩⟩, ⟨.polynomial 44, [65, 48], ⟨269, true, (63691/500000)⟩⟩, ⟨.polynomial 45, [7, 48], ⟨357, true, (168431/1000000)⟩⟩, ⟨.polynomial 46, [4, 40], ⟨489, true, (105127/1000000)⟩⟩, ⟨.polynomial 47, [37], ⟨123, true, (21793/200000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (21793/200000)⟩, ⟨489, true, (105127/1000000)⟩, ⟨357, true, (168431/1000000)⟩, ⟨269, true, (63691/500000)⟩, ⟨15, true, (107123/1000000)⟩, ⟨158, true, (143437/500000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨389, true, (9577/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [78], ⟨134, false, (54401/62500)⟩⟩, ⟨.polynomial 48, [85], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [68, 91, 34, 108, 67, 61], ⟨56, false, (588943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [69, 92, 35, 109, 66, 60], ⟨69, false, (315907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 93, 36, 110, 20, 95, 87], ⟨368, true, (11831/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 91, 100, 111, 107, 16, 82], ⟨456, true, (31801/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [70, 92, 101, 112, 104, 41, 74], ⟨167, true, (99157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 2, 102, 37, 108, 91, 13], ⟨146, true, (22089/62500)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (22089/62500)⟩, ⟨167, true, (99157/1000000)⟩, ⟨456, true, (31801/200000)⟩, ⟨368, true, (11831/100000)⟩, ⟨69, false, (315907/500000)⟩, ⟨56, false, (588943/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (54401/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 3, 103, 38, 108, 18, 34], ⟨467, true, (13283/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 4, 104, 39, 23, 18, 10], ⟨469, true, (9219/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [71, 5, 105, 40, 22, 17], ⟨689, true, (12479/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [71, 90, 104, 52, 113, 96, 87], ⟨457, true, (118769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 91, 105, 53, 25, 51, 82], ⟨578, true, (4891/40000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [72, 1, 112, 113, 79, 68], ⟨247, false, (36363/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,5, true⟩, [73, 2, 113, 114, 76, 99], ⟨357, false, (592079/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [73, 90, 113, 115, 110, 89, 35], ⟨678, true, (99679/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (99679/1000000)⟩, ⟨357, false, (592079/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨578, true, (4891/40000)⟩, ⟨457, true, (118769/1000000)⟩, ⟨689, true, (12479/100000)⟩, ⟨469, true, (9219/50000)⟩, ⟨467, true, (13283/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [13, 87, 112, 115, 113, 88, 85], ⟨179, true, (122371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [73, 4, 36, 116, 78, 66], ⟨378, false, (117203/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [14, 85, 111, 114, 120, 12, 94], ⟨457, true, (130093/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [15, 86, 112, 115, 32, 48, 89], ⟨578, true, (133399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [75, 14, 107, 109, 85, 79], ⟨56, false, (291099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [75, 13, 61, 110, 84, 78, 118], ⟨69, false, (601931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [76, 14, 62, 111, 60, 106], ⟨346, true, (23613/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [77, 15, 63, 112, 114, 106, 31], ⟨368, true, (15393/125000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (15393/125000)⟩, ⟨346, true, (23613/200000)⟩, ⟨69, false, (601931/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨578, true, (133399/1000000)⟩, ⟨457, true, (130093/1000000)⟩, ⟨378, false, (117203/250000)⟩, ⟨179, true, (122371/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [78, 16, 64, 113, 76, 68], ⟨169, false, (239989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [11, 16, 46, 114, 132, 126, 123], ⟨16, true, (31119/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [25, 101, 59, 36, 134, 43, 133], ⟨27, true, (25633/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [26, 102, 60, 37, 26], ⟨347, false, (648907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 19, 110, 5, 28, 118, 63], ⟨126, true, (196707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [79, 102, 62, 31, 112, 106, 35], ⟨478, true, (132951/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 14, 6, 112, 138, 3, 135], ⟨26, true, (69567/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [77, 20, 111, 7, 47, 46], ⟨36, true, (24373/250000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (24373/250000)⟩, ⟨26, true, (69567/500000)⟩, ⟨478, true, (132951/1000000)⟩, ⟨126, true, (196707/1000000)⟩, ⟨347, false, (648907/1000000)⟩, ⟨27, true, (25633/200000)⟩, ⟨16, true, (31119/250000)⟩, ⟨169, false, (239989/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨36, true, (24373/250000)⟩, ⟨26, true, (69567/500000)⟩, ⟨478, true, (132951/1000000)⟩, ⟨126, true, (196707/1000000)⟩, ⟨16, true, (31119/250000)⟩, ⟨169, false, (239989/500000)⟩, ⟨368, true, (15393/125000)⟩, ⟨346, true, (23613/200000)⟩, ⟨69, false, (601931/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨578, true, (133399/1000000)⟩, ⟨457, true, (130093/1000000)⟩, ⟨378, false, (117203/250000)⟩, ⟨179, true, (122371/1000000)⟩, ⟨678, true, (99679/1000000)⟩, ⟨357, false, (592079/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨689, true, (12479/100000)⟩, ⟨469, true, (9219/50000)⟩, ⟨467, true, (13283/100000)⟩, ⟨146, true, (22089/62500)⟩, ⟨167, true, (99157/1000000)⟩, ⟨456, true, (31801/200000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (54401/62500)⟩, ⟨123, true, (21793/200000)⟩, ⟨489, true, (105127/1000000)⟩, ⟨269, true, (63691/500000)⟩, ⟨15, true, (107123/1000000)⟩, ⟨158, true, (143437/500000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (375919/1000000)⟩, ⟨89, true, (3327/10000)⟩, ⟨38, true, (280787/1000000)⟩, ⟨24, true, (331183/1000000)⟩, ⟨78, true, (142883/1000000)⟩, ⟨168, true, (71839/500000)⟩, ⟨789, true, (96817/1000000)⟩, ⟨136, true, (139241/1000000)⟩, ⟨568, true, (24741/200000)⟩, ⟨46, true, (145183/1000000)⟩, ⟨149, true, (2321/20000)⟩, ⟨13, true, (2157/20000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨158, false, (785181326883/1000000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨389, false, (672366011611/1000000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨135, false, (867691/1000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨39, false, (101641256783/125000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1619804329/12500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨34, true, (369475911501/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 35, 36, 37, 38, 40, 44, 48, 49, 51, 52, 56, 59, 61, 64, 66, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 135, 136, 137, 139, 140] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [46, 67, 2, 73, 34, 99, 98], ⟨27, true, (4657/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [47, 68, 3, 74, 25, 81], ⟨347, false, (628211/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [48, 69, 4, 75, 83, 33], ⟨137, true, (14131/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [47, 70, 13, 74, 99, 45, 36], ⟨37, true, (35911/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [9, 70, 17, 25, 34, 76, 30], ⟨478, true, (135383/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [10, 71, 18, 26, 34, 44, 73], ⟨578, true, (138393/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [49, 43, 19, 73, 10, 96, 95], ⟨67, true, (61841/500000)⟩⟩, ⟨.polynomial 49, [8, 47, 91], ⟨24, true, (377317/1000000)⟩⟩]
def state10 : List Endpoint := [⟨24, true, (377317/1000000)⟩, ⟨67, true, (61841/500000)⟩, ⟨578, true, (138393/1000000)⟩, ⟨478, true, (135383/1000000)⟩, ⟨37, true, (35911/200000)⟩, ⟨137, true, (14131/100000)⟩, ⟨347, false, (628211/1000000)⟩, ⟨27, true, (4657/31250)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [8, 98, 14], ⟨38, true, (78409/250000)⟩⟩, ⟨.polynomial 51, [5, 97, 86], ⟨39, true, (73111/200000)⟩⟩, ⟨.polynomial 52, [104, 103, 21], ⟨45, true, (316093/1000000)⟩⟩, ⟨.polynomial 53, [104, 4, 80], ⟨56, true, (154841/500000)⟩⟩, ⟨.polynomial 54, [105, 47, 6], ⟨58, true, (93569/250000)⟩⟩, ⟨.polynomial 55, [6, 101, 79], ⟨69, true, (154841/500000)⟩⟩, ⟨.polynomial 56, [98, 96, 36], ⟨245, true, (69001/200000)⟩⟩, ⟨.polynomial 57, [70, 99, 18], ⟨146, false, (291569/500000)⟩⟩]
def state11 : List Endpoint := [⟨146, false, (291569/500000)⟩, ⟨245, true, (69001/200000)⟩, ⟨69, true, (154841/500000)⟩, ⟨58, true, (93569/250000)⟩, ⟨56, true, (154841/500000)⟩, ⟨45, true, (316093/1000000)⟩, ⟨39, true, (73111/200000)⟩, ⟨38, true, (78409/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [100, 43, 34], ⟨249, true, (202381/500000)⟩⟩, ⟨.polynomial 59, [24, 96, 36], ⟨347, true, (68779/200000)⟩⟩, ⟨.polynomial 60, [25, 96, 36], ⟨349, true, (79089/200000)⟩⟩, ⟨.polynomial 61, [57, 25, 55], ⟨138, true, (406063/1000000)⟩⟩, ⟨.polynomial 62, [17, 97, 33], ⟨139, true, (356681/1000000)⟩⟩, ⟨.polynomial 63, [100, 27, 35], ⟨378, true, (315823/1000000)⟩⟩, ⟨.polynomial 64, [28, 100, 39], ⟨389, true, (170467/500000)⟩⟩, ⟨.polynomial 65, [96, 18, 90], ⟨148, true, (321383/1000000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (321383/1000000)⟩, ⟨389, true, (170467/500000)⟩, ⟨378, true, (315823/1000000)⟩, ⟨139, true, (356681/1000000)⟩, ⟨138, true, (406063/1000000)⟩, ⟨349, true, (79089/200000)⟩, ⟨347, true, (68779/200000)⟩, ⟨249, true, (202381/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [95, 18, 91], ⟨158, true, (324393/1000000)⟩⟩, ⟨.polynomial 67, [46, 38, 91], ⟨169, true, (9829/31250)⟩⟩, ⟨.polynomial 68, [17, 104, 16, 32, 73], ⟨36, true, (27583/250000)⟩⟩, ⟨.polynomial 6, [52, 107, 113, 108, 76], ⟨234, true, (109359/1000000)⟩⟩, ⟨.polynomial 8, [0, 48, 112, 109, 83], ⟨346, true, (4729/40000)⟩⟩, ⟨.polynomial 9, [1, 5, 114, 109, 53], ⟨248, true, (114529/1000000)⟩⟩, ⟨.polynomial 69, [105, 71, 104, 6, 53], ⟨489, true, (26589/200000)⟩⟩, ⟨.polynomial 70, [20, 101, 59, 105, 54], ⟨59, true, (8039/62500)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (8039/62500)⟩, ⟨489, true, (26589/200000)⟩, ⟨248, true, (114529/1000000)⟩, ⟨346, true, (4729/40000)⟩, ⟨234, true, (109359/1000000)⟩, ⟨36, true, (27583/250000)⟩, ⟨169, true, (9829/31250)⟩, ⟨158, true, (324393/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (8039/62500)⟩, ⟨489, true, (26589/200000)⟩, ⟨248, true, (114529/1000000)⟩, ⟨346, true, (4729/40000)⟩, ⟨234, true, (109359/1000000)⟩, ⟨36, true, (27583/250000)⟩, ⟨169, true, (9829/31250)⟩, ⟨158, true, (324393/1000000)⟩, ⟨148, true, (321383/1000000)⟩, ⟨389, true, (170467/500000)⟩, ⟨378, true, (315823/1000000)⟩, ⟨139, true, (356681/1000000)⟩, ⟨138, true, (406063/1000000)⟩, ⟨349, true, (79089/200000)⟩, ⟨347, true, (68779/200000)⟩, ⟨249, true, (202381/500000)⟩, ⟨146, false, (291569/500000)⟩, ⟨245, true, (69001/200000)⟩, ⟨69, true, (154841/500000)⟩, ⟨58, true, (93569/250000)⟩, ⟨56, true, (154841/500000)⟩, ⟨45, true, (316093/1000000)⟩, ⟨39, true, (73111/200000)⟩, ⟨24, true, (377317/1000000)⟩, ⟨67, true, (61841/500000)⟩, ⟨578, true, (138393/1000000)⟩, ⟨37, true, (35911/200000)⟩, ⟨347, false, (628211/1000000)⟩, ⟨27, true, (4657/31250)⟩, ⟨26, true, (69567/500000)⟩, ⟨126, true, (196707/1000000)⟩, ⟨16, true, (31119/250000)⟩, ⟨368, true, (15393/125000)⟩, ⟨69, false, (601931/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨457, true, (130093/1000000)⟩, ⟨378, false, (117203/250000)⟩, ⟨357, false, (592079/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨469, true, (9219/50000)⟩, ⟨467, true, (13283/100000)⟩, ⟨167, true, (99157/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (54401/62500)⟩, ⟨123, true, (21793/200000)⟩, ⟨15, true, (107123/1000000)⟩, ⟨89, true, (3327/10000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨135, false, (867691/1000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨39, false, (101641256783/125000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1619804329/12500000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨34, true, (369475911501/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 31, 33, 35, 36, 38, 40, 41, 43, 44, 47, 48, 50, 51, 53, 55, 56, 57, 60, 64, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [76, 71, 75, 7, 42], ⟨589, true, (63427/500000)⟩⟩, ⟨.polynomial 10, [98, 83, 95, 45, 58], ⟨13, true, (54387/500000)⟩⟩, ⟨.polynomial 72, [88, 43, 32, 76, 18], ⟨127, true, (149379/1000000)⟩⟩, ⟨.polynomial 12, [85, 74, 14, 80, 56], ⟨149, true, (127651/1000000)⟩⟩, ⟨.polynomial 73, [18, 4, 82, 25, 17, 96, 67], ⟨479, true, (127241/1000000)⟩⟩, ⟨.polynomial 74, [74, 100, 15, 50, 17, 97, 63], ⟨137, true, (73001/500000)⟩⟩, ⟨.polynomial 75, [16, 6, 15, 98, 84, 25, 69], ⟨789, true, (123473/1000000)⟩⟩, ⟨.polynomial 14, [89, 96, 15, 12, 88, 38, 58], ⟨46, true, (163399/1000000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (163399/1000000)⟩, ⟨789, true, (123473/1000000)⟩, ⟨137, true, (73001/500000)⟩, ⟨479, true, (127241/1000000)⟩, ⟨149, true, (127651/1000000)⟩, ⟨127, true, (149379/1000000)⟩, ⟨13, true, (54387/500000)⟩, ⟨589, true, (63427/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [79, 101, 4, 100, 83, 99, 50], ⟨79, true, (3813/40000)⟩⟩, ⟨.polynomial 16, [88, 32, 27, 13, 31, 94, 65], ⟨36, true, (59291/500000)⟩⟩, ⟨.polynomial 17, [30, 12, 99, 27, 29, 95, 77], ⟨568, true, (37087/250000)⟩⟩, ⟨.polynomial 19, [100, 26, 57, 96, 29, 13, 78], ⟨689, true, (150799/1000000)⟩⟩, ⟨.polynomial 77, [53, 16, 92, 98, 6, 97, 50], ⟨136, true, (152909/1000000)⟩⟩, ⟨.polynomial 78, [21, 101, 25, 98, 94, 43, 56], ⟨268, true, (98741/1000000)⟩⟩, ⟨.polynomial 21, [88, 23, 83, 27, 22, 92, 64], ⟨478, true, (142567/1000000)⟩⟩, ⟨.polynomial 26, [19, 56, 101, 95, 59, 55, 58], ⟨267, true, (103237/1000000)⟩⟩]
def state15 : List Endpoint := [⟨267, true, (103237/1000000)⟩, ⟨478, true, (142567/1000000)⟩, ⟨268, true, (98741/1000000)⟩, ⟨136, true, (152909/1000000)⟩, ⟨689, true, (150799/1000000)⟩, ⟨568, true, (37087/250000)⟩, ⟨36, true, (59291/500000)⟩, ⟨79, true, (3813/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [102, 105, 110, 2, 113, 89, 83], ⟨168, true, (145999/1000000)⟩⟩, ⟨.polynomial 28, [113, 86, 111, 27, 15, 2, 60], ⟨78, true, (6341/40000)⟩⟩, ⟨.polynomial 30, [47, 10, 103], ⟨24, true, (395533/1000000)⟩⟩, ⟨.polynomial 79, [48, 108, 5], ⟨28, true, (2647/8000)⟩⟩, ⟨.polynomial 31, [10, 109, 52], ⟨38, true, (167363/500000)⟩⟩, ⟨.polynomial 32, [47, 12, 99], ⟨39, true, (9197/25000)⟩⟩, ⟨.polynomial 33, [115, 13, 17], ⟨49, true, (157783/500000)⟩⟩, ⟨.polynomial 34, [115, 5, 48], ⟨58, true, (194959/500000)⟩⟩]
def state16 : List Endpoint := [⟨58, true, (194959/500000)⟩, ⟨49, true, (157783/500000)⟩, ⟨39, true, (9197/25000)⟩, ⟨38, true, (167363/500000)⟩, ⟨28, true, (2647/8000)⟩, ⟨24, true, (395533/1000000)⟩, ⟨78, true, (6341/40000)⟩, ⟨168, true, (145999/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 80, [48, 15, 92], ⟨69, true, (312007/1000000)⟩⟩, ⟨.polynomial 35, [7, 16, 18], ⟨89, true, (377323/1000000)⟩⟩, ⟨.polynomial 37, [29, 106, 66], ⟨347, true, (68811/200000)⟩⟩, ⟨.polynomial 38, [30, 106, 66], ⟨349, true, (79121/200000)⟩⟩, ⟨.polynomial 39, [15, 60, 11], ⟨138, true, (105513/250000)⟩⟩, ⟨.polynomial 41, [103, 14, 98], ⟨148, true, (328567/1000000)⟩⟩, ⟨.polynomial 81, [9, 66], ⟨37, true, (18133/100000)⟩⟩, ⟨.polynomial 44, [37, 86], ⟨269, true, (143603/1000000)⟩⟩]
def state17 : List Endpoint := [⟨269, true, (143603/1000000)⟩, ⟨37, true, (18133/100000)⟩, ⟨148, true, (328567/1000000)⟩, ⟨138, true, (105513/250000)⟩, ⟨349, true, (79121/200000)⟩, ⟨347, true, (68811/200000)⟩, ⟨89, true, (377323/1000000)⟩, ⟨69, true, (312007/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 82, [42, 69], ⟨358, true, (66517/500000)⟩⟩, ⟨.polynomial 45, [6, 87], ⟨357, true, (94777/500000)⟩⟩, ⟨.polynomial 83, [40, 50], ⟨149, true, (67619/500000)⟩⟩, ⟨.polynomial 47, [39], ⟨123, true, (109359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [103, 121, 28, 65, 15, 123, 117], ⟨368, true, (6279/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [102, 23, 126, 66, 58, 54, 113], ⟨456, true, (173529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [103, 24, 127, 67, 129, 35, 107], ⟨167, true, (102287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [101, 2, 128, 29, 133, 121, 9], ⟨146, true, (180389/500000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (180389/500000)⟩, ⟨167, true, (102287/1000000)⟩, ⟨456, true, (173529/1000000)⟩, ⟨368, true, (6279/50000)⟩, ⟨123, true, (109359/1000000)⟩, ⟨149, true, (67619/500000)⟩, ⟨357, true, (94777/500000)⟩, ⟨358, true, (66517/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨146, true, (180389/500000)⟩, ⟨167, true, (102287/1000000)⟩, ⟨456, true, (173529/1000000)⟩, ⟨368, true, (6279/50000)⟩, ⟨123, true, (109359/1000000)⟩, ⟨149, true, (67619/500000)⟩, ⟨357, true, (94777/500000)⟩, ⟨358, true, (66517/500000)⟩, ⟨269, true, (143603/1000000)⟩, ⟨37, true, (18133/100000)⟩, ⟨148, true, (328567/1000000)⟩, ⟨138, true, (105513/250000)⟩, ⟨349, true, (79121/200000)⟩, ⟨347, true, (68811/200000)⟩, ⟨89, true, (377323/1000000)⟩, ⟨69, true, (312007/1000000)⟩, ⟨58, true, (194959/500000)⟩, ⟨49, true, (157783/500000)⟩, ⟨39, true, (9197/25000)⟩, ⟨38, true, (167363/500000)⟩, ⟨28, true, (2647/8000)⟩, ⟨24, true, (395533/1000000)⟩, ⟨78, true, (6341/40000)⟩, ⟨168, true, (145999/1000000)⟩, ⟨267, true, (103237/1000000)⟩, ⟨478, true, (142567/1000000)⟩, ⟨136, true, (152909/1000000)⟩, ⟨689, true, (150799/1000000)⟩, ⟨568, true, (37087/250000)⟩, ⟨36, true, (59291/500000)⟩, ⟨79, true, (3813/40000)⟩, ⟨46, true, (163399/1000000)⟩, ⟨789, true, (123473/1000000)⟩, ⟨137, true, (73001/500000)⟩, ⟨127, true, (149379/1000000)⟩, ⟨13, true, (54387/500000)⟩, ⟨589, true, (63427/500000)⟩, ⟨489, true, (26589/200000)⟩, ⟨234, true, (109359/1000000)⟩, ⟨169, true, (9829/31250)⟩, ⟨158, true, (324393/1000000)⟩, ⟨378, true, (315823/1000000)⟩, ⟨45, true, (316093/1000000)⟩, ⟨67, true, (61841/500000)⟩, ⟨347, false, (628211/1000000)⟩, ⟨27, true, (4657/31250)⟩, ⟨126, true, (196707/1000000)⟩, ⟨69, false, (601931/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨457, true, (130093/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (54401/62500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨135, false, (867691/1000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨39, false, (101641256783/125000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 37, 38, 39, 41, 44, 46, 47, 50, 61, 64, 67, 68, 70, 73, 74, 75, 78, 82, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 3, 95, 29, 99, 13, 25], ⟨467, true, (73371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [70, 4, 96, 30, 18, 13, 38], ⟨469, true, (110017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [70, 86, 32, 11, 18, 9, 38], ⟨578, true, (31533/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [70, 52, 101, 102, 98, 83, 31], ⟨678, true, (101167/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [52, 81, 47, 102, 100, 82, 43], ⟨179, true, (64193/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [70, 2, 27, 103, 74, 64], ⟨378, false, (93447/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 81, 36, 49, 48, 8, 88], ⟨457, true, (140221/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [71, 7, 53, 98, 78, 73, 103], ⟨69, false, (150027/250000)⟩⟩]
def state19 : List Endpoint := [⟨69, false, (150027/250000)⟩, ⟨457, true, (140221/1000000)⟩, ⟨378, false, (93447/200000)⟩, ⟨179, true, (64193/500000)⟩, ⟨678, true, (101167/1000000)⟩, ⟨578, true, (31533/200000)⟩, ⟨469, true, (110017/500000)⟩, ⟨467, true, (73371/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [72, 8, 54, 99, 46, 96], ⟨346, true, (59573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [73, 9, 55, 100, 71, 64], ⟨169, false, (474853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [60, 9, 34, 101, 112, 110, 107], ⟨16, true, (31501/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [61, 10, 35, 102, 104, 98, 52], ⟨368, true, (128617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [64, 12, 38, 3, 73, 63], ⟨456, false, (44711/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [57, 12, 99, 4, 17, 105, 47], ⟨126, true, (203499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [74, 93, 47, 20, 101, 97, 24], ⟨478, true, (144461/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 101, 118, 60, 35], ⟨26, true, (155769/1000000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (155769/1000000)⟩, ⟨478, true, (144461/1000000)⟩, ⟨126, true, (203499/1000000)⟩, ⟨456, false, (44711/125000)⟩, ⟨368, true, (128617/1000000)⟩, ⟨16, true, (31501/250000)⟩, ⟨169, false, (474853/1000000)⟩, ⟨346, true, (59573/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [72, 92, 1, 97, 37, 118, 36], ⟨27, true, (82187/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [73, 93, 2, 98, 105, 28], ⟨137, true, (147403/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [8, 93, 13, 19, 28, 98, 55], ⟨478, true, (7387/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 94, 14, 20, 59, 47, 55], ⟨578, true, (171353/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [74, 52, 15, 96, 55, 39, 38], ⟨37, true, (94431/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [75, 53, 16, 97, 10, 116, 36], ⟨67, true, (129861/1000000)⟩⟩, ⟨.polynomial 49, [6, 53, 113], ⟨24, true, (51521/125000)⟩⟩, ⟨.polynomial 84, [52, 54, 14], ⟨34, true, (401127/1000000)⟩⟩]
def state21 : List Endpoint := [⟨34, true, (401127/1000000)⟩, ⟨24, true, (51521/125000)⟩, ⟨67, true, (129861/1000000)⟩, ⟨37, true, (94431/500000)⟩, ⟨578, true, (171353/1000000)⟩, ⟨478, true, (7387/50000)⟩, ⟨137, true, (147403/1000000)⟩, ⟨27, true, (82187/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨34, true, (401127/1000000)⟩, ⟨24, true, (51521/125000)⟩, ⟨67, true, (129861/1000000)⟩, ⟨37, true, (94431/500000)⟩, ⟨578, true, (171353/1000000)⟩, ⟨478, true, (7387/50000)⟩, ⟨137, true, (147403/1000000)⟩, ⟨27, true, (82187/500000)⟩, ⟨26, true, (155769/1000000)⟩, ⟨126, true, (203499/1000000)⟩, ⟨456, false, (44711/125000)⟩, ⟨368, true, (128617/1000000)⟩, ⟨16, true, (31501/250000)⟩, ⟨346, true, (59573/500000)⟩, ⟨69, false, (150027/250000)⟩, ⟨457, true, (140221/1000000)⟩, ⟨378, false, (93447/200000)⟩, ⟨179, true, (64193/500000)⟩, ⟨678, true, (101167/1000000)⟩, ⟨469, true, (110017/500000)⟩, ⟨467, true, (73371/500000)⟩, ⟨146, true, (180389/500000)⟩, ⟨167, true, (102287/1000000)⟩, ⟨456, true, (173529/1000000)⟩, ⟨123, true, (109359/1000000)⟩, ⟨149, true, (67619/500000)⟩, ⟨269, true, (143603/1000000)⟩, ⟨89, true, (377323/1000000)⟩, ⟨78, true, (6341/40000)⟩, ⟨168, true, (145999/1000000)⟩, ⟨136, true, (152909/1000000)⟩, ⟨689, true, (150799/1000000)⟩, ⟨36, true, (59291/500000)⟩, ⟨79, true, (3813/40000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (54401/62500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 32, 38, 46, 47, 50, 51, 53, 54, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 50, [32, 78, 11], ⟨38, true, (340199/1000000)⟩⟩, ⟨.polynomial 50, [53, 79, 12], ⟨36, false, (1611/5000)⟩⟩, ⟨.polynomial 51, [5, 35, 69], ⟨39, true, (377187/1000000)⟩⟩, ⟨.polynomial 52, [85, 84, 18], ⟨45, true, (326221/1000000)⟩⟩, ⟨.polynomial 53, [85, 6, 64], ⟨56, true, (315861/1000000)⟩⟩, ⟨.polynomial 54, [86, 33, 9], ⟨58, true, (211439/500000)⟩⟩, ⟨.polynomial 55, [8, 39, 64], ⟨69, true, (159093/500000)⟩⟩, ⟨.polynomial 56, [81, 79, 30], ⟨245, true, (359529/1000000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (359529/1000000)⟩, ⟨69, true, (159093/500000)⟩, ⟨58, true, (211439/500000)⟩, ⟨56, true, (315861/1000000)⟩, ⟨45, true, (326221/1000000)⟩, ⟨39, true, (377187/1000000)⟩, ⟨36, false, (1611/5000)⟩, ⟨38, true, (340199/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 57, [56, 82, 17], ⟨146, false, (288173/500000)⟩⟩, ⟨.polynomial 58, [83, 35, 28], ⟨249, true, (456637/1000000)⟩⟩, ⟨.polynomial 59, [23, 79, 30], ⟨347, true, (44861/125000)⟩⟩, ⟨.polynomial 60, [24, 79, 30], ⟨349, true, (21609/50000)⟩⟩, ⟨.polynomial 61, [42, 23, 41], ⟨138, true, (17101/40000)⟩⟩, ⟨.polynomial 62, [19, 80, 30], ⟨139, true, (368789/1000000)⟩⟩, ⟨.polynomial 63, [83, 25, 32], ⟨378, true, (10087/31250)⟩⟩, ⟨.polynomial 64, [26, 83, 46], ⟨389, true, (5819/15625)⟩⟩]
def state23 : List Endpoint := [⟨389, true, (5819/15625)⟩, ⟨378, true, (10087/31250)⟩, ⟨139, true, (368789/1000000)⟩, ⟨138, true, (17101/40000)⟩, ⟨349, true, (21609/50000)⟩, ⟨347, true, (44861/125000)⟩, ⟨249, true, (456637/1000000)⟩, ⟨146, false, (288173/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 65, [80, 21, 75], ⟨148, true, (16687/50000)⟩⟩, ⟨.polynomial 66, [79, 21, 76], ⟨158, true, (357353/1000000)⟩⟩, ⟨.polynomial 67, [40, 35, 76], ⟨169, true, (323673/1000000)⟩⟩, ⟨.polynomial 85, [105, 87, 16, 96, 17], ⟨239, true, (27143/200000)⟩⟩, ⟨.polynomial 86, [23, 31, 19, 89, 36], ⟨36, true, (59851/500000)⟩⟩, ⟨.polynomial 6, [45, 91, 97, 92, 64], ⟨234, true, (27353/250000)⟩⟩, ⟨.polynomial 8, [0, 43, 96, 93, 70], ⟨346, true, (1862/15625)⟩⟩, ⟨.polynomial 9, [1, 6, 98, 93, 60], ⟨248, true, (58051/500000)⟩⟩]
def state24 : List Endpoint := [⟨248, true, (58051/500000)⟩, ⟨346, true, (1862/15625)⟩, ⟨234, true, (27353/250000)⟩, ⟨36, true, (59851/500000)⟩, ⟨239, true, (27143/200000)⟩, ⟨169, true, (323673/1000000)⟩, ⟨158, true, (357353/1000000)⟩, ⟨148, true, (16687/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 87, [16, 49, 99, 89, 71], ⟨145, true, (65171/500000)⟩⟩, ⟨.polynomial 69, [91, 50, 90, 8, 61], ⟨489, true, (35633/250000)⟩⟩, ⟨.polynomial 70, [22, 87, 64, 91, 62], ⟨59, true, (65851/500000)⟩⟩, ⟨.polynomial 88, [19, 88, 100, 92, 63], ⟨259, true, (54151/250000)⟩⟩, ⟨.polynomial 71, [94, 89, 93, 10, 64], ⟨589, true, (136871/1000000)⟩⟩, ⟨.polynomial 10, [114, 100, 112, 53, 77], ⟨13, true, (1089/10000)⟩⟩, ⟨.polynomial 72, [105, 52, 39, 94, 21], ⟨127, true, (39001/250000)⟩⟩, ⟨.polynomial 73, [20, 4, 98, 27, 19, 112, 84], ⟨479, true, (135759/1000000)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (135759/1000000)⟩, ⟨127, true, (39001/250000)⟩, ⟨13, true, (1089/10000)⟩, ⟨589, true, (136871/1000000)⟩, ⟨259, true, (54151/250000)⟩, ⟨59, true, (65851/500000)⟩, ⟨489, true, (35633/250000)⟩, ⟨145, true, (65171/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [91, 116, 17, 70, 19, 113, 81], ⟨137, true, (18661/125000)⟩⟩, ⟨.polynomial 75, [18, 6, 17, 114, 100, 27, 86], ⟨789, true, (67117/500000)⟩⟩, ⟨.polynomial 14, [105, 112, 17, 13, 104, 46, 77], ⟨46, true, (170183/1000000)⟩⟩, ⟨.polynomial 76, [96, 117, 60, 116, 100, 115, 71], ⟨79, true, (97631/1000000)⟩⟩, ⟨.polynomial 16, [104, 37, 29, 14, 33, 110, 83], ⟨36, true, (31163/250000)⟩⟩, ⟨.polynomial 17, [32, 13, 115, 29, 31, 111, 94], ⟨568, true, (79301/500000)⟩⟩, ⟨.polynomial 19, [116, 28, 65, 112, 31, 14, 95], ⟨689, true, (82971/500000)⟩⟩, ⟨.polynomial 20, [20, 17, 107, 114, 25, 113, 86], ⟨136, true, (154633/1000000)⟩⟩]
def state26 : List Endpoint := [⟨136, true, (154633/1000000)⟩, ⟨689, true, (82971/500000)⟩, ⟨568, true, (79301/500000)⟩, ⟨36, true, (31163/250000)⟩, ⟨79, true, (97631/1000000)⟩, ⟨46, true, (170183/1000000)⟩, ⟨789, true, (67117/500000)⟩, ⟨137, true, (18661/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨136, true, (154633/1000000)⟩, ⟨689, true, (82971/500000)⟩, ⟨568, true, (79301/500000)⟩, ⟨36, true, (31163/250000)⟩, ⟨79, true, (97631/1000000)⟩, ⟨46, true, (170183/1000000)⟩, ⟨789, true, (67117/500000)⟩, ⟨137, true, (18661/125000)⟩, ⟨479, true, (135759/1000000)⟩, ⟨127, true, (39001/250000)⟩, ⟨13, true, (1089/10000)⟩, ⟨589, true, (136871/1000000)⟩, ⟨259, true, (54151/250000)⟩, ⟨489, true, (35633/250000)⟩, ⟨145, true, (65171/500000)⟩, ⟨346, true, (1862/15625)⟩, ⟨234, true, (27353/250000)⟩, ⟨239, true, (27143/200000)⟩, ⟨169, true, (323673/1000000)⟩, ⟨148, true, (16687/50000)⟩, ⟨389, true, (5819/15625)⟩, ⟨378, true, (10087/31250)⟩, ⟨138, true, (17101/40000)⟩, ⟨349, true, (21609/50000)⟩, ⟨146, false, (288173/500000)⟩, ⟨245, true, (359529/1000000)⟩, ⟨45, true, (326221/1000000)⟩, ⟨34, true, (401127/1000000)⟩, ⟨67, true, (129861/1000000)⟩, ⟨37, true, (94431/500000)⟩, ⟨578, true, (171353/1000000)⟩, ⟨27, true, (82187/500000)⟩, ⟨26, true, (155769/1000000)⟩, ⟨126, true, (203499/1000000)⟩, ⟨456, false, (44711/125000)⟩, ⟨368, true, (128617/1000000)⟩, ⟨69, false, (150027/250000)⟩, ⟨457, true, (140221/1000000)⟩, ⟨179, true, (64193/500000)⟩, ⟨469, true, (110017/500000)⟩, ⟨467, true, (73371/500000)⟩, ⟨167, true, (102287/1000000)⟩, ⟨123, true, (109359/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (54401/62500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 23, 24, 25, 27, 28, 31, 32, 36, 40, 42, 43, 44, 47, 48, 49, 50, 51, 54, 55, 57, 59, 60, 62, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 78, [19, 84, 22, 81, 77, 33, 46], ⟨268, true, (2577/25000)⟩⟩, ⟨.polynomial 21, [72, 21, 69, 24, 20, 75, 52], ⟨478, true, (153427/1000000)⟩⟩, ⟨.polynomial 89, [27, 40, 74, 11, 14, 73, 58], ⟨157, true, (46539/500000)⟩⟩, ⟨.polynomial 26, [19, 44, 85, 79, 45, 43, 49], ⟨267, true, (26361/250000)⟩⟩, ⟨.polynomial 27, [86, 89, 94, 3, 96, 74, 70], ⟨168, true, (73877/500000)⟩⟩, ⟨.polynomial 28, [32, 73, 95, 26, 15, 3, 51], ⟨78, true, (82759/500000)⟩⟩, ⟨.polynomial 30, [38, 11, 87], ⟨24, true, (52369/125000)⟩⟩, ⟨.polynomial 79, [39, 92, 6], ⟨28, true, (351849/1000000)⟩⟩]
def state27 : List Endpoint := [⟨28, true, (351849/1000000)⟩, ⟨24, true, (52369/125000)⟩, ⟨78, true, (82759/500000)⟩, ⟨168, true, (73877/500000)⟩, ⟨267, true, (26361/250000)⟩, ⟨157, true, (46539/500000)⟩, ⟨478, true, (153427/1000000)⟩, ⟨268, true, (2577/25000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [11, 93, 43], ⟨38, true, (346269/1000000)⟩⟩, ⟨.polynomial 32, [38, 13, 83], ⟨39, true, (379493/1000000)⟩⟩, ⟨.polynomial 33, [99, 14, 18], ⟨49, true, (32639/100000)⟩⟩, ⟨.polynomial 80, [39, 15, 78], ⟨69, true, (80123/250000)⟩⟩, ⟨.polynomial 35, [6, 16, 18], ⟨89, true, (397383/1000000)⟩⟩, ⟨.polynomial 37, [28, 89, 53], ⟨347, true, (35891/100000)⟩⟩, ⟨.polynomial 38, [29, 89, 53], ⟨349, true, (216101/500000)⟩⟩, ⟨.polynomial 41, [86, 13, 83], ⟨148, true, (339427/1000000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (339427/1000000)⟩, ⟨349, true, (216101/500000)⟩, ⟨347, true, (35891/100000)⟩, ⟨89, true, (397383/1000000)⟩, ⟨69, true, (80123/250000)⟩, ⟨49, true, (32639/100000)⟩, ⟨39, true, (379493/1000000)⟩, ⟨38, true, (346269/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [13, 46, 84], ⟨158, true, (357431/1000000)⟩⟩, ⟨.polynomial 44, [35, 72], ⟨269, true, (147779/1000000)⟩⟩, ⟨.polynomial 83, [36, 42], ⟨149, true, (141319/1000000)⟩⟩, ⟨.polynomial 90, [59, 53], ⟨567, true, (47717/500000)⟩⟩, ⟨.polynomial 47, [36], ⟨123, true, (27353/250000)⟩⟩, ⟨.polynomial 48, [35], ⟨134, false, (434829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [86, 21, 107, 54, 48, 47, 95], ⟨456, true, (35897/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 22, 108, 55, 113, 105, 7], ⟨146, true, (364033/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (364033/1000000)⟩, ⟨456, true, (35897/200000)⟩, ⟨134, false, (434829/500000)⟩, ⟨123, true, (27353/250000)⟩, ⟨567, true, (47717/500000)⟩, ⟨149, true, (141319/1000000)⟩, ⟨269, true, (147779/1000000)⟩, ⟨158, true, (357431/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [88, 23, 109, 56, 111, 33, 92], ⟨167, true, (51689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [86, 60, 110, 28, 114, 11, 23], ⟨467, true, (6093/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [87, 61, 111, 29, 15, 11, 39], ⟨469, true, (235553/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [87, 64, 115, 116, 112, 97, 29], ⟨678, true, (2567/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [71, 8, 56, 116, 114, 97, 46], ⟨179, true, (129847/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [87, 59, 23, 117, 90, 82], ⟨378, false, (46653/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [66, 97, 34, 58, 56, 7, 102], ⟨457, true, (35803/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [88, 7, 64, 112, 94, 90, 117], ⟨69, false, (299651/500000)⟩⟩]
def state30 : List Endpoint := [⟨69, false, (299651/500000)⟩, ⟨457, true, (35803/250000)⟩, ⟨378, false, (46653/100000)⟩, ⟨179, true, (129847/1000000)⟩, ⟨678, true, (2567/25000)⟩, ⟨469, true, (235553/1000000)⟩, ⟨467, true, (6093/40000)⟩, ⟨167, true, (51689/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [89, 8, 65, 113, 48, 110], ⟨346, true, (14947/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [90, 9, 66, 114, 88, 82], ⟨169, false, (474099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [78, 8, 30, 115, 126, 124, 121], ⟨16, true, (126709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [79, 9, 31, 116, 118, 112, 56], ⟨368, true, (12973/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 36, 3, 90, 81], ⟨456, false, (356613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 108, 44, 23, 15], ⟨347, false, (62737/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 12, 114, 5, 17, 120, 47], ⟨126, true, (4099/20000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 115, 132, 70, 31], ⟨26, true, (164447/1000000)⟩⟩]
def state31 : List Endpoint := [⟨26, true, (164447/1000000)⟩, ⟨126, true, (4099/20000)⟩, ⟨347, false, (62737/100000)⟩, ⟨456, false, (356613/1000000)⟩, ⟨368, true, (12973/100000)⟩, ⟨16, true, (126709/1000000)⟩, ⟨169, false, (474099/1000000)⟩, ⟨346, true, (14947/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨26, true, (164447/1000000)⟩, ⟨126, true, (4099/20000)⟩, ⟨456, false, (356613/1000000)⟩, ⟨368, true, (12973/100000)⟩, ⟨16, true, (126709/1000000)⟩, ⟨169, false, (474099/1000000)⟩, ⟨346, true, (14947/125000)⟩, ⟨69, false, (299651/500000)⟩, ⟨457, true, (35803/250000)⟩, ⟨179, true, (129847/1000000)⟩, ⟨678, true, (2567/25000)⟩, ⟨469, true, (235553/1000000)⟩, ⟨467, true, (6093/40000)⟩, ⟨167, true, (51689/500000)⟩, ⟨146, true, (364033/1000000)⟩, ⟨456, true, (35897/200000)⟩, ⟨134, false, (434829/500000)⟩, ⟨123, true, (27353/250000)⟩, ⟨567, true, (47717/500000)⟩, ⟨149, true, (141319/1000000)⟩, ⟨269, true, (147779/1000000)⟩, ⟨158, true, (357431/1000000)⟩, ⟨148, true, (339427/1000000)⟩, ⟨89, true, (397383/1000000)⟩, ⟨69, true, (80123/250000)⟩, ⟨39, true, (379493/1000000)⟩, ⟨38, true, (346269/1000000)⟩, ⟨28, true, (351849/1000000)⟩, ⟨24, true, (52369/125000)⟩, ⟨78, true, (82759/500000)⟩, ⟨168, true, (73877/500000)⟩, ⟨157, true, (46539/500000)⟩, ⟨478, true, (153427/1000000)⟩, ⟨268, true, (2577/25000)⟩, ⟨136, true, (154633/1000000)⟩, ⟨689, true, (82971/500000)⟩, ⟨568, true, (79301/500000)⟩, ⟨36, true, (31163/250000)⟩, ⟨79, true, (97631/1000000)⟩, ⟨46, true, (170183/1000000)⟩, ⟨789, true, (67117/500000)⟩, ⟨13, true, (1089/10000)⟩, ⟨589, true, (136871/1000000)⟩, ⟨239, true, (27143/200000)⟩, ⟨146, false, (288173/500000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (16884565543/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 50, 51, 57, 64, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [44, 13, 12, 72, 79, 34], ⟨137, true, (149433/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [52, 70, 33, 73, 29, 94, 28], ⟨27, true, (85119/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 70, 11, 15, 19, 87, 45], ⟨237, true, (105533/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [8, 71, 12, 16, 24, 39, 45], ⟨578, true, (23261/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [53, 44, 13, 73, 45, 30, 29], ⟨37, true, (193333/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [54, 45, 14, 74, 9, 91, 29], ⟨67, true, (13173/100000)⟩⟩, ⟨.polynomial 49, [6, 45, 88], ⟨24, true, (42763/100000)⟩⟩, ⟨.polynomial 91, [7, 93, 40], ⟨28, true, (360527/1000000)⟩⟩]
def state32 : List Endpoint := [⟨28, true, (360527/1000000)⟩, ⟨24, true, (42763/100000)⟩, ⟨67, true, (13173/100000)⟩, ⟨37, true, (193333/1000000)⟩, ⟨578, true, (23261/125000)⟩, ⟨237, true, (105533/1000000)⟩, ⟨27, true, (85119/500000)⟩, ⟨137, true, (149433/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 84, [45, 47, 14], ⟨34, true, (414411/1000000)⟩⟩, ⟨.polynomial 50, [71, 95, 12], ⟨36, false, (321087/1000000)⟩⟩, ⟨.polynomial 51, [5, 48, 85], ⟨39, true, (95991/250000)⟩⟩, ⟨.polynomial 52, [101, 100, 19], ⟨45, true, (82303/250000)⟩⟩, ⟨.polynomial 53, [101, 6, 30], ⟨56, true, (80041/250000)⟩⟩, ⟨.polynomial 54, [102, 42, 9], ⟨58, true, (222303/500000)⟩⟩, ⟨.polynomial 55, [8, 52, 82], ⟨69, true, (322361/1000000)⟩⟩, ⟨.polynomial 56, [97, 95, 30], ⟨245, true, (73097/200000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (73097/200000)⟩, ⟨69, true, (322361/1000000)⟩, ⟨58, true, (222303/500000)⟩, ⟨56, true, (80041/250000)⟩, ⟨45, true, (82303/250000)⟩, ⟨39, true, (95991/250000)⟩, ⟨36, false, (321087/1000000)⟩, ⟨34, true, (414411/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [74, 98, 17], ⟨146, false, (114979/200000)⟩⟩, ⟨.polynomial 58, [99, 37, 28], ⟨249, true, (119083/250000)⟩⟩, ⟨.polynomial 59, [24, 95, 30], ⟨347, true, (364901/1000000)⟩⟩, ⟨.polynomial 60, [25, 95, 30], ⟨349, true, (448129/1000000)⟩⟩, ⟨.polynomial 61, [54, 23, 50], ⟨138, true, (432117/1000000)⟩⟩, ⟨.polynomial 62, [20, 96, 30], ⟨139, true, (9307/25000)⟩⟩, ⟨.polynomial 63, [99, 25, 32], ⟨378, true, (32541/100000)⟩⟩, ⟨.polynomial 64, [26, 99, 58], ⟨389, true, (6073/15625)⟩⟩]
def state34 : List Endpoint := [⟨389, true, (6073/15625)⟩, ⟨378, true, (32541/100000)⟩, ⟨139, true, (9307/25000)⟩, ⟨138, true, (432117/1000000)⟩, ⟨349, true, (448129/1000000)⟩, ⟨347, true, (364901/1000000)⟩, ⟨249, true, (119083/250000)⟩, ⟨146, false, (114979/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 66, [55, 20, 93], ⟨158, true, (186083/500000)⟩⟩, ⟨.polynomial 67, [38, 34, 93], ⟨169, true, (13049/40000)⟩⟩, ⟨.polynomial 85, [120, 102, 15, 111, 16], ⟨239, true, (34537/250000)⟩⟩, ⟨.polynomial 6, [44, 105, 111, 106, 80], ⟨234, true, (5471/50000)⟩⟩, ⟨.polynomial 8, [0, 42, 110, 107, 86], ⟨346, true, (119579/1000000)⟩⟩, ⟨.polynomial 9, [1, 51, 112, 107, 45], ⟨248, true, (116921/1000000)⟩⟩, ⟨.polynomial 87, [14, 49, 113, 103, 87], ⟨145, true, (13383/100000)⟩⟩, ⟨.polynomial 69, [105, 50, 104, 53, 78], ⟨489, true, (146109/1000000)⟩⟩]
def state35 : List Endpoint := [⟨489, true, (146109/1000000)⟩, ⟨145, true, (13383/100000)⟩, ⟨248, true, (116921/1000000)⟩, ⟨346, true, (119579/1000000)⟩, ⟨234, true, (5471/50000)⟩, ⟨239, true, (34537/250000)⟩, ⟨169, true, (13049/40000)⟩, ⟨158, true, (186083/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [20, 102, 80, 105, 79], ⟨59, true, (132611/1000000)⟩⟩, ⟨.polynomial 88, [17, 103, 114, 106, 80], ⟨259, true, (109207/500000)⟩⟩, ⟨.polynomial 71, [108, 104, 107, 9, 81], ⟨589, true, (141373/1000000)⟩⟩, ⟨.polynomial 10, [128, 114, 126, 52, 93], ⟨13, true, (108917/1000000)⟩⟩, ⟨.polynomial 72, [119, 49, 37, 108, 19], ⟨127, true, (3159/20000)⟩⟩, ⟨.polynomial 73, [18, 4, 112, 25, 17, 126, 100], ⟨479, true, (34771/250000)⟩⟩, ⟨.polynomial 74, [107, 130, 15, 86, 17, 127, 97], ⟨137, true, (18767/125000)⟩⟩, ⟨.polynomial 75, [16, 6, 15, 128, 114, 25, 102], ⟨789, true, (34761/250000)⟩⟩]
def state36 : List Endpoint := [⟨789, true, (34761/250000)⟩, ⟨137, true, (18767/125000)⟩, ⟨479, true, (34771/250000)⟩, ⟨127, true, (3159/20000)⟩, ⟨13, true, (108917/1000000)⟩, ⟨589, true, (141373/1000000)⟩, ⟨259, true, (109207/500000)⟩, ⟨59, true, (132611/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨789, true, (34761/250000)⟩, ⟨137, true, (18767/125000)⟩, ⟨479, true, (34771/250000)⟩, ⟨127, true, (3159/20000)⟩, ⟨13, true, (108917/1000000)⟩, ⟨589, true, (141373/1000000)⟩, ⟨259, true, (109207/500000)⟩, ⟨489, true, (146109/1000000)⟩, ⟨145, true, (13383/100000)⟩, ⟨248, true, (116921/1000000)⟩, ⟨346, true, (119579/1000000)⟩, ⟨234, true, (5471/50000)⟩, ⟨239, true, (34537/250000)⟩, ⟨169, true, (13049/40000)⟩, ⟨389, true, (6073/15625)⟩, ⟨378, true, (32541/100000)⟩, ⟨139, true, (9307/25000)⟩, ⟨138, true, (432117/1000000)⟩, ⟨349, true, (448129/1000000)⟩, ⟨249, true, (119083/250000)⟩, ⟨146, false, (114979/200000)⟩, ⟨245, true, (73097/200000)⟩, ⟨69, true, (322361/1000000)⟩, ⟨58, true, (222303/500000)⟩, ⟨56, true, (80041/250000)⟩, ⟨45, true, (82303/250000)⟩, ⟨39, true, (95991/250000)⟩, ⟨34, true, (414411/1000000)⟩, ⟨28, true, (360527/1000000)⟩, ⟨24, true, (42763/100000)⟩, ⟨67, true, (13173/100000)⟩, ⟨37, true, (193333/1000000)⟩, ⟨578, true, (23261/125000)⟩, ⟨237, true, (105533/1000000)⟩, ⟨27, true, (85119/500000)⟩, ⟨26, true, (164447/1000000)⟩, ⟨126, true, (4099/20000)⟩, ⟨456, false, (356613/1000000)⟩, ⟨368, true, (12973/100000)⟩, ⟨16, true, (126709/1000000)⟩, ⟨69, false, (299651/500000)⟩, ⟨457, true, (35803/250000)⟩, ⟨179, true, (129847/1000000)⟩, ⟨469, true, (235553/1000000)⟩, ⟨467, true, (6093/40000)⟩, ⟨134, false, (434829/500000)⟩, ⟨149, true, (141319/1000000)⟩, ⟨148, true, (339427/1000000)⟩, ⟨89, true, (397383/1000000)⟩, ⟨78, true, (82759/500000)⟩, ⟨36, true, (31163/250000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 47, 48, 49, 51, 52, 56, 59, 62, 63, 69, 77, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 14, [85, 92, 47, 50, 84, 39, 59], ⟨46, true, (173737/1000000)⟩⟩, ⟨.polynomial 76, [77, 97, 47, 96, 80, 95, 54], ⟨79, true, (99479/1000000)⟩⟩, ⟨.polynomial 92, [93, 51, 85, 30, 35, 94, 70], ⟨267, true, (13501/125000)⟩⟩, ⟨.polynomial 93, [94, 51, 85, 31, 15, 95, 71], ⟨269, true, (76619/500000)⟩⟩, ⟨.polynomial 16, [86, 33, 26, 15, 30, 92, 67], ⟨36, true, (127563/1000000)⟩⟩, ⟨.polynomial 17, [29, 14, 97, 26, 28, 93, 78], ⟨568, true, (81719/500000)⟩⟩, ⟨.polynomial 19, [98, 25, 54, 94, 28, 15, 79], ⟨689, true, (34477/200000)⟩⟩, ⟨.polynomial 20, [20, 18, 89, 96, 23, 95, 70], ⟨136, true, (155331/1000000)⟩⟩]
def state37 : List Endpoint := [⟨136, true, (155331/1000000)⟩, ⟨689, true, (34477/200000)⟩, ⟨568, true, (81719/500000)⟩, ⟨36, true, (127563/1000000)⟩, ⟨269, true, (76619/500000)⟩, ⟨267, true, (13501/125000)⟩, ⟨79, true, (99479/1000000)⟩, ⟨46, true, (173737/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 78, [55, 99, 25, 96, 92, 44, 53], ⟨268, true, (13053/125000)⟩⟩, ⟨.polynomial 21, [87, 23, 84, 27, 56, 90, 67], ⟨478, true, (31707/200000)⟩⟩, ⟨.polynomial 89, [31, 52, 89, 13, 16, 88, 73], ⟨157, true, (1484/15625)⟩⟩, ⟨.polynomial 27, [100, 103, 108, 2, 109, 88, 84], ⟨168, true, (148297/1000000)⟩⟩, ⟨.polynomial 28, [39, 87, 109, 27, 16, 2, 57], ⟨78, true, (21071/125000)⟩⟩, ⟨.polynomial 30, [48, 12, 101], ⟨24, true, (26949/62500)⟩⟩, ⟨.polynomial 79, [49, 106, 5], ⟨28, true, (361871/1000000)⟩⟩, ⟨.polynomial 31, [10, 107, 53], ⟨38, true, (350293/1000000)⟩⟩]
def state38 : List Endpoint := [⟨38, true, (350293/1000000)⟩, ⟨28, true, (361871/1000000)⟩, ⟨24, true, (26949/62500)⟩, ⟨78, true, (21071/125000)⟩, ⟨168, true, (148297/1000000)⟩, ⟨157, true, (1484/15625)⟩, ⟨478, true, (31707/200000)⟩, ⟨268, true, (13053/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [47, 14, 97], ⟨39, true, (96453/250000)⟩⟩, ⟨.polynomial 33, [113, 15, 19], ⟨49, true, (331563/1000000)⟩⟩, ⟨.polynomial 80, [48, 16, 92], ⟨69, true, (324209/1000000)⟩⟩, ⟨.polynomial 35, [6, 17, 19], ⟨89, true, (407091/1000000)⟩⟩, ⟨.polynomial 94, [108, 17, 64], ⟨247, true, (353333/1000000)⟩⟩, ⟨.polynomial 37, [31, 104, 65], ⟨347, true, (45613/125000)⟩⟩, ⟨.polynomial 38, [32, 104, 65], ⟨349, true, (112033/250000)⟩⟩, ⟨.polynomial 41, [101, 13, 98], ⟨148, true, (68907/200000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (68907/200000)⟩, ⟨349, true, (112033/250000)⟩, ⟨347, true, (45613/125000)⟩, ⟨247, true, (353333/1000000)⟩, ⟨89, true, (407091/1000000)⟩, ⟨69, true, (324209/1000000)⟩, ⟨49, true, (331563/1000000)⟩, ⟨39, true, (96453/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [13, 56, 99], ⟨158, true, (23379/62500)⟩⟩, ⟨.polynomial 83, [38, 45], ⟨149, true, (8931/62500)⟩⟩, ⟨.polynomial 90, [70, 63], ⟨567, true, (3969/40000)⟩⟩, ⟨.polynomial 47, [38], ⟨123, true, (5471/50000)⟩⟩, ⟨.polynomial 48, [36], ⟨134, false, (86617/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [100, 20, 121, 64, 54, 50, 109], ⟨456, true, (90787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [101, 21, 122, 65, 127, 119, 6], ⟨146, true, (366449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [102, 22, 123, 66, 127, 10, 21], ⟨467, true, (38743/250000)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (38743/250000)⟩, ⟨146, true, (366449/1000000)⟩, ⟨456, true, (90787/500000)⟩, ⟨134, false, (86617/100000)⟩, ⟨123, true, (5471/50000)⟩, ⟨567, true, (3969/40000)⟩, ⟨149, true, (8931/62500)⟩, ⟨158, true, (23379/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨467, true, (38743/250000)⟩, ⟨146, true, (366449/1000000)⟩, ⟨456, true, (90787/500000)⟩, ⟨134, false, (86617/100000)⟩, ⟨123, true, (5471/50000)⟩, ⟨567, true, (3969/40000)⟩, ⟨149, true, (8931/62500)⟩, ⟨158, true, (23379/62500)⟩, ⟨148, true, (68907/200000)⟩, ⟨349, true, (112033/250000)⟩, ⟨347, true, (45613/125000)⟩, ⟨89, true, (407091/1000000)⟩, ⟨69, true, (324209/1000000)⟩, ⟨49, true, (331563/1000000)⟩, ⟨39, true, (96453/250000)⟩, ⟨38, true, (350293/1000000)⟩, ⟨28, true, (361871/1000000)⟩, ⟨24, true, (26949/62500)⟩, ⟨78, true, (21071/125000)⟩, ⟨168, true, (148297/1000000)⟩, ⟨157, true, (1484/15625)⟩, ⟨478, true, (31707/200000)⟩, ⟨268, true, (13053/125000)⟩, ⟨136, true, (155331/1000000)⟩, ⟨689, true, (34477/200000)⟩, ⟨568, true, (81719/500000)⟩, ⟨36, true, (127563/1000000)⟩, ⟨269, true, (76619/500000)⟩, ⟨267, true, (13501/125000)⟩, ⟨79, true, (99479/1000000)⟩, ⟨46, true, (173737/1000000)⟩, ⟨789, true, (34761/250000)⟩, ⟨137, true, (18767/125000)⟩, ⟨127, true, (3159/20000)⟩, ⟨13, true, (108917/1000000)⟩, ⟨589, true, (141373/1000000)⟩, ⟨489, true, (146109/1000000)⟩, ⟨234, true, (5471/50000)⟩, ⟨239, true, (34537/250000)⟩, ⟨169, true, (13049/40000)⟩, ⟨378, true, (32541/100000)⟩, ⟨146, false, (114979/200000)⟩, ⟨45, true, (82303/250000)⟩, ⟨67, true, (13173/100000)⟩, ⟨578, true, (23261/125000)⟩, ⟨27, true, (85119/500000)⟩, ⟨26, true, (164447/1000000)⟩, ⟨126, true, (4099/20000)⟩, ⟨368, true, (12973/100000)⟩, ⟨69, false, (299651/500000)⟩, ⟨457, true, (35803/250000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 43, 44, 45, 47, 52, 57, 62, 64, 66, 67, 68, 70, 72, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 22, 92, 46, 94, 33, 75], ⟨167, true, (51849/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [69, 49, 93, 27, 14, 10, 37], ⟨469, true, (241999/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [69, 52, 97, 98, 94, 79, 27], ⟨678, true, (51697/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [54, 8, 46, 98, 96, 79, 42], ⟨179, true, (26051/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [69, 48, 22, 99, 72, 64], ⟨378, false, (466223/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 79, 34, 48, 47, 7, 84], ⟨457, true, (72179/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [70, 7, 53, 94, 76, 72, 99], ⟨69, false, (598703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [71, 8, 54, 95, 44, 92], ⟨346, true, (59941/500000)⟩⟩]
def state41 : List Endpoint := [⟨346, true, (59941/500000)⟩, ⟨69, false, (598703/1000000)⟩, ⟨457, true, (72179/500000)⟩, ⟨378, false, (466223/1000000)⟩, ⟨179, true, (26051/200000)⟩, ⟨678, true, (51697/500000)⟩, ⟨469, true, (241999/1000000)⟩, ⟨167, true, (51849/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [72, 9, 55, 96, 70, 64], ⟨169, false, (236969/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [61, 9, 37, 97, 107, 106, 103], ⟨16, true, (127529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [62, 10, 38, 98, 100, 94, 50], ⟨368, true, (130149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 34, 3, 72, 64], ⟨456, false, (177887/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 90, 44, 22, 15], ⟨347, false, (311517/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 13, 96, 5, 17, 102, 46], ⟨126, true, (206017/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 97, 113, 59, 30], ⟨26, true, (84097/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [56, 14, 15, 93, 100, 38], ⟨137, true, (150309/1000000)⟩⟩]
def state42 : List Endpoint := [⟨137, true, (150309/1000000)⟩, ⟨26, true, (84097/500000)⟩, ⟨126, true, (206017/1000000)⟩, ⟨347, false, (311517/500000)⟩, ⟨456, false, (177887/500000)⟩, ⟨368, true, (130149/1000000)⟩, ⟨16, true, (127529/1000000)⟩, ⟨169, false, (236969/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [73, 91, 37, 94, 33, 114, 32], ⟨27, true, (173177/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 91, 13, 16, 21, 108, 55], ⟨237, true, (1061/10000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 92, 14, 17, 25, 43, 53], ⟨578, true, (193097/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [74, 50, 15, 94, 53, 34, 33], ⟨37, true, (195167/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [75, 51, 16, 95, 10, 112, 32], ⟨67, true, (132667/1000000)⟩⟩, ⟨.polynomial 49, [6, 51, 109], ⟨24, true, (434931/1000000)⟩⟩, ⟨.polynomial 91, [7, 114, 44], ⟨28, true, (182809/500000)⟩⟩, ⟨.polynomial 84, [49, 53, 15], ⟨34, true, (210591/500000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (210591/500000)⟩, ⟨28, true, (182809/500000)⟩, ⟨24, true, (434931/1000000)⟩, ⟨67, true, (132667/1000000)⟩, ⟨37, true, (195167/1000000)⟩, ⟨578, true, (193097/1000000)⟩, ⟨237, true, (1061/10000)⟩, ⟨27, true, (173177/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨34, true, (210591/500000)⟩, ⟨28, true, (182809/500000)⟩, ⟨24, true, (434931/1000000)⟩, ⟨67, true, (132667/1000000)⟩, ⟨37, true, (195167/1000000)⟩, ⟨578, true, (193097/1000000)⟩, ⟨237, true, (1061/10000)⟩, ⟨27, true, (173177/1000000)⟩, ⟨137, true, (150309/1000000)⟩, ⟨26, true, (84097/500000)⟩, ⟨126, true, (206017/1000000)⟩, ⟨456, false, (177887/500000)⟩, ⟨368, true, (130149/1000000)⟩, ⟨16, true, (127529/1000000)⟩, ⟨346, true, (59941/500000)⟩, ⟨69, false, (598703/1000000)⟩, ⟨457, true, (72179/500000)⟩, ⟨179, true, (26051/200000)⟩, ⟨678, true, (51697/500000)⟩, ⟨469, true, (241999/1000000)⟩, ⟨167, true, (51849/500000)⟩, ⟨467, true, (38743/250000)⟩, ⟨456, true, (90787/500000)⟩, ⟨134, false, (86617/100000)⟩, ⟨123, true, (5471/50000)⟩, ⟨567, true, (3969/40000)⟩, ⟨149, true, (8931/62500)⟩, ⟨148, true, (68907/200000)⟩, ⟨89, true, (407091/1000000)⟩, ⟨78, true, (21071/125000)⟩, ⟨168, true, (148297/1000000)⟩, ⟨157, true, (1484/15625)⟩, ⟨136, true, (155331/1000000)⟩, ⟨689, true, (34477/200000)⟩, ⟨36, true, (127563/1000000)⟩, ⟨269, true, (76619/500000)⟩, ⟨79, true, (99479/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 35, 42, 43, 44, 47, 48, 50, 51, 53, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [54, 78, 12], ⟨36, false, (80167/250000)⟩⟩, ⟨.polynomial 51, [5, 37, 68], ⟨39, true, (193823/500000)⟩⟩, ⟨.polynomial 52, [84, 83, 18], ⟨45, true, (165179/500000)⟩⟩, ⟨.polynomial 53, [84, 6, 28], ⟨56, true, (81223/250000)⟩⟩, ⟨.polynomial 54, [85, 33, 9], ⟨58, true, (90933/200000)⟩⟩, ⟨.polynomial 55, [8, 41, 65], ⟨69, true, (162573/500000)⟩⟩, ⟨.polynomial 56, [80, 78, 28], ⟨245, true, (183787/500000)⟩⟩, ⟨.polynomial 57, [57, 81, 17], ⟨146, false, (143457/250000)⟩⟩]
def state44 : List Endpoint := [⟨146, false, (143457/250000)⟩, ⟨245, true, (183787/500000)⟩, ⟨69, true, (162573/500000)⟩, ⟨58, true, (90933/200000)⟩, ⟨56, true, (81223/250000)⟩, ⟨45, true, (165179/500000)⟩, ⟨39, true, (193823/500000)⟩, ⟨36, false, (80167/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 58, [82, 43, 27], ⟨249, true, (488237/1000000)⟩⟩, ⟨.polynomial 59, [23, 78, 30], ⟨347, true, (183927/500000)⟩⟩, ⟨.polynomial 60, [24, 78, 29], ⟨349, true, (454881/1000000)⟩⟩, ⟨.polynomial 61, [43, 23, 41], ⟨138, true, (433777/1000000)⟩⟩, ⟨.polynomial 62, [20, 79, 29], ⟨139, true, (93391/250000)⟩⟩, ⟨.polynomial 63, [82, 25, 31], ⟨378, true, (326543/1000000)⟩⟩, ⟨.polynomial 64, [26, 82, 47], ⟨389, true, (197767/500000)⟩⟩, ⟨.polynomial 66, [46, 20, 76], ⟨158, true, (381073/1000000)⟩⟩]
def state45 : List Endpoint := [⟨158, true, (381073/1000000)⟩, ⟨389, true, (197767/500000)⟩, ⟨378, true, (326543/1000000)⟩, ⟨139, true, (93391/250000)⟩, ⟨138, true, (433777/1000000)⟩, ⟨349, true, (454881/1000000)⟩, ⟨347, true, (183927/500000)⟩, ⟨249, true, (488237/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 67, [36, 33, 76], ⟨169, true, (326953/1000000)⟩⟩, ⟨.polynomial 85, [102, 85, 15, 94, 16], ⟨239, true, (34849/250000)⟩⟩, ⟨.polynomial 6, [42, 88, 94, 89, 63], ⟨234, true, (109421/1000000)⟩⟩, ⟨.polynomial 9, [0, 46, 94, 89, 42], ⟨248, true, (59019/500000)⟩⟩, ⟨.polynomial 87, [13, 46, 95, 85, 69], ⟨145, true, (134837/1000000)⟩⟩, ⟨.polynomial 69, [87, 47, 86, 48, 60], ⟨489, true, (7407/50000)⟩⟩, ⟨.polynomial 70, [19, 84, 62, 87, 61], ⟨59, true, (132959/1000000)⟩⟩, ⟨.polynomial 88, [16, 85, 96, 88, 62], ⟨259, true, (219049/1000000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (219049/1000000)⟩, ⟨59, true, (132959/1000000)⟩, ⟨489, true, (7407/50000)⟩, ⟨145, true, (134837/1000000)⟩, ⟨248, true, (59019/500000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨239, true, (34849/250000)⟩, ⟨169, true, (326953/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 71, [90, 86, 89, 8, 63], ⟨589, true, (144081/1000000)⟩⟩, ⟨.polynomial 10, [109, 96, 108, 49, 75], ⟨13, true, (108919/1000000)⟩⟩, ⟨.polynomial 72, [101, 46, 36, 90, 18], ⟨127, true, (158803/1000000)⟩⟩, ⟨.polynomial 95, [98, 47, 59, 91, 19], ⟨137, true, (150589/1000000)⟩⟩, ⟨.polynomial 73, [18, 5, 95, 25, 17, 109, 83], ⟨479, true, (14053/100000)⟩⟩, ⟨.polynomial 75, [15, 6, 14, 110, 96, 24, 84], ⟨789, true, (70581/500000)⟩⟩, ⟨.polynomial 14, [101, 108, 57, 64, 100, 43, 75], ⟨46, true, (141/800)⟩⟩, ⟨.polynomial 76, [93, 113, 57, 112, 96, 111, 70], ⟨79, true, (49979/500000)⟩⟩]
def state47 : List Endpoint := [⟨79, true, (49979/500000)⟩, ⟨46, true, (141/800)⟩, ⟨789, true, (70581/500000)⟩, ⟨479, true, (14053/100000)⟩, ⟨137, true, (150589/1000000)⟩, ⟨127, true, (158803/1000000)⟩, ⟨13, true, (108919/1000000)⟩, ⟨589, true, (144081/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 92, [109, 61, 101, 33, 38, 110, 86], ⟨267, true, (109497/1000000)⟩⟩, ⟨.polynomial 93, [110, 61, 101, 34, 15, 111, 87], ⟨269, true, (77991/500000)⟩⟩, ⟨.polynomial 16, [102, 36, 28, 15, 32, 108, 83], ⟨36, true, (129091/1000000)⟩⟩, ⟨.polynomial 17, [31, 15, 113, 28, 30, 109, 94], ⟨568, true, (83201/500000)⟩⟩, ⟨.polynomial 19, [114, 27, 64, 110, 30, 16, 95], ⟨689, true, (176297/1000000)⟩⟩, ⟨.polynomial 20, [20, 18, 105, 112, 24, 111, 86], ⟨136, true, (155561/1000000)⟩⟩, ⟨.polynomial 78, [65, 115, 26, 112, 108, 48, 61], ⟨268, true, (52843/500000)⟩⟩, ⟨.polynomial 21, [103, 24, 100, 28, 66, 106, 83], ⟨478, true, (80529/500000)⟩⟩]
def state48 : List Endpoint := [⟨478, true, (80529/500000)⟩, ⟨268, true, (52843/500000)⟩, ⟨136, true, (155561/1000000)⟩, ⟨689, true, (176297/1000000)⟩, ⟨568, true, (83201/500000)⟩, ⟨36, true, (129091/1000000)⟩, ⟨269, true, (77991/500000)⟩, ⟨267, true, (109497/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨478, true, (80529/500000)⟩, ⟨268, true, (52843/500000)⟩, ⟨136, true, (155561/1000000)⟩, ⟨689, true, (176297/1000000)⟩, ⟨568, true, (83201/500000)⟩, ⟨36, true, (129091/1000000)⟩, ⟨269, true, (77991/500000)⟩, ⟨267, true, (109497/1000000)⟩, ⟨79, true, (49979/500000)⟩, ⟨46, true, (141/800)⟩, ⟨789, true, (70581/500000)⟩, ⟨479, true, (14053/100000)⟩, ⟨137, true, (150589/1000000)⟩, ⟨127, true, (158803/1000000)⟩, ⟨13, true, (108919/1000000)⟩, ⟨589, true, (144081/1000000)⟩, ⟨259, true, (219049/1000000)⟩, ⟨489, true, (7407/50000)⟩, ⟨145, true, (134837/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨239, true, (34849/250000)⟩, ⟨169, true, (326953/1000000)⟩, ⟨378, true, (326543/1000000)⟩, ⟨349, true, (454881/1000000)⟩, ⟨347, true, (183927/500000)⟩, ⟨146, false, (143457/250000)⟩, ⟨245, true, (183787/500000)⟩, ⟨45, true, (165179/500000)⟩, ⟨34, true, (210591/500000)⟩, ⟨67, true, (132667/1000000)⟩, ⟨37, true, (195167/1000000)⟩, ⟨578, true, (193097/1000000)⟩, ⟨27, true, (173177/1000000)⟩, ⟨26, true, (84097/500000)⟩, ⟨126, true, (206017/1000000)⟩, ⟨456, false, (177887/500000)⟩, ⟨368, true, (130149/1000000)⟩, ⟨69, false, (598703/1000000)⟩, ⟨457, true, (72179/500000)⟩, ⟨179, true, (26051/200000)⟩, ⟨467, true, (38743/250000)⟩, ⟨134, false, (86617/100000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 26, 29, 30, 32, 33, 37, 40, 43, 44, 45, 47, 49, 50, 51, 52, 55, 56, 57, 61, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 89, [26, 39, 70, 13, 16, 69, 54], ⟨157, true, (95621/1000000)⟩⟩, ⟨.polynomial 27, [81, 84, 89, 2, 90, 69, 65], ⟨168, true, (148807/1000000)⟩⟩, ⟨.polynomial 28, [30, 68, 90, 24, 16, 2, 43], ⟨78, true, (5333/31250)⟩⟩, ⟨.polynomial 30, [36, 12, 82], ⟨24, true, (109361/250000)⟩⟩, ⟨.polynomial 79, [37, 87, 5], ⟨28, true, (2293/6250)⟩⟩, ⟨.polynomial 31, [10, 88, 41], ⟨38, true, (4403/12500)⟩⟩, ⟨.polynomial 32, [36, 14, 78], ⟨39, true, (621/1600)⟩⟩, ⟨.polynomial 33, [94, 15, 18], ⟨49, true, (20843/62500)⟩⟩]
def state49 : List Endpoint := [⟨49, true, (20843/62500)⟩, ⟨39, true, (621/1600)⟩, ⟨38, true, (4403/12500)⟩, ⟨28, true, (2293/6250)⟩, ⟨24, true, (109361/250000)⟩, ⟨78, true, (5333/31250)⟩, ⟨168, true, (148807/1000000)⟩, ⟨157, true, (95621/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 80, [37, 16, 73], ⟨69, true, (521/1600)⟩⟩, ⟨.polynomial 35, [6, 17, 19], ⟨89, true, (6434/15625)⟩⟩, ⟨.polynomial 94, [89, 17, 50], ⟨247, true, (357469/1000000)⟩⟩, ⟨.polynomial 41, [80, 11, 77], ⟨148, true, (173529/500000)⟩⟩, ⟨.polynomial 42, [11, 43, 78], ⟨158, true, (190859/500000)⟩⟩, ⟨.polynomial 83, [34, 38], ⟨149, true, (35889/250000)⟩⟩, ⟨.polynomial 90, [54, 49], ⟨567, true, (25269/250000)⟩⟩, ⟨.polynomial 47, [34], ⟨123, true, (109421/1000000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (109421/1000000)⟩, ⟨567, true, (25269/250000)⟩, ⟨149, true, (35889/250000)⟩, ⟨158, true, (190859/500000)⟩, ⟨148, true, (173529/500000)⟩, ⟨247, true, (357469/1000000)⟩, ⟨89, true, (6434/15625)⟩, ⟨69, true, (521/1600)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 48, [34], ⟨134, false, (865163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [79, 18, 100, 50, 44, 43, 88], ⟨456, true, (182661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 19, 101, 51, 106, 98, 6], ⟨146, true, (91909/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 20, 102, 52, 106, 8, 19], ⟨467, true, (3921/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [82, 21, 103, 53, 105, 33, 86], ⟨167, true, (103839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [80, 57, 104, 26, 13, 44, 38], ⟨469, true, (48991/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [80, 60, 108, 109, 105, 90, 26], ⟨678, true, (103831/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [65, 8, 52, 109, 107, 90, 44], ⟨179, true, (130371/1000000)⟩⟩]
def state51 : List Endpoint := [⟨179, true, (130371/1000000)⟩, ⟨678, true, (103831/1000000)⟩, ⟨469, true, (48991/200000)⟩, ⟨167, true, (103839/1000000)⟩, ⟨467, true, (3921/25000)⟩, ⟨146, true, (91909/250000)⟩, ⟨456, true, (182661/1000000)⟩, ⟨134, false, (865163/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [80, 55, 21, 110, 83, 75], ⟨378, false, (116503/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 90, 33, 54, 52, 7, 95], ⟨457, true, (144839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [81, 7, 60, 105, 87, 83, 110], ⟨69, false, (74801/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [82, 8, 61, 106, 46, 103], ⟨346, true, (120031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [83, 9, 62, 107, 81, 75], ⟨169, false, (473819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [72, 9, 36, 108, 118, 117, 114], ⟨16, true, (25601/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [73, 10, 37, 109, 111, 105, 52], ⟨368, true, (130331/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 33, 3, 83, 75], ⟨456, false, (71101/200000)⟩⟩]
def state52 : List Endpoint := [⟨456, false, (71101/200000)⟩, ⟨368, true, (130331/1000000)⟩, ⟨16, true, (25601/200000)⟩, ⟨169, false, (473819/1000000)⟩, ⟨346, true, (120031/1000000)⟩, ⟨69, false, (74801/125000)⟩, ⟨457, true, (144839/1000000)⟩, ⟨378, false, (116503/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 101, 44, 56, 15], ⟨347, false, (310787/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 13, 107, 5, 17, 113, 46], ⟨126, true, (206421/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 108, 124, 66, 29], ⟨26, true, (1063/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [60, 14, 15, 104, 111, 37], ⟨137, true, (37699/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [84, 102, 36, 105, 32, 125, 31], ⟨27, true, (34933/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 102, 13, 16, 21, 119, 57], ⟨237, true, (10639/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 103, 14, 17, 25, 42, 53], ⟨578, true, (39373/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [85, 49, 15, 105, 53, 33, 32], ⟨37, true, (195917/1000000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (195917/1000000)⟩, ⟨578, true, (39373/200000)⟩, ⟨237, true, (10639/100000)⟩, ⟨27, true, (34933/200000)⟩, ⟨137, true, (37699/250000)⟩, ⟨26, true, (1063/6250)⟩, ⟨126, true, (206421/1000000)⟩, ⟨347, false, (310787/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨37, true, (195917/1000000)⟩, ⟨578, true, (39373/200000)⟩, ⟨237, true, (10639/100000)⟩, ⟨27, true, (34933/200000)⟩, ⟨137, true, (37699/250000)⟩, ⟨26, true, (1063/6250)⟩, ⟨126, true, (206421/1000000)⟩, ⟨456, false, (71101/200000)⟩, ⟨368, true, (130331/1000000)⟩, ⟨16, true, (25601/200000)⟩, ⟨346, true, (120031/1000000)⟩, ⟨69, false, (74801/125000)⟩, ⟨457, true, (144839/1000000)⟩, ⟨179, true, (130371/1000000)⟩, ⟨678, true, (103831/1000000)⟩, ⟨469, true, (48991/200000)⟩, ⟨167, true, (103839/1000000)⟩, ⟨467, true, (3921/25000)⟩, ⟨456, true, (182661/1000000)⟩, ⟨134, false, (865163/1000000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨567, true, (25269/250000)⟩, ⟨149, true, (35889/250000)⟩, ⟨148, true, (173529/500000)⟩, ⟨89, true, (6434/15625)⟩, ⟨69, true, (521/1600)⟩, ⟨78, true, (5333/31250)⟩, ⟨168, true, (148807/1000000)⟩, ⟨157, true, (95621/1000000)⟩, ⟨268, true, (52843/500000)⟩, ⟨136, true, (155561/1000000)⟩, ⟨689, true, (176297/1000000)⟩, ⟨36, true, (129091/1000000)⟩, ⟨269, true, (77991/500000)⟩, ⟨79, true, (49979/500000)⟩, ⟨46, true, (141/800)⟩, ⟨789, true, (70581/500000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 30, 31, 37, 38, 39, 41, 42, 43, 45, 46, 48, 49, 50, 59, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [42, 36, 13, 62, 9, 79, 25], ⟨67, true, (66539/500000)⟩⟩, ⟨.polynomial 49, [6, 36, 76], ⟨24, true, (43933/100000)⟩⟩, ⟨.polynomial 91, [7, 81, 31], ⟨28, true, (184383/500000)⟩⟩, ⟨.polynomial 84, [35, 38, 13], ⟨34, true, (106343/250000)⟩⟩, ⟨.polynomial 50, [59, 83, 12], ⟨36, false, (160243/500000)⟩⟩, ⟨.polynomial 51, [5, 39, 73], ⟨39, true, (3111/8000)⟩⟩, ⟨.polynomial 52, [89, 88, 18], ⟨45, true, (330839/1000000)⟩⟩, ⟨.polynomial 53, [89, 6, 28], ⟨56, true, (163577/500000)⟩⟩]
def state54 : List Endpoint := [⟨56, true, (163577/500000)⟩, ⟨45, true, (330839/1000000)⟩, ⟨39, true, (3111/8000)⟩, ⟨36, false, (160243/500000)⟩, ⟨34, true, (106343/250000)⟩, ⟨28, true, (184383/500000)⟩, ⟨24, true, (43933/100000)⟩, ⟨67, true, (66539/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 54, [90, 34, 9], ⟨58, true, (460521/1000000)⟩⟩, ⟨.polynomial 55, [8, 43, 70], ⟨69, true, (81509/250000)⟩⟩, ⟨.polynomial 56, [85, 83, 28], ⟨245, true, (368661/1000000)⟩⟩, ⟨.polynomial 57, [62, 86, 17], ⟨146, false, (35839/62500)⟩⟩, ⟨.polynomial 58, [87, 45, 27], ⟨249, true, (493937/1000000)⟩⟩, ⟨.polynomial 59, [23, 83, 30], ⟨347, true, (369871/1000000)⟩⟩, ⟨.polynomial 60, [24, 83, 29], ⟨349, true, (228993/500000)⟩⟩, ⟨.polynomial 61, [45, 23, 42], ⟨138, true, (434699/1000000)⟩⟩]
def state55 : List Endpoint := [⟨138, true, (434699/1000000)⟩, ⟨349, true, (228993/500000)⟩, ⟨347, true, (369871/1000000)⟩, ⟨249, true, (493937/1000000)⟩, ⟨146, false, (35839/62500)⟩, ⟨245, true, (368661/1000000)⟩, ⟨69, true, (81509/250000)⟩, ⟨58, true, (460521/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 62, [20, 84, 29], ⟨139, true, (374167/1000000)⟩⟩, ⟨.polynomial 63, [87, 25, 31], ⟨378, true, (163581/500000)⟩⟩, ⟨.polynomial 64, [26, 87, 49], ⟨389, true, (99907/250000)⟩⟩, ⟨.polynomial 66, [47, 20, 81], ⟨158, true, (192743/500000)⟩⟩, ⟨.polynomial 67, [36, 33, 81], ⟨169, true, (32721/100000)⟩⟩, ⟨.polynomial 85, [107, 90, 15, 99, 16], ⟨239, true, (17479/125000)⟩⟩, ⟨.polynomial 9, [59, 45, 98, 93, 41], ⟨248, true, (59247/500000)⟩⟩, ⟨.polynomial 87, [12, 45, 99, 89, 73], ⟨145, true, (135297/1000000)⟩⟩]
def state56 : List Endpoint := [⟨145, true, (135297/1000000)⟩, ⟨248, true, (59247/500000)⟩, ⟨239, true, (17479/125000)⟩, ⟨169, true, (32721/100000)⟩, ⟨158, true, (192743/500000)⟩, ⟨389, true, (99907/250000)⟩, ⟨378, true, (163581/500000)⟩, ⟨139, true, (374167/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 69, [91, 46, 90, 47, 64], ⟨489, true, (37277/250000)⟩⟩, ⟨.polynomial 70, [18, 88, 66, 91, 65], ⟨59, true, (66553/500000)⟩⟩, ⟨.polynomial 88, [15, 89, 100, 92, 66], ⟨259, true, (10969/50000)⟩⟩, ⟨.polynomial 71, [94, 90, 93, 7, 67], ⟨589, true, (72711/500000)⟩⟩, ⟨.polynomial 10, [113, 100, 112, 48, 79], ⟨13, true, (2723/25000)⟩⟩, ⟨.polynomial 72, [105, 45, 35, 94, 17], ⟨127, true, (159151/1000000)⟩⟩, ⟨.polynomial 95, [102, 46, 60, 95, 18], ⟨137, true, (150903/1000000)⟩⟩, ⟨.polynomial 73, [17, 5, 99, 24, 16, 113, 87], ⟨479, true, (70643/500000)⟩⟩]
def state57 : List Endpoint := [⟨479, true, (70643/500000)⟩, ⟨137, true, (150903/1000000)⟩, ⟨127, true, (159151/1000000)⟩, ⟨13, true, (2723/25000)⟩, ⟨589, true, (72711/500000)⟩, ⟨259, true, (10969/50000)⟩, ⟨59, true, (66553/500000)⟩, ⟨489, true, (37277/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 75, [14, 6, 13, 114, 100, 23, 88], ⟨789, true, (142379/1000000)⟩⟩, ⟨.polynomial 14, [105, 112, 56, 65, 104, 42, 79], ⟨46, true, (177563/1000000)⟩⟩, ⟨.polynomial 76, [97, 117, 56, 116, 100, 115, 74], ⟨79, true, (100159/1000000)⟩⟩, ⟨.polynomial 92, [113, 61, 105, 32, 37, 114, 90], ⟨267, true, (55221/500000)⟩⟩, ⟨.polynomial 93, [114, 60, 105, 33, 14, 115, 91], ⟨269, true, (39349/250000)⟩⟩, ⟨.polynomial 16, [106, 35, 27, 74, 31, 112, 87], ⟨36, true, (64903/500000)⟩⟩, ⟨.polynomial 17, [30, 15, 117, 27, 29, 113, 98], ⟨568, true, (167941/1000000)⟩⟩, ⟨.polynomial 19, [118, 26, 63, 114, 29, 16, 99], ⟨689, true, (11129/62500)⟩⟩]
def state58 : List Endpoint := [⟨689, true, (11129/62500)⟩, ⟨568, true, (167941/1000000)⟩, ⟨36, true, (64903/500000)⟩, ⟨269, true, (39349/250000)⟩, ⟨267, true, (55221/500000)⟩, ⟨79, true, (100159/1000000)⟩, ⟨46, true, (177563/1000000)⟩, ⟨789, true, (142379/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨689, true, (11129/62500)⟩, ⟨568, true, (167941/1000000)⟩, ⟨36, true, (64903/500000)⟩, ⟨269, true, (39349/250000)⟩, ⟨267, true, (55221/500000)⟩, ⟨79, true, (100159/1000000)⟩, ⟨46, true, (177563/1000000)⟩, ⟨789, true, (142379/1000000)⟩, ⟨479, true, (70643/500000)⟩, ⟨137, true, (150903/1000000)⟩, ⟨127, true, (159151/1000000)⟩, ⟨13, true, (2723/25000)⟩, ⟨589, true, (72711/500000)⟩, ⟨259, true, (10969/50000)⟩, ⟨489, true, (37277/250000)⟩, ⟨145, true, (135297/1000000)⟩, ⟨239, true, (17479/125000)⟩, ⟨169, true, (32721/100000)⟩, ⟨389, true, (99907/250000)⟩, ⟨378, true, (163581/500000)⟩, ⟨139, true, (374167/1000000)⟩, ⟨138, true, (434699/1000000)⟩, ⟨349, true, (228993/500000)⟩, ⟨347, true, (369871/1000000)⟩, ⟨146, false, (35839/62500)⟩, ⟨245, true, (368661/1000000)⟩, ⟨45, true, (330839/1000000)⟩, ⟨34, true, (106343/250000)⟩, ⟨67, true, (66539/500000)⟩, ⟨37, true, (195917/1000000)⟩, ⟨578, true, (39373/200000)⟩, ⟨27, true, (34933/200000)⟩, ⟨26, true, (1063/6250)⟩, ⟨126, true, (206421/1000000)⟩, ⟨456, false, (71101/200000)⟩, ⟨368, true, (130331/1000000)⟩, ⟨69, false, (74801/125000)⟩, ⟨457, true, (144839/1000000)⟩, ⟨179, true, (130371/1000000)⟩, ⟨467, true, (3921/25000)⟩, ⟨134, false, (865163/1000000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨148, true, (173529/500000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨56, false, (291099/500000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 33, 36, 39, 40, 41, 43, 45, 46, 47, 48, 51, 52, 53, 57, 59, 60, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 20, [17, 43, 75, 82, 20, 81, 56], ⟨136, true, (77829/500000)⟩⟩, ⟨.polynomial 78, [43, 85, 22, 82, 78, 34, 41], ⟨268, true, (106223/1000000)⟩⟩, ⟨.polynomial 21, [73, 20, 70, 24, 44, 76, 53], ⟨478, true, (2537/15625)⟩⟩, ⟨.polynomial 89, [28, 41, 75, 13, 16, 74, 59], ⟨157, true, (47953/500000)⟩⟩, ⟨.polynomial 27, [86, 89, 94, 2, 95, 74, 70], ⟨168, true, (4657/31250)⟩⟩, ⟨.polynomial 28, [32, 73, 95, 24, 16, 2, 45], ⟨78, true, (17167/100000)⟩⟩, ⟨.polynomial 30, [38, 12, 87], ⟨24, true, (440643/1000000)⟩⟩, ⟨.polynomial 79, [39, 92, 5], ⟨28, true, (369303/1000000)⟩⟩]
def state59 : List Endpoint := [⟨28, true, (369303/1000000)⟩, ⟨24, true, (440643/1000000)⟩, ⟨78, true, (17167/100000)⟩, ⟨168, true, (4657/31250)⟩, ⟨157, true, (47953/500000)⟩, ⟨478, true, (2537/15625)⟩, ⟨268, true, (106223/1000000)⟩, ⟨136, true, (77829/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 31, [10, 93, 43], ⟨38, true, (353137/1000000)⟩⟩, ⟨.polynomial 32, [38, 14, 83], ⟨39, true, (97269/250000)⟩⟩, ⟨.polynomial 33, [99, 15, 18], ⟨49, true, (66889/200000)⟩⟩, ⟨.polynomial 80, [39, 16, 78], ⟨69, true, (326237/1000000)⟩⟩, ⟨.polynomial 35, [6, 17, 19], ⟨89, true, (6472/15625)⟩⟩, ⟨.polynomial 94, [94, 17, 52], ⟨247, true, (180141/500000)⟩⟩, ⟨.polynomial 41, [85, 11, 82], ⟨148, true, (21773/62500)⟩⟩, ⟨.polynomial 42, [11, 45, 83], ⟨158, true, (385771/1000000)⟩⟩]
def state60 : List Endpoint := [⟨158, true, (385771/1000000)⟩, ⟨148, true, (21773/62500)⟩, ⟨247, true, (180141/500000)⟩, ⟨89, true, (6472/15625)⟩, ⟨69, true, (326237/1000000)⟩, ⟨49, true, (66889/200000)⟩, ⟨39, true, (97269/250000)⟩, ⟨38, true, (353137/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 83, [33, 40], ⟨149, true, (71899/500000)⟩⟩, ⟨.polynomial 90, [56, 51], ⟨567, true, (1599/15625)⟩⟩, ⟨.polynomial 48, [33], ⟨134, false, (864703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 17, 104, 51, 45, 44, 92], ⟨456, true, (45789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 18, 105, 52, 110, 102, 5], ⟨146, true, (184129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 19, 106, 53, 110, 7, 18], ⟨467, true, (6317/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [86, 20, 107, 54, 109, 32, 90], ⟨167, true, (12987/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [84, 58, 108, 25, 12, 45, 37], ⟨469, true, (61587/250000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (61587/250000)⟩, ⟨167, true, (12987/125000)⟩, ⟨467, true, (6317/40000)⟩, ⟨146, true, (184129/500000)⟩, ⟨456, true, (45789/250000)⟩, ⟨134, false, (864703/1000000)⟩, ⟨567, true, (1599/15625)⟩, ⟨149, true, (71899/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [84, 61, 112, 113, 109, 94, 25], ⟨678, true, (52029/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [69, 7, 53, 113, 111, 94, 42], ⟨179, true, (32603/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [84, 56, 20, 114, 87, 79], ⟨378, false, (46591/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [63, 94, 32, 55, 53, 7, 99], ⟨457, true, (145053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [85, 7, 61, 109, 91, 87, 114], ⟨69, false, (299127/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [86, 8, 62, 110, 72, 107], ⟨346, true, (120109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [87, 9, 63, 111, 85, 79], ⟨169, false, (18951/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [76, 9, 35, 112, 122, 121, 118], ⟨16, true, (128307/1000000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (128307/1000000)⟩, ⟨169, false, (18951/40000)⟩, ⟨346, true, (120109/1000000)⟩, ⟨69, false, (299127/500000)⟩, ⟨457, true, (145053/1000000)⟩, ⟨378, false, (46591/100000)⟩, ⟨179, true, (32603/250000)⟩, ⟨678, true, (52029/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [77, 10, 36, 113, 115, 109, 51], ⟨368, true, (130429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 12, 32, 3, 87, 79], ⟨456, false, (71077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [15, 105, 43, 57, 15], ⟨347, false, (388/625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 13, 111, 5, 76, 117, 45], ⟨126, true, (25827/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 112, 128, 67, 28], ⟨26, true, (85507/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [61, 14, 15, 108, 115, 36], ⟨137, true, (150987/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [62, 15, 16, 109, 84, 4], ⟨457, false, (138697/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [89, 107, 36, 110, 32, 130, 31], ⟨27, true, (10963/62500)⟩⟩]
def state63 : List Endpoint := [⟨27, true, (10963/62500)⟩, ⟨457, false, (138697/500000)⟩, ⟨137, true, (150987/1000000)⟩, ⟨26, true, (85507/500000)⟩, ⟨126, true, (25827/125000)⟩, ⟨347, false, (388/625)⟩, ⟨456, false, (71077/200000)⟩, ⟨368, true, (130429/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨27, true, (10963/62500)⟩, ⟨457, false, (138697/500000)⟩, ⟨137, true, (150987/1000000)⟩, ⟨26, true, (85507/500000)⟩, ⟨126, true, (25827/125000)⟩, ⟨456, false, (71077/200000)⟩, ⟨368, true, (130429/1000000)⟩, ⟨16, true, (128307/1000000)⟩, ⟨169, false, (18951/40000)⟩, ⟨346, true, (120109/1000000)⟩, ⟨69, false, (299127/500000)⟩, ⟨457, true, (145053/1000000)⟩, ⟨179, true, (32603/250000)⟩, ⟨678, true, (52029/500000)⟩, ⟨469, true, (61587/250000)⟩, ⟨167, true, (12987/125000)⟩, ⟨467, true, (6317/40000)⟩, ⟨456, true, (45789/250000)⟩, ⟨134, false, (864703/1000000)⟩, ⟨567, true, (1599/15625)⟩, ⟨149, true, (71899/500000)⟩, ⟨158, true, (385771/1000000)⟩, ⟨148, true, (21773/62500)⟩, ⟨89, true, (6472/15625)⟩, ⟨69, true, (326237/1000000)⟩, ⟨39, true, (97269/250000)⟩, ⟨38, true, (353137/1000000)⟩, ⟨78, true, (17167/100000)⟩, ⟨168, true, (4657/31250)⟩, ⟨157, true, (47953/500000)⟩, ⟨268, true, (106223/1000000)⟩, ⟨136, true, (77829/500000)⟩, ⟨689, true, (11129/62500)⟩, ⟨568, true, (167941/1000000)⟩, ⟨36, true, (64903/500000)⟩, ⟨269, true, (39349/250000)⟩, ⟨79, true, (100159/1000000)⟩, ⟨46, true, (177563/1000000)⟩, ⟨789, true, (142379/1000000)⟩, ⟨13, true, (2723/25000)⟩, ⟨589, true, (72711/500000)⟩, ⟨239, true, (17479/125000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 52, 56, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 66, 12, 15, 42, 83, 41], ⟨237, true, (106493/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 67, 13, 16, 22, 34, 41], ⟨578, true, (497/2500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [49, 40, 14, 69, 41, 28, 27], ⟨37, true, (196243/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [50, 41, 15, 70, 10, 87, 27], ⟨67, true, (133293/1000000)⟩⟩, ⟨.polynomial 49, [7, 41, 84], ⟨24, true, (441577/1000000)⟩⟩, ⟨.polynomial 91, [8, 89, 35], ⟨28, true, (370237/1000000)⟩⟩, ⟨.polynomial 84, [40, 43, 15], ⟨34, true, (213739/500000)⟩⟩, ⟨.polynomial 50, [67, 91, 13], ⟨36, false, (80097/250000)⟩⟩]
def state64 : List Endpoint := [⟨36, false, (80097/250000)⟩, ⟨34, true, (213739/500000)⟩, ⟨28, true, (370237/1000000)⟩, ⟨24, true, (441577/1000000)⟩, ⟨67, true, (133293/1000000)⟩, ⟨37, true, (196243/1000000)⟩, ⟨578, true, (497/2500)⟩, ⟨237, true, (106493/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [5, 44, 81], ⟨39, true, (194701/500000)⟩⟩, ⟨.polynomial 52, [97, 96, 20], ⟨45, true, (331053/1000000)⟩⟩, ⟨.polynomial 53, [97, 6, 29], ⟨56, true, (328629/1000000)⟩⟩, ⟨.polynomial 54, [98, 38, 9], ⟨58, true, (46347/100000)⟩⟩, ⟨.polynomial 55, [8, 48, 78], ⟨69, true, (81613/250000)⟩⟩, ⟨.polynomial 56, [93, 91, 30], ⟨245, true, (92289/250000)⟩⟩, ⟨.polynomial 57, [70, 94, 18], ⟨146, false, (573229/1000000)⟩⟩, ⟨.polynomial 58, [95, 50, 29], ⟨249, true, (62093/125000)⟩⟩]
def state65 : List Endpoint := [⟨249, true, (62093/125000)⟩, ⟨146, false, (573229/1000000)⟩, ⟨245, true, (92289/250000)⟩, ⟨69, true, (81613/250000)⟩, ⟨58, true, (46347/100000)⟩, ⟨56, true, (328629/1000000)⟩, ⟨45, true, (331053/1000000)⟩, ⟨39, true, (194701/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 59, [25, 91, 32], ⟨347, true, (185517/500000)⟩⟩, ⟨.polynomial 60, [26, 91, 31], ⟨349, true, (459457/1000000)⟩⟩, ⟨.polynomial 61, [49, 24, 46], ⟨138, true, (435111/1000000)⟩⟩, ⟨.polynomial 62, [21, 92, 31], ⟨139, true, (374399/1000000)⟩⟩, ⟨.polynomial 63, [95, 26, 33], ⟨378, true, (327487/1000000)⟩⟩, ⟨.polynomial 64, [27, 95, 53], ⟨389, true, (401493/1000000)⟩⟩, ⟨.polynomial 66, [51, 20, 89], ⟨158, true, (193853/500000)⟩⟩, ⟨.polynomial 67, [38, 35, 89], ⟨169, true, (81827/250000)⟩⟩]
def state66 : List Endpoint := [⟨169, true, (81827/250000)⟩, ⟨158, true, (193853/500000)⟩, ⟨389, true, (401493/1000000)⟩, ⟨378, true, (327487/1000000)⟩, ⟨139, true, (374399/1000000)⟩, ⟨138, true, (435111/1000000)⟩, ⟨349, true, (459457/1000000)⟩, ⟨347, true, (185517/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 85, [115, 98, 15, 107, 16], ⟨239, true, (35007/250000)⟩⟩, ⟨.polynomial 9, [68, 47, 106, 101, 43], ⟨248, true, (118723/1000000)⟩⟩, ⟨.polynomial 87, [12, 46, 107, 97, 81], ⟨145, true, (135481/1000000)⟩⟩, ⟨.polynomial 69, [99, 47, 98, 49, 72], ⟨489, true, (149579/1000000)⟩⟩, ⟨.polynomial 70, [18, 96, 74, 99, 73], ⟨59, true, (133171/1000000)⟩⟩, ⟨.polynomial 88, [15, 97, 108, 100, 74], ⟨259, true, (21953/100000)⟩⟩, ⟨.polynomial 71, [102, 98, 101, 7, 75], ⟨589, true, (9131/62500)⟩⟩, ⟨.polynomial 72, [112, 46, 35, 101, 16], ⟨127, true, (79653/500000)⟩⟩]
def state67 : List Endpoint := [⟨127, true, (79653/500000)⟩, ⟨589, true, (9131/62500)⟩, ⟨259, true, (21953/100000)⟩, ⟨59, true, (133171/1000000)⟩, ⟨489, true, (149579/1000000)⟩, ⟨145, true, (135481/1000000)⟩, ⟨248, true, (118723/1000000)⟩, ⟨239, true, (35007/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 95, [109, 47, 63, 102, 17], ⟨137, true, (151039/1000000)⟩⟩, ⟨.polynomial 73, [16, 4, 106, 23, 15, 120, 94], ⟨479, true, (141673/1000000)⟩⟩, ⟨.polynomial 75, [13, 5, 12, 121, 107, 22, 95], ⟨789, true, (142969/1000000)⟩⟩, ⟨.polynomial 14, [112, 119, 57, 69, 111, 42, 86], ⟨46, true, (22277/125000)⟩⟩, ⟨.polynomial 76, [104, 124, 56, 123, 107, 122, 81], ⟨79, true, (12529/125000)⟩⟩, ⟨.polynomial 92, [120, 64, 112, 31, 36, 121, 97], ⟨267, true, (22177/200000)⟩⟩, ⟨.polynomial 93, [121, 61, 112, 32, 13, 122, 98], ⟨269, true, (158097/1000000)⟩⟩, ⟨.polynomial 16, [113, 34, 26, 82, 30, 119, 94], ⟨36, true, (26031/200000)⟩⟩]
def state68 : List Endpoint := [⟨36, true, (26031/200000)⟩, ⟨269, true, (158097/1000000)⟩, ⟨267, true, (22177/200000)⟩, ⟨79, true, (12529/125000)⟩, ⟨46, true, (22277/125000)⟩, ⟨789, true, (142969/1000000)⟩, ⟨479, true, (141673/1000000)⟩, ⟨137, true, (151039/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨36, true, (26031/200000)⟩, ⟨269, true, (158097/1000000)⟩, ⟨267, true, (22177/200000)⟩, ⟨79, true, (12529/125000)⟩, ⟨46, true, (22277/125000)⟩, ⟨789, true, (142969/1000000)⟩, ⟨479, true, (141673/1000000)⟩, ⟨137, true, (151039/1000000)⟩, ⟨127, true, (79653/500000)⟩, ⟨589, true, (9131/62500)⟩, ⟨259, true, (21953/100000)⟩, ⟨489, true, (149579/1000000)⟩, ⟨145, true, (135481/1000000)⟩, ⟨248, true, (118723/1000000)⟩, ⟨239, true, (35007/250000)⟩, ⟨169, true, (81827/250000)⟩, ⟨389, true, (401493/1000000)⟩, ⟨378, true, (327487/1000000)⟩, ⟨139, true, (374399/1000000)⟩, ⟨138, true, (435111/1000000)⟩, ⟨349, true, (459457/1000000)⟩, ⟨347, true, (185517/500000)⟩, ⟨249, true, (62093/125000)⟩, ⟨146, false, (573229/1000000)⟩, ⟨245, true, (92289/250000)⟩, ⟨69, true, (81613/250000)⟩, ⟨58, true, (46347/100000)⟩, ⟨56, true, (328629/1000000)⟩, ⟨45, true, (331053/1000000)⟩, ⟨34, true, (213739/500000)⟩, ⟨67, true, (133293/1000000)⟩, ⟨37, true, (196243/1000000)⟩, ⟨578, true, (497/2500)⟩, ⟨27, true, (10963/62500)⟩, ⟨457, false, (138697/500000)⟩, ⟨26, true, (85507/500000)⟩, ⟨126, true, (25827/125000)⟩, ⟨456, false, (71077/200000)⟩, ⟨368, true, (130429/1000000)⟩, ⟨69, false, (299127/500000)⟩, ⟨457, true, (145053/1000000)⟩, ⟨179, true, (32603/250000)⟩, ⟨467, true, (6317/40000)⟩, ⟨134, false, (864703/1000000)⟩, ⟨148, true, (21773/62500)⟩, ⟨89, true, (6472/15625)⟩, ⟨13, true, (2723/25000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨49, false, (195711924153/250000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨29, false, (4425862523/7812500000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 37, 38, 40, 41, 43, 44, 45, 46, 50, 51, 52, 56, 58, 62, 63, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 17, [27, 13, 89, 24, 26, 85, 70], ⟨568, true, (2637/15625)⟩⟩, ⟨.polynomial 19, [90, 23, 46, 86, 26, 14, 71], ⟨689, true, (3579/20000)⟩⟩, ⟨.polynomial 20, [17, 50, 81, 88, 20, 87, 62], ⟨136, true, (31139/200000)⟩⟩, ⟨.polynomial 78, [47, 91, 22, 88, 84, 39, 46], ⟨268, true, (53243/500000)⟩⟩, ⟨.polynomial 21, [79, 20, 76, 24, 48, 82, 59], ⟨478, true, (32599/200000)⟩⟩, ⟨.polynomial 89, [29, 46, 81, 13, 15, 80, 65], ⟨157, true, (9603/100000)⟩⟩, ⟨.polynomial 27, [92, 95, 100, 2, 101, 80, 76], ⟨168, true, (149131/1000000)⟩⟩, ⟨.polynomial 28, [36, 79, 101, 24, 53, 2, 50], ⟨78, true, (43043/250000)⟩⟩]
def state69 : List Endpoint := [⟨78, true, (43043/250000)⟩, ⟨168, true, (149131/1000000)⟩, ⟨157, true, (9603/100000)⟩, ⟨478, true, (32599/200000)⟩, ⟨268, true, (53243/500000)⟩, ⟨136, true, (31139/200000)⟩, ⟨689, true, (3579/20000)⟩, ⟨568, true, (2637/15625)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 30, [43, 12, 93], ⟨24, true, (44223/100000)⟩⟩, ⟨.polynomial 79, [44, 98, 5], ⟨28, true, (741/2000)⟩⟩, ⟨.polynomial 31, [10, 99, 48], ⟨38, true, (22099/62500)⟩⟩, ⟨.polynomial 32, [42, 14, 89], ⟨39, true, (15579/40000)⟩⟩, ⟨.polynomial 33, [105, 15, 18], ⟨49, true, (66981/200000)⟩⟩, ⟨.polynomial 80, [43, 16, 84], ⟨69, true, (13061/40000)⟩⟩, ⟨.polynomial 35, [6, 17, 19], ⟨89, true, (415373/1000000)⟩⟩, ⟨.polynomial 94, [100, 17, 57], ⟨247, true, (36181/100000)⟩⟩]
def state70 : List Endpoint := [⟨247, true, (36181/100000)⟩, ⟨89, true, (415373/1000000)⟩, ⟨69, true, (13061/40000)⟩, ⟨49, true, (66981/200000)⟩, ⟨39, true, (15579/40000)⟩, ⟨38, true, (22099/62500)⟩, ⟨28, true, (741/2000)⟩, ⟨24, true, (44223/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 41, [91, 11, 88], ⟨148, true, (69799/200000)⟩⟩, ⟨.polynomial 42, [11, 49, 89], ⟨158, true, (38783/100000)⟩⟩, ⟨.polynomial 83, [33, 41], ⟨149, true, (143903/1000000)⟩⟩, ⟨.polynomial 90, [61, 56], ⟨567, true, (51531/500000)⟩⟩, ⟨.polynomial 48, [32], ⟨134, false, (864519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [91, 106, 25, 56, 90, 85], ⟨56, false, (582183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 18, 111, 57, 50, 46, 99], ⟨456, true, (183389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 19, 112, 58, 117, 109, 6], ⟨146, true, (184281/500000)⟩⟩]
def state71 : List Endpoint := [⟨146, true, (184281/500000)⟩, ⟨456, true, (183389/1000000)⟩, ⟨56, false, (582183/1000000)⟩, ⟨134, false, (864519/1000000)⟩, ⟨567, true, (51531/500000)⟩, ⟨149, true, (143903/1000000)⟩, ⟨158, true, (38783/100000)⟩, ⟨148, true, (69799/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 20, 113, 59, 117, 8, 19], ⟨467, true, (158481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [93, 21, 114, 60, 116, 33, 97], ⟨167, true, (51961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [91, 64, 115, 26, 13, 46, 37], ⟨469, true, (12351/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [91, 67, 119, 120, 116, 101, 26], ⟨678, true, (5209/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 8, 58, 120, 118, 101, 43], ⟨179, true, (130429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [91, 61, 21, 121, 94, 86], ⟨378, false, (23293/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [69, 101, 33, 60, 58, 7, 106], ⟨457, true, (145149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [92, 7, 67, 116, 98, 94, 121], ⟨69, false, (598179/1000000)⟩⟩]
def state72 : List Endpoint := [⟨69, false, (598179/1000000)⟩, ⟨457, true, (145149/1000000)⟩, ⟨378, false, (23293/50000)⟩, ⟨179, true, (130429/1000000)⟩, ⟨678, true, (5209/50000)⟩, ⟨469, true, (12351/50000)⟩, ⟨167, true, (51961/500000)⟩, ⟨467, true, (158481/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨69, false, (598179/1000000)⟩, ⟨457, true, (145149/1000000)⟩, ⟨378, false, (23293/50000)⟩, ⟨179, true, (130429/1000000)⟩, ⟨678, true, (5209/50000)⟩, ⟨469, true, (12351/50000)⟩, ⟨167, true, (51961/500000)⟩, ⟨467, true, (158481/1000000)⟩, ⟨146, true, (184281/500000)⟩, ⟨456, true, (183389/1000000)⟩, ⟨134, false, (864519/1000000)⟩, ⟨567, true, (51531/500000)⟩, ⟨149, true, (143903/1000000)⟩, ⟨158, true, (38783/100000)⟩, ⟨148, true, (69799/200000)⟩, ⟨89, true, (415373/1000000)⟩, ⟨69, true, (13061/40000)⟩, ⟨39, true, (15579/40000)⟩, ⟨38, true, (22099/62500)⟩, ⟨28, true, (741/2000)⟩, ⟨24, true, (44223/100000)⟩, ⟨78, true, (43043/250000)⟩, ⟨168, true, (149131/1000000)⟩, ⟨157, true, (9603/100000)⟩, ⟨478, true, (32599/200000)⟩, ⟨268, true, (53243/500000)⟩, ⟨136, true, (31139/200000)⟩, ⟨689, true, (3579/20000)⟩, ⟨568, true, (2637/15625)⟩, ⟨36, true, (26031/200000)⟩, ⟨269, true, (158097/1000000)⟩, ⟨267, true, (22177/200000)⟩, ⟨79, true, (12529/125000)⟩, ⟨46, true, (22277/125000)⟩, ⟨789, true, (142969/1000000)⟩, ⟨137, true, (151039/1000000)⟩, ⟨127, true, (79653/500000)⟩, ⟨589, true, (9131/62500)⟩, ⟨239, true, (35007/250000)⟩, ⟨378, true, (327487/1000000)⟩, ⟨347, true, (185517/500000)⟩, ⟨146, false, (573229/1000000)⟩, ⟨27, true, (10963/62500)⟩, ⟨457, false, (138697/500000)⟩, ⟨126, true, (25827/125000)⟩, ⟨13, true, (2723/25000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 46, 49, 53, 55, 65, 66, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [60, 8, 44, 82, 47, 79], ⟨346, true, (120147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [61, 9, 45, 83, 59, 53], ⟨169, false, (473753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [50, 9, 33, 84, 94, 93, 90], ⟨16, true, (128449/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 10, 34, 85, 87, 81, 42], ⟨368, true, (130481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [14, 76, 39, 44, 14], ⟨347, false, (1939/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 12, 82, 4, 51, 88, 41], ⟨126, true, (206699/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 13, 83, 5, 63, 49], ⟨456, false, (355291/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [9, 11, 3, 84, 100, 49, 26], ⟨26, true, (85739/500000)⟩⟩]
def state73 : List Endpoint := [⟨26, true, (85739/500000)⟩, ⟨456, false, (355291/1000000)⟩, ⟨126, true, (206699/1000000)⟩, ⟨347, false, (1939/3125)⟩, ⟨368, true, (130481/1000000)⟩, ⟨16, true, (128449/1000000)⟩, ⟨169, false, (473753/1000000)⟩, ⟨346, true, (120147/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [49, 14, 15, 80, 87, 34], ⟨137, true, (37769/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [50, 15, 16, 81, 58, 2], ⟨457, false, (69313/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [63, 79, 34, 82, 30, 102, 29], ⟨27, true, (7031/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [9, 79, 14, 17, 57, 96, 49], ⟨237, true, (106539/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [10, 80, 15, 18, 25, 40, 49], ⟨578, true, (199791/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [64, 47, 16, 82, 58, 31, 30], ⟨37, true, (196393/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [65, 48, 17, 83, 11, 100, 30], ⟨67, true, (26679/200000)⟩⟩, ⟨.polynomial 49, [7, 48, 97], ⟨24, true, (221347/500000)⟩⟩]
def state74 : List Endpoint := [⟨24, true, (221347/500000)⟩, ⟨67, true, (26679/200000)⟩, ⟨37, true, (196393/1000000)⟩, ⟨578, true, (199791/1000000)⟩, ⟨237, true, (106539/1000000)⟩, ⟨27, true, (7031/40000)⟩, ⟨457, false, (69313/250000)⟩, ⟨137, true, (37769/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 91, [8, 102, 41], ⟨28, true, (92741/250000)⟩⟩, ⟨.polynomial 84, [46, 50, 16], ⟨34, true, (214259/500000)⟩⟩, ⟨.polynomial 50, [81, 104, 14], ⟨36, false, (20021/62500)⟩⟩, ⟨.polynomial 51, [5, 51, 94], ⟨39, true, (3117/8000)⟩⟩, ⟨.polynomial 52, [110, 109, 21], ⟨45, true, (331149/1000000)⟩⟩, ⟨.polynomial 53, [110, 6, 32], ⟨56, true, (329457/1000000)⟩⟩, ⟨.polynomial 54, [111, 43, 9], ⟨58, true, (464963/1000000)⟩⟩, ⟨.polynomial 55, [8, 55, 91], ⟨69, true, (326627/1000000)⟩⟩]
def state75 : List Endpoint := [⟨69, true, (326627/1000000)⟩, ⟨58, true, (464963/1000000)⟩, ⟨56, true, (329457/1000000)⟩, ⟨45, true, (331149/1000000)⟩, ⟨39, true, (3117/8000)⟩, ⟨36, false, (20021/62500)⟩, ⟨34, true, (214259/500000)⟩, ⟨28, true, (92741/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 56, [106, 104, 33], ⟨245, true, (369389/1000000)⟩⟩, ⟨.polynomial 57, [85, 107, 19], ⟨146, false, (286573/500000)⟩⟩, ⟨.polynomial 58, [108, 56, 31], ⟨249, true, (498117/1000000)⟩⟩, ⟨.polynomial 59, [26, 104, 34], ⟨347, true, (92907/250000)⟩⟩, ⟨.polynomial 60, [27, 104, 33], ⟨349, true, (460167/1000000)⟩⟩, ⟨.polynomial 61, [55, 25, 51], ⟨138, true, (435307/1000000)⟩⟩, ⟨.polynomial 62, [21, 105, 33], ⟨139, true, (74901/200000)⟩⟩, ⟨.polynomial 63, [108, 27, 35], ⟨378, true, (327661/1000000)⟩⟩]
def state76 : List Endpoint := [⟨378, true, (327661/1000000)⟩, ⟨139, true, (74901/200000)⟩, ⟨138, true, (435307/1000000)⟩, ⟨349, true, (460167/1000000)⟩, ⟨347, true, (92907/250000)⟩, ⟨249, true, (498117/1000000)⟩, ⟨146, false, (286573/500000)⟩, ⟨245, true, (369389/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨378, true, (327661/1000000)⟩, ⟨139, true, (74901/200000)⟩, ⟨138, true, (435307/1000000)⟩, ⟨349, true, (460167/1000000)⟩, ⟨347, true, (92907/250000)⟩, ⟨249, true, (498117/1000000)⟩, ⟨146, false, (286573/500000)⟩, ⟨245, true, (369389/1000000)⟩, ⟨69, true, (326627/1000000)⟩, ⟨58, true, (464963/1000000)⟩, ⟨56, true, (329457/1000000)⟩, ⟨45, true, (331149/1000000)⟩, ⟨39, true, (3117/8000)⟩, ⟨36, false, (20021/62500)⟩, ⟨34, true, (214259/500000)⟩, ⟨28, true, (92741/250000)⟩, ⟨24, true, (221347/500000)⟩, ⟨67, true, (26679/200000)⟩, ⟨37, true, (196393/1000000)⟩, ⟨578, true, (199791/1000000)⟩, ⟨237, true, (106539/1000000)⟩, ⟨27, true, (7031/40000)⟩, ⟨457, false, (69313/250000)⟩, ⟨26, true, (85739/500000)⟩, ⟨456, false, (355291/1000000)⟩, ⟨126, true, (206699/1000000)⟩, ⟨368, true, (130481/1000000)⟩, ⟨16, true, (128449/1000000)⟩, ⟨69, false, (598179/1000000)⟩, ⟨457, true, (145149/1000000)⟩, ⟨179, true, (130429/1000000)⟩, ⟨167, true, (51961/500000)⟩, ⟨467, true, (158481/1000000)⟩, ⟨134, false, (864519/1000000)⟩, ⟨149, true, (143903/1000000)⟩, ⟨148, true, (69799/200000)⟩, ⟨89, true, (415373/1000000)⟩, ⟨78, true, (43043/250000)⟩, ⟨157, true, (9603/100000)⟩, ⟨136, true, (31139/200000)⟩, ⟨689, true, (3579/20000)⟩, ⟨36, true, (26031/200000)⟩, ⟨13, true, (2723/25000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (70634122601/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 35, 38, 39, 42, 44, 46, 47, 53, 55, 58, 59, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 64, [26, 73, 40], ⟨389, true, (402431/1000000)⟩⟩, ⟨.polynomial 66, [39, 20, 67], ⟨158, true, (388821/1000000)⟩⟩, ⟨.polynomial 67, [33, 32, 67], ⟨169, true, (327351/1000000)⟩⟩, ⟨.polynomial 85, [93, 76, 15, 85, 16], ⟨239, true, (28023/200000)⟩⟩, ⟨.polynomial 9, [48, 39, 84, 79, 37], ⟨248, true, (29707/250000)⟩⟩, ⟨.polynomial 87, [12, 39, 85, 75, 61], ⟨145, true, (27113/200000)⟩⟩, ⟨.polynomial 69, [77, 40, 76, 41, 52], ⟨489, true, (74901/500000)⟩⟩, ⟨.polynomial 70, [18, 74, 54, 77, 53], ⟨59, true, (333/2500)⟩⟩]
def state77 : List Endpoint := [⟨59, true, (333/2500)⟩, ⟨489, true, (74901/500000)⟩, ⟨145, true, (27113/200000)⟩, ⟨248, true, (29707/250000)⟩, ⟨239, true, (28023/200000)⟩, ⟨169, true, (327351/1000000)⟩, ⟨158, true, (388821/1000000)⟩, ⟨389, true, (402431/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 88, [15, 75, 86, 78, 54], ⟨259, true, (219601/1000000)⟩⟩, ⟨.polynomial 71, [80, 76, 79, 7, 55], ⟨589, true, (29287/200000)⟩⟩, ⟨.polynomial 72, [90, 41, 35, 79, 16], ⟨127, true, (79687/500000)⟩⟩, ⟨.polynomial 95, [87, 42, 50, 80, 17], ⟨137, true, (75549/500000)⟩⟩, ⟨.polynomial 73, [16, 4, 84, 23, 15, 98, 73], ⟨479, true, (70931/500000)⟩⟩, ⟨.polynomial 75, [13, 5, 12, 99, 85, 22, 74], ⟨789, true, (143267/1000000)⟩⟩, ⟨.polynomial 14, [90, 97, 49, 55, 89, 41, 66], ⟨46, true, (178533/1000000)⟩⟩, ⟨.polynomial 76, [82, 102, 49, 101, 85, 100, 61], ⟨79, true, (12533/125000)⟩⟩]
def state78 : List Endpoint := [⟨79, true, (12533/125000)⟩, ⟨46, true, (178533/1000000)⟩, ⟨789, true, (143267/1000000)⟩, ⟨479, true, (70931/500000)⟩, ⟨137, true, (75549/500000)⟩, ⟨127, true, (79687/500000)⟩, ⟨589, true, (29287/200000)⟩, ⟨259, true, (219601/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 92, [98, 53, 90, 31, 36, 99, 76], ⟨267, true, (111103/1000000)⟩⟩, ⟨.polynomial 93, [99, 53, 90, 32, 13, 100, 77], ⟨269, true, (31687/200000)⟩⟩, ⟨.polynomial 16, [91, 34, 26, 62, 30, 97, 74], ⟨36, true, (130321/1000000)⟩⟩, ⟨.polynomial 17, [29, 14, 102, 26, 28, 98, 83], ⟨568, true, (169193/1000000)⟩⟩, ⟨.polynomial 19, [103, 25, 56, 99, 28, 15, 84], ⟨689, true, (44843/250000)⟩⟩, ⟨.polynomial 20, [18, 65, 94, 101, 22, 100, 77], ⟨136, true, (2433/15625)⟩⟩, ⟨.polynomial 78, [57, 104, 24, 101, 97, 47, 55], ⟨268, true, (53303/500000)⟩⟩, ⟨.polynomial 21, [92, 22, 89, 26, 58, 95, 74], ⟨478, true, (163301/1000000)⟩⟩]
def state79 : List Endpoint := [⟨478, true, (163301/1000000)⟩, ⟨268, true, (53303/500000)⟩, ⟨136, true, (2433/15625)⟩, ⟨689, true, (44843/250000)⟩, ⟨568, true, (169193/1000000)⟩, ⟨36, true, (130321/1000000)⟩, ⟨269, true, (31687/200000)⟩, ⟨267, true, (111103/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 89, [31, 54, 94, 13, 15, 93, 80], ⟨157, true, (96087/1000000)⟩⟩, ⟨.polynomial 27, [105, 108, 113, 2, 114, 93, 89], ⟨168, true, (149179/1000000)⟩⟩, ⟨.polynomial 28, [40, 92, 114, 26, 68, 2, 59], ⟨78, true, (34483/200000)⟩⟩, ⟨.polynomial 30, [50, 12, 106], ⟨24, true, (443011/1000000)⟩⟩, ⟨.polynomial 79, [51, 111, 5], ⟨28, true, (92771/250000)⟩⟩, ⟨.polynomial 31, [10, 112, 55], ⟨38, true, (176901/500000)⟩⟩, ⟨.polynomial 32, [48, 14, 102], ⟨39, true, (389657/1000000)⟩⟩, ⟨.polynomial 33, [118, 15, 18], ⟨49, true, (167563/500000)⟩⟩]
def state80 : List Endpoint := [⟨49, true, (167563/500000)⟩, ⟨39, true, (389657/1000000)⟩, ⟨38, true, (176901/500000)⟩, ⟨28, true, (92771/250000)⟩, ⟨24, true, (443011/1000000)⟩, ⟨78, true, (34483/200000)⟩, ⟨168, true, (149179/1000000)⟩, ⟨157, true, (96087/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨49, true, (167563/500000)⟩, ⟨39, true, (389657/1000000)⟩, ⟨38, true, (176901/500000)⟩, ⟨28, true, (92771/250000)⟩, ⟨24, true, (443011/1000000)⟩, ⟨78, true, (34483/200000)⟩, ⟨168, true, (149179/1000000)⟩, ⟨157, true, (96087/1000000)⟩, ⟨478, true, (163301/1000000)⟩, ⟨268, true, (53303/500000)⟩, ⟨136, true, (2433/15625)⟩, ⟨689, true, (44843/250000)⟩, ⟨568, true, (169193/1000000)⟩, ⟨36, true, (130321/1000000)⟩, ⟨269, true, (31687/200000)⟩, ⟨267, true, (111103/1000000)⟩, ⟨79, true, (12533/125000)⟩, ⟨46, true, (178533/1000000)⟩, ⟨789, true, (143267/1000000)⟩, ⟨137, true, (75549/500000)⟩, ⟨127, true, (79687/500000)⟩, ⟨589, true, (29287/200000)⟩, ⟨489, true, (74901/500000)⟩, ⟨145, true, (27113/200000)⟩, ⟨239, true, (28023/200000)⟩, ⟨169, true, (327351/1000000)⟩, ⟨378, true, (327661/1000000)⟩, ⟨349, true, (460167/1000000)⟩, ⟨347, true, (92907/250000)⟩, ⟨146, false, (286573/500000)⟩, ⟨245, true, (369389/1000000)⟩, ⟨45, true, (331149/1000000)⟩, ⟨67, true, (26679/200000)⟩, ⟨578, true, (199791/1000000)⟩, ⟨27, true, (7031/40000)⟩, ⟨457, false, (69313/250000)⟩, ⟨26, true, (85739/500000)⟩, ⟨456, false, (355291/1000000)⟩, ⟨126, true, (206699/1000000)⟩, ⟨368, true, (130481/1000000)⟩, ⟨69, false, (598179/1000000)⟩, ⟨457, true, (145149/1000000)⟩, ⟨467, true, (158481/1000000)⟩, ⟨13, true, (2723/25000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨149, false, (91801/200000)⟩, ⟨148, false, (44008759353/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨345, false, (22969252807/50000000000)⟩, ⟨129, false, (6949113173/12500000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 28, 29, 32, 35, 36, 38, 39, 43, 49, 51, 53, 54, 55, 56, 57, 58, 60, 61, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 80, [32, 16, 66], ⟨69, true, (326659/1000000)⟩⟩, ⟨.polynomial 35, [6, 17, 19], ⟨89, true, (207973/500000)⟩⟩, ⟨.polynomial 94, [81, 17, 44], ⟨247, true, (45323/125000)⟩⟩, ⟨.polynomial 41, [73, 11, 70], ⟨148, true, (349301/1000000)⟩⟩, ⟨.polynomial 42, [11, 37, 71], ⟨158, true, (194439/500000)⟩⟩, ⟨.polynomial 83, [30, 34], ⟨149, true, (143949/1000000)⟩⟩, ⟨.polynomial 90, [48, 43], ⟨567, true, (1293/12500)⟩⟩, ⟨.polynomial 48, [30], ⟨134, false, (172887/200000)⟩⟩]
def state81 : List Endpoint := [⟨134, false, (172887/200000)⟩, ⟨567, true, (1293/12500)⟩, ⟨149, true, (143949/1000000)⟩, ⟨158, true, (194439/500000)⟩, ⟨148, true, (349301/1000000)⟩, ⟨247, true, (45323/125000)⟩, ⟨89, true, (207973/500000)⟩, ⟨69, true, (326659/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [73, 87, 25, 44, 72, 68], ⟨56, false, (582143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [72, 18, 92, 45, 40, 39, 81], ⟨456, true, (22937/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 19, 93, 46, 98, 90, 6], ⟨146, true, (368713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 20, 94, 47, 98, 8, 19], ⟨467, true, (158759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [75, 21, 95, 48, 97, 32, 79], ⟨167, true, (103933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [74, 52, 96, 26, 13, 40, 35], ⟨469, true, (15459/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [74, 55, 100, 101, 97, 83, 26], ⟨678, true, (104243/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 8, 47, 101, 99, 83, 40], ⟨179, true, (65219/500000)⟩⟩]
def state82 : List Endpoint := [⟨179, true, (65219/500000)⟩, ⟨678, true, (104243/1000000)⟩, ⟨469, true, (15459/62500)⟩, ⟨167, true, (103933/1000000)⟩, ⟨467, true, (158759/1000000)⟩, ⟨146, true, (368713/1000000)⟩, ⟨456, true, (22937/125000)⟩, ⟨56, false, (582143/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [75, 49, 21, 102, 77, 70], ⟨378, false, (93167/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 83, 33, 49, 48, 7, 88], ⟨457, true, (145193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [76, 7, 56, 97, 63, 95], ⟨346, true, (60083/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [77, 8, 57, 98, 75, 69], ⟨169, false, (29609/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [66, 8, 35, 99, 109, 108, 105], ⟨16, true, (64259/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [67, 9, 36, 100, 102, 97, 47], ⟨368, true, (130509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [14, 92, 41, 50, 14], ⟨347, false, (620337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 11, 98, 4, 67, 103, 43], ⟨126, true, (12921/62500)⟩⟩]
def state83 : List Endpoint := [⟨126, true, (12921/62500)⟩, ⟨347, false, (620337/1000000)⟩, ⟨368, true, (130509/1000000)⟩, ⟨16, true, (64259/500000)⟩, ⟨169, false, (29609/62500)⟩, ⟨346, true, (60083/500000)⟩, ⟨457, true, (145193/1000000)⟩, ⟨378, false, (93167/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [1, 12, 99, 5, 79, 59], ⟨456, false, (177617/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [8, 10, 3, 100, 115, 59, 28], ⟨26, true, (171707/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [55, 13, 14, 96, 103, 36], ⟨137, true, (75557/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [78, 94, 35, 97, 31, 116, 30], ⟨27, true, (43989/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 94, 12, 15, 72, 110, 52], ⟨237, true, (106559/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 95, 13, 16, 24, 41, 50], ⟨578, true, (100147/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [79, 48, 14, 97, 73, 32, 31], ⟨37, true, (39293/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [80, 49, 15, 98, 10, 114, 30], ⟨67, true, (26689/200000)⟩⟩]
def state84 : List Endpoint := [⟨67, true, (26689/200000)⟩, ⟨37, true, (39293/200000)⟩, ⟨578, true, (100147/500000)⟩, ⟨237, true, (106559/1000000)⟩, ⟨27, true, (43989/250000)⟩, ⟨137, true, (75557/500000)⟩, ⟨26, true, (171707/1000000)⟩, ⟨456, false, (177617/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨67, true, (26689/200000)⟩, ⟨37, true, (39293/200000)⟩, ⟨578, true, (100147/500000)⟩, ⟨237, true, (106559/1000000)⟩, ⟨27, true, (43989/250000)⟩, ⟨137, true, (75557/500000)⟩, ⟨26, true, (171707/1000000)⟩, ⟨456, false, (177617/500000)⟩, ⟨126, true, (12921/62500)⟩, ⟨368, true, (130509/1000000)⟩, ⟨16, true, (64259/500000)⟩, ⟨346, true, (60083/500000)⟩, ⟨457, true, (145193/1000000)⟩, ⟨179, true, (65219/500000)⟩, ⟨678, true, (104243/1000000)⟩, ⟨469, true, (15459/62500)⟩, ⟨167, true, (103933/1000000)⟩, ⟨467, true, (158759/1000000)⟩, ⟨456, true, (22937/125000)⟩, ⟨134, false, (172887/200000)⟩, ⟨567, true, (1293/12500)⟩, ⟨149, true, (143949/1000000)⟩, ⟨148, true, (349301/1000000)⟩, ⟨89, true, (207973/500000)⟩, ⟨78, true, (34483/200000)⟩, ⟨168, true, (149179/1000000)⟩, ⟨268, true, (53303/500000)⟩, ⟨136, true, (2433/15625)⟩, ⟨689, true, (44843/250000)⟩, ⟨36, true, (130321/1000000)⟩, ⟨269, true, (31687/200000)⟩, ⟨79, true, (12533/125000)⟩, ⟨46, true, (178533/1000000)⟩, ⟨13, true, (2723/25000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (107123/1000000)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (341423788969/500000000000)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨35, false, (867691/1000000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 30, 37, 38, 41, 42, 43, 45, 46, 48, 49, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 49, [6, 32, 65], ⟨24, true, (11081/25000)⟩⟩, ⟨.polynomial 91, [7, 70, 27], ⟨28, true, (371313/1000000)⟩⟩, ⟨.polynomial 84, [31, 34, 13], ⟨34, true, (21451/50000)⟩⟩, ⟨.polynomial 51, [4, 34, 62], ⟨39, true, (389729/1000000)⟩⟩, ⟨.polynomial 52, [77, 76, 16], ⟨45, true, (331193/1000000)⟩⟩, ⟨.polynomial 53, [77, 5, 25], ⟨56, true, (65977/200000)⟩⟩, ⟨.polynomial 54, [78, 30, 8], ⟨58, true, (465709/1000000)⟩⟩, ⟨.polynomial 55, [7, 38, 59], ⟨69, true, (326709/1000000)⟩⟩]
def state85 : List Endpoint := [⟨69, true, (326709/1000000)⟩, ⟨58, true, (465709/1000000)⟩, ⟨56, true, (65977/200000)⟩, ⟨45, true, (331193/1000000)⟩, ⟨39, true, (389729/1000000)⟩, ⟨34, true, (21451/50000)⟩, ⟨28, true, (371313/1000000)⟩, ⟨24, true, (11081/25000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 56, [73, 72, 26], ⟨245, true, (46187/125000)⟩⟩, ⟨.polynomial 57, [53, 74, 17], ⟨146, false, (573109/1000000)⟩⟩, ⟨.polynomial 58, [75, 40, 25], ⟨249, true, (498779/1000000)⟩⟩, ⟨.polynomial 59, [22, 72, 28], ⟨347, true, (14877/40000)⟩⟩, ⟨.polynomial 60, [23, 72, 27], ⟨349, true, (46051/100000)⟩⟩, ⟨.polynomial 61, [40, 22, 38], ⟨138, true, (2177/5000)⟩⟩, ⟨.polynomial 62, [19, 73, 27], ⟨139, true, (46819/125000)⟩⟩, ⟨.polynomial 63, [76, 24, 29], ⟨378, true, (40969/125000)⟩⟩]
def state86 : List Endpoint := [⟨378, true, (40969/125000)⟩, ⟨139, true, (46819/125000)⟩, ⟨138, true, (2177/5000)⟩, ⟨349, true, (46051/100000)⟩, ⟨347, true, (14877/40000)⟩, ⟨249, true, (498779/1000000)⟩, ⟨146, false, (573109/1000000)⟩, ⟨245, true, (46187/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 64, [25, 76, 44], ⟨389, true, (402881/1000000)⟩⟩, ⟨.polynomial 67, [33, 30, 69], ⟨169, true, (327371/1000000)⟩⟩, ⟨.polynomial 9, [53, 40, 84, 80, 37], ⟨248, true, (59439/500000)⟩⟩, ⟨.polynomial 87, [10, 40, 85, 76, 62], ⟨145, true, (67801/500000)⟩⟩, ⟨.polynomial 69, [78, 41, 77, 42, 57], ⟨489, true, (149909/1000000)⟩⟩, ⟨.polynomial 70, [16, 75, 59, 78, 58], ⟨59, true, (133213/1000000)⟩⟩, ⟨.polynomial 72, [88, 38, 30, 78, 12], ⟨127, true, (39851/250000)⟩⟩, ⟨.polynomial 95, [86, 39, 50, 79, 13], ⟨137, true, (37781/250000)⟩⟩]
def state87 : List Endpoint := [⟨137, true, (37781/250000)⟩, ⟨127, true, (39851/250000)⟩, ⟨59, true, (133213/1000000)⟩, ⟨489, true, (149909/1000000)⟩, ⟨145, true, (67801/500000)⟩, ⟨248, true, (59439/500000)⟩, ⟨169, true, (327371/1000000)⟩, ⟨389, true, (402881/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 73, [12, 2, 83, 19, 11, 96, 72], ⟨479, true, (28391/200000)⟩⟩, ⟨.polynomial 75, [9, 3, 8, 97, 84, 18, 73], ⟨789, true, (71707/500000)⟩⟩, ⟨.polynomial 14, [89, 95, 48, 55, 88, 36, 67], ⟨46, true, (89343/500000)⟩⟩, ⟨.polynomial 76, [81, 100, 48, 99, 84, 98, 64], ⟨79, true, (50139/500000)⟩⟩, ⟨.polynomial 92, [96, 52, 89, 26, 31, 97, 75], ⟨267, true, (111207/1000000)⟩⟩, ⟨.polynomial 16, [89, 28, 21, 64, 25, 94, 72], ⟨36, true, (130401/1000000)⟩⟩, ⟨.polynomial 17, [24, 11, 99, 21, 23, 95, 81], ⟨568, true, (33881/200000)⟩⟩, ⟨.polynomial 19, [100, 20, 54, 96, 23, 12, 82], ⟨689, true, (22447/125000)⟩⟩]
def state88 : List Endpoint := [⟨689, true, (22447/125000)⟩, ⟨568, true, (33881/200000)⟩, ⟨36, true, (130401/1000000)⟩, ⟨267, true, (111207/1000000)⟩, ⟨79, true, (50139/500000)⟩, ⟨46, true, (89343/500000)⟩, ⟨789, true, (71707/500000)⟩, ⟨479, true, (28391/200000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨689, true, (22447/125000)⟩, ⟨568, true, (33881/200000)⟩, ⟨36, true, (130401/1000000)⟩, ⟨267, true, (111207/1000000)⟩, ⟨79, true, (50139/500000)⟩, ⟨46, true, (89343/500000)⟩, ⟨789, true, (71707/500000)⟩, ⟨479, true, (28391/200000)⟩, ⟨137, true, (37781/250000)⟩, ⟨127, true, (39851/250000)⟩, ⟨489, true, (149909/1000000)⟩, ⟨145, true, (67801/500000)⟩, ⟨169, true, (327371/1000000)⟩, ⟨389, true, (402881/1000000)⟩, ⟨378, true, (40969/125000)⟩, ⟨139, true, (46819/125000)⟩, ⟨138, true, (2177/5000)⟩, ⟨349, true, (46051/100000)⟩, ⟨347, true, (14877/40000)⟩, ⟨34, true, (21451/50000)⟩, ⟨67, true, (26689/200000)⟩, ⟨37, true, (39293/200000)⟩, ⟨578, true, (100147/500000)⟩, ⟨27, true, (43989/250000)⟩, ⟨26, true, (171707/1000000)⟩, ⟨456, false, (177617/500000)⟩, ⟨126, true, (12921/62500)⟩, ⟨368, true, (130509/1000000)⟩, ⟨457, true, (145193/1000000)⟩, ⟨467, true, (158759/1000000)⟩, ⟨134, false, (172887/200000)⟩, ⟨148, true, (349301/1000000)⟩, ⟨13, true, (2723/25000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨247, false, (36363/62500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (57462039013/125000000000)⟩, ⟨249, false, (217051/250000)⟩, ⟨124, false, (3409549449/3906250000)⟩, ⟨58, false, (83453298081/100000000000)⟩, ⟨45, false, (126043048403/200000000000)⟩, ⟨38, false, (108763322111/200000000000)⟩, ⟨28, false, (28228807517/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 29, 32, 33, 34, 36, 38, 39, 40, 41, 44, 49, 51, 54, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 20, [12, 34, 54, 59, 15, 58, 40], ⟨136, true, (155719/1000000)⟩⟩, ⟨.polynomial 78, [32, 62, 17, 59, 57, 27, 31], ⟨268, true, (106663/1000000)⟩⟩, ⟨.polynomial 21, [54, 15, 51, 19, 33, 55, 40], ⟨478, true, (163449/1000000)⟩⟩, ⟨.polynomial 27, [62, 65, 70, 1, 71, 54, 50], ⟨168, true, (74601/500000)⟩⟩, ⟨.polynomial 28, [23, 53, 71, 18, 36, 1, 34], ⟨78, true, (86267/500000)⟩⟩, ⟨.polynomial 79, [29, 67, 3], ⟨28, true, (37137/100000)⟩⟩, ⟨.polynomial 31, [8, 68, 33], ⟨38, true, (35391/100000)⟩⟩, ⟨.polynomial 32, [28, 11, 60], ⟨39, true, (389743/1000000)⟩⟩]
def state89 : List Endpoint := [⟨39, true, (389743/1000000)⟩, ⟨38, true, (35391/100000)⟩, ⟨28, true, (37137/100000)⟩, ⟨78, true, (86267/500000)⟩, ⟨168, true, (74601/500000)⟩, ⟨478, true, (163449/1000000)⟩, ⟨268, true, (106663/1000000)⟩, ⟨136, true, (155719/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 33, [74, 12, 15], ⟨49, true, (335233/1000000)⟩⟩, ⟨.polynomial 80, [29, 13, 57], ⟨69, true, (326723/1000000)⟩⟩, ⟨.polynomial 94, [68, 13, 39], ⟨247, true, (181483/500000)⟩⟩, ⟨.polynomial 41, [63, 8, 60], ⟨148, true, (349449/1000000)⟩⟩, ⟨.polynomial 90, [41, 37], ⟨567, true, (10363/100000)⟩⟩, ⟨.polynomial 48, [24], ⟨134, false, (432199/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [61, 72, 19, 38, 60, 57], ⟨56, false, (582123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [60, 13, 77, 39, 82, 74, 3], ⟨146, true, (184393/500000)⟩⟩]
def state90 : List Endpoint := [⟨146, true, (184393/500000)⟩, ⟨56, false, (582123/1000000)⟩, ⟨134, false, (432199/500000)⟩, ⟨567, true, (10363/100000)⟩, ⟨148, true, (349449/1000000)⟩, ⟨247, true, (181483/500000)⟩, ⟨69, true, (326723/1000000)⟩, ⟨49, true, (335233/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 14, 78, 40, 82, 5, 13], ⟨467, true, (9931/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [61, 44, 79, 19, 8, 34, 27], ⟨469, true, (247501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [61, 46, 83, 84, 80, 69, 19], ⟨678, true, (52137/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [4, 6, 39, 84, 82, 69, 31], ⟨179, true, (130443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [62, 42, 15, 85, 64, 59], ⟨378, false, (465823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 5, 47, 79, 55, 78], ⟨346, true, (4807/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [57, 5, 25, 80, 90, 89, 86], ⟨16, true, (16069/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [58, 6, 26, 81, 83, 79, 37], ⟨368, true, (32631/250000)⟩⟩]
def state91 : List Endpoint := [⟨368, true, (32631/250000)⟩, ⟨16, true, (16069/125000)⟩, ⟨346, true, (4807/40000)⟩, ⟨378, false, (465823/1000000)⟩, ⟨179, true, (130443/1000000)⟩, ⟨678, true, (52137/500000)⟩, ⟨469, true, (247501/1000000)⟩, ⟨467, true, (9931/62500)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨368, true, (32631/250000)⟩, ⟨16, true, (16069/125000)⟩, ⟨346, true, (4807/40000)⟩, ⟨378, false, (465823/1000000)⟩, ⟨179, true, (130443/1000000)⟩, ⟨678, true, (52137/500000)⟩, ⟨469, true, (247501/1000000)⟩, ⟨467, true, (9931/62500)⟩, ⟨134, false, (432199/500000)⟩, ⟨148, true, (349449/1000000)⟩, ⟨69, true, (326723/1000000)⟩, ⟨39, true, (389743/1000000)⟩, ⟨38, true, (35391/100000)⟩, ⟨28, true, (37137/100000)⟩, ⟨168, true, (74601/500000)⟩, ⟨136, true, (155719/1000000)⟩, ⟨689, true, (22447/125000)⟩, ⟨79, true, (50139/500000)⟩, ⟨46, true, (89343/500000)⟩, ⟨789, true, (71707/500000)⟩, ⟨137, true, (37781/250000)⟩, ⟨127, true, (39851/250000)⟩, ⟨347, true, (14877/40000)⟩, ⟨27, true, (43989/250000)⟩, ⟨13, true, (2723/25000)⟩, ⟨123, true, (109421/1000000)⟩, ⟨234, true, (109421/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (165772793751/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (217051/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 16, 17, 18, 20, 23, 24, 28, 29, 30, 32, 33, 42, 47, 56, 57, 58, 60, 61, 62, 64, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 92, 93] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [8, 34, 20, 22, 8], ⟨347, false, (310137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 8, 38, 3, 26, 42, 22], ⟨126, true, (206753/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [5, 7, 2, 39, 49, 25, 15], ⟨26, true, (171819/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [31, 22, 7, 35, 27, 15, 14], ⟨37, true, (393/2000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [32, 23, 8, 36, 5, 47, 14], ⟨67, true, (133469/1000000)⟩⟩, ⟨.polynomial 49, [2, 23, 45], ⟨24, true, (88701/200000)⟩⟩, ⟨.polynomial 51, [2, 23, 41], ⟨39, true, (194889/500000)⟩⟩, ⟨.polynomial 55, [2, 24, 38], ⟨69, true, (326747/1000000)⟩⟩]
def state92 : List Endpoint := [⟨69, true, (326747/1000000)⟩, ⟨39, true, (194889/500000)⟩, ⟨24, true, (88701/200000)⟩, ⟨67, true, (133469/1000000)⟩, ⟨37, true, (393/2000)⟩, ⟨26, true, (171819/1000000)⟩, ⟨126, true, (206753/1000000)⟩, ⟨347, false, (310137/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 59, [10, 45, 15], ⟨347, true, (372071/1000000)⟩⟩, ⟨.polynomial 60, [11, 45, 15], ⟨349, true, (115169/250000)⟩⟩, ⟨.polynomial 61, [25, 10, 24], ⟨138, true, (87089/200000)⟩⟩, ⟨.polynomial 64, [11, 47, 27], ⟨389, true, (4031/10000)⟩⟩, ⟨.polynomial 16, [48, 6, 4, 38, 5, 52, 42], ⟨36, true, (130439/1000000)⟩⟩, ⟨.polynomial 78, [22, 55, 2, 53, 51, 11, 21], ⟨268, true, (10669/100000)⟩⟩, ⟨.polynomial 21, [48, 2, 46, 4, 23, 49, 43], ⟨478, true, (163521/1000000)⟩⟩, ⟨.polynomial 79, [12, 58, 1], ⟨28, true, (371509/1000000)⟩⟩]
def state93 : List Endpoint := [⟨28, true, (371509/1000000)⟩, ⟨478, true, (163521/1000000)⟩, ⟨268, true, (10669/100000)⟩, ⟨36, true, (130439/1000000)⟩, ⟨389, true, (4031/10000)⟩, ⟨138, true, (87089/200000)⟩, ⟨349, true, (115169/250000)⟩, ⟨347, true, (372071/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨28, true, (371509/1000000)⟩, ⟨478, true, (163521/1000000)⟩, ⟨36, true, (130439/1000000)⟩, ⟨349, true, (115169/250000)⟩, ⟨347, true, (372071/1000000)⟩, ⟨368, true, (32631/250000)⟩, ⟨145, false, (153/500)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 3, 6, 7, 16, 43, 48, 49, 50, 54, 55, 56, 58, 59, 60, 61, 62] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 31, [2, 14, 5], ⟨38, true, (353963/1000000)⟩⟩, ⟨.polynomial 41, [10, 2, 8], ⟨148, true, (349521/1000000)⟩⟩]
def state94 : List Endpoint := [⟨148, true, (349521/1000000)⟩, ⟨38, true, (353963/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-371509/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-353963/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-115169/250000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-349521/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-372071/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
def factor22 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor23 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (371509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((371509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (353963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((353963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (115169/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((115169/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (349521/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((349521/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (372071/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((372071/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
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

def terminalBox : Box := [((43847/250000),(285317/500000)), ((33321/250000),(285317/500000)), ((542221/1000000),(866393/1000000)), ((108539/200000),(866393/1000000)), ((108539/200000),(866393/1000000)), ((108539/200000),(436573/500000)), ((224643/500000),(758771/1000000)), ((63427/500000),(727/1600)), ((66639/500000),(557203/1000000)), ((54809/125000),(24353/31250)), ((744077/1000000),1), ((341/2000),(518749/1000000)), ((33321/250000),(21559/40000)), ((744077/1000000),1)]

def box0 : Box := [((2704/15625),(142819/250000)), ((33187/250000),(142819/250000)), ((540167/1000000),(866901/1000000)), ((541087/1000000),(867691/1000000)), ((108199/200000),(867691/1000000)), ((108199/200000),(873627/1000000)), ((446951/1000000),(760531/1000000)), ((126373/1000000),(455709/1000000)), ((131787/1000000),(69923/125000)), ((435383/1000000),(31197/40000)), ((742057/1000000),1), ((21121/125000),(259851/500000)), ((33187/250000),(134799/250000)), ((742057/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(2704/15625)⟩, ⟨1,1,true,(33187/250000)⟩, ⟨2,11,true,(21121/125000)⟩, ⟨3,12,true,(33187/250000)⟩, ⟨4,2,false,(866901/1000000)⟩, ⟨5,12,false,(134799/250000)⟩, ⟨6,3,true,(541087/1000000)⟩, ⟨7,11,false,(259851/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((2704/15625),(142819/250000)), ((33187/250000),(142819/250000)), ((540167/1000000),(866901/1000000)), ((135399/250000),(867691/1000000)), ((108199/200000),(867691/1000000)), ((108199/200000),(43673/50000)), ((446951/1000000),(151983/200000)), ((31669/250000),(18209/40000)), ((6639/50000),(139433/250000)), ((435383/1000000),(389847/500000)), ((742057/1000000),1), ((21121/125000),(259851/500000)), ((33187/250000),(134799/250000)), ((742057/1000000),1)]
def cutGroup1 : List Cut := [⟨8,3,true,(135399/250000)⟩, ⟨9,5,false,(43673/50000)⟩, ⟨10,7,true,(31669/250000)⟩, ⟨11,8,true,(6639/50000)⟩, ⟨12,8,false,(139433/250000)⟩, ⟨13,9,false,(389847/500000)⟩, ⟨14,7,false,(18209/40000)⟩, ⟨15,6,false,(151983/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((2704/15625),(142819/250000)), ((66403/500000),(142819/250000)), ((108199/200000),(866901/1000000)), ((135399/250000),(866901/1000000)), ((135399/250000),(866901/1000000)), ((135399/250000),(218331/250000)), ((446951/1000000),(151983/200000)), ((31669/250000),(18209/40000)), ((6639/50000),(139433/250000)), ((435383/1000000),(389847/500000)), ((742057/1000000),1), ((21121/125000),(259851/500000)), ((66403/500000),(134799/250000)), ((742057/1000000),1)]
def cutGroup2 : List Cut := [⟨16,5,true,(135399/250000)⟩, ⟨17,2,true,(108199/200000)⟩, ⟨17,4,false,(866901/1000000)⟩, ⟨18,5,false,(218331/250000)⟩, ⟨19,12,true,(66403/500000)⟩, ⟨20,1,true,(66403/500000)⟩, ⟨21,3,false,(866901/1000000)⟩, ⟨21,4,true,(135399/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((34871/200000),(285443/500000)), ((133053/1000000),(285443/500000)), ((108199/200000),(866901/1000000)), ((135399/250000),(866901/1000000)), ((135399/250000),(866901/1000000)), ((135399/250000),(218331/250000)), ((89831/200000),(151983/200000)), ((31669/250000),(18209/40000)), ((6639/50000),(139433/250000)), ((437211/1000000),(389847/500000)), ((744039/1000000),1), ((21121/125000),(259851/500000)), ((66403/500000),(134799/250000)), ((744039/1000000),1)]
def cutGroup3 : List Cut := [⟨22,1,false,(285443/500000)⟩, ⟨23,0,false,(285443/500000)⟩, ⟨24,6,true,(89831/200000)⟩, ⟨25,9,true,(437211/1000000)⟩, ⟨26,10,true,(744039/1000000)⟩, ⟨26,13,true,(744039/1000000)⟩, ⟨0,0,true,(34871/200000)⟩, ⟨1,1,true,(133053/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((34871/200000),(285443/500000)), ((133053/1000000),(285443/500000)), ((108199/200000),(866569/1000000)), ((542221/1000000),(866901/1000000)), ((135399/250000),(866901/1000000)), ((135399/250000),(873271/1000000)), ((89831/200000),(151983/200000)), ((31669/250000),(18209/40000)), ((6639/50000),(139433/250000)), ((437211/1000000),(389847/500000)), ((744039/1000000),1), ((33983/200000),(20761/40000)), ((133053/1000000),(134767/250000)), ((744039/1000000),1)]
def cutGroup4 : List Cut := [⟨2,11,true,(33983/200000)⟩, ⟨3,12,true,(133053/1000000)⟩, ⟨4,2,false,(866569/1000000)⟩, ⟨5,12,false,(134767/250000)⟩, ⟨6,3,true,(541853/1000000)⟩, ⟨7,11,false,(20761/40000)⟩, ⟨8,3,true,(542221/1000000)⟩, ⟨9,5,false,(873271/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((34871/200000),(285443/500000)), ((133053/1000000),(285443/500000)), ((135399/250000),(866569/1000000)), ((542221/1000000),(866901/1000000)), ((135399/250000),(866901/1000000)), ((542221/1000000),(873271/1000000)), ((89831/200000),(151827/200000)), ((63393/500000),(454593/1000000)), ((133063/1000000),(557381/1000000)), ((437211/1000000),(24357/31250)), ((744039/1000000),1), ((33983/200000),(20761/40000)), ((133053/1000000),(134767/250000)), ((744039/1000000),1)]
def cutGroup5 : List Cut := [⟨10,7,true,(63393/500000)⟩, ⟨11,8,true,(133063/1000000)⟩, ⟨12,8,false,(557381/1000000)⟩, ⟨13,9,false,(24357/31250)⟩, ⟨14,7,false,(454593/1000000)⟩, ⟨15,6,false,(151827/200000)⟩, ⟨16,5,true,(542221/1000000)⟩, ⟨17,2,true,(135399/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((34871/200000),(570721/1000000)), ((66537/500000),(570721/1000000)), ((135399/250000),(866569/1000000)), ((542221/1000000),(866569/1000000)), ((542221/1000000),(866569/1000000)), ((542221/1000000),(436607/500000)), ((89831/200000),(151827/200000)), ((63393/500000),(454593/1000000)), ((133063/1000000),(557381/1000000)), ((437211/1000000),(24357/31250)), ((744039/1000000),1), ((33983/200000),(20761/40000)), ((66537/500000),(134767/250000)), ((744039/1000000),1)]
def cutGroup6 : List Cut := [⟨17,4,false,(866569/1000000)⟩, ⟨18,5,false,(436607/500000)⟩, ⟨19,12,true,(66537/500000)⟩, ⟨20,1,true,(66537/500000)⟩, ⟨21,3,false,(866569/1000000)⟩, ⟨21,4,true,(542221/1000000)⟩, ⟨22,1,false,(570721/1000000)⟩, ⟨23,0,false,(570721/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((43847/250000),(570721/1000000)), ((133271/1000000),(570721/1000000)), ((135399/250000),(866569/1000000)), ((542221/1000000),(866569/1000000)), ((542221/1000000),(866569/1000000)), ((542221/1000000),(436607/500000)), ((449221/1000000),(151827/200000)), ((63393/500000),(454593/1000000)), ((133063/1000000),(557381/1000000)), ((218949/500000),(24357/31250)), ((372029/500000),1), ((341/2000),(20761/40000)), ((133271/1000000),(134767/250000)), ((372029/500000),1)]
def cutGroup7 : List Cut := [⟨24,6,true,(449221/1000000)⟩, ⟨25,9,true,(218949/500000)⟩, ⟨26,10,true,(372029/500000)⟩, ⟨26,13,true,(372029/500000)⟩, ⟨0,0,true,(43847/250000)⟩, ⟨1,1,true,(133271/1000000)⟩, ⟨2,11,true,(341/2000)⟩, ⟨3,12,true,(133271/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((43847/250000),(570721/1000000)), ((133271/1000000),(570721/1000000)), ((135399/250000),(866393/1000000)), ((108539/200000),(866569/1000000)), ((542221/1000000),(866569/1000000)), ((542221/1000000),(109147/125000)), ((449221/1000000),(151827/200000)), ((63427/500000),(454593/1000000)), ((66639/500000),(557381/1000000)), ((218949/500000),(24357/31250)), ((372029/500000),1), ((341/2000),(518749/1000000)), ((133271/1000000),(21559/40000)), ((372029/500000),1)]
def cutGroup8 : List Cut := [⟨4,2,false,(866393/1000000)⟩, ⟨5,12,false,(21559/40000)⟩, ⟨6,3,true,(271157/500000)⟩, ⟨7,11,false,(518749/1000000)⟩, ⟨8,3,true,(108539/200000)⟩, ⟨9,5,false,(109147/125000)⟩, ⟨10,7,true,(63427/500000)⟩, ⟨11,8,true,(66639/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((43847/250000),(570721/1000000)), ((133271/1000000),(570721/1000000)), ((542221/1000000),(866393/1000000)), ((108539/200000),(866569/1000000)), ((542221/1000000),(866393/1000000)), ((108539/200000),(436573/500000)), ((449221/1000000),(758771/1000000)), ((63427/500000),(727/1600)), ((66639/500000),(557203/1000000)), ((218949/500000),(24353/31250)), ((372029/500000),1), ((341/2000),(518749/1000000)), ((133271/1000000),(21559/40000)), ((372029/500000),1)]
def cutGroup9 : List Cut := [⟨12,8,false,(557203/1000000)⟩, ⟨13,9,false,(24353/31250)⟩, ⟨14,7,false,(727/1600)⟩, ⟨15,6,false,(758771/1000000)⟩, ⟨16,5,true,(108539/200000)⟩, ⟨17,2,true,(542221/1000000)⟩, ⟨17,4,false,(866393/1000000)⟩, ⟨18,5,false,(436573/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((43847/250000),(285317/500000)), ((33321/250000),(285317/500000)), ((542221/1000000),(866393/1000000)), ((108539/200000),(866393/1000000)), ((108539/200000),(866393/1000000)), ((108539/200000),(436573/500000)), ((224643/500000),(758771/1000000)), ((63427/500000),(727/1600)), ((66639/500000),(557203/1000000)), ((54809/125000),(24353/31250)), ((372029/500000),1), ((341/2000),(518749/1000000)), ((33321/250000),(21559/40000)), ((372029/500000),1)]
def cutGroup10 : List Cut := [⟨19,12,true,(33321/250000)⟩, ⟨20,1,true,(33321/250000)⟩, ⟨21,3,false,(866393/1000000)⟩, ⟨21,4,true,(108539/200000)⟩, ⟨22,1,false,(285317/500000)⟩, ⟨23,0,false,(285317/500000)⟩, ⟨24,6,true,(224643/500000)⟩, ⟨25,9,true,(54809/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨26,10,true,(744077/1000000)⟩, ⟨26,13,true,(744077/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state94, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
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
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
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
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  exact coordinate_bounds p hbox hs hstate94


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmppp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpppm
