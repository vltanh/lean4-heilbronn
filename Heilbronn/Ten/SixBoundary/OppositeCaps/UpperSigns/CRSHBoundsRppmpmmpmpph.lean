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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmpmpp

/-! The scalar contradiction of the CR/SH route BoundsRppmpmmpmpph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmpph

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

def splitBox : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((56483/125000),(156699/200000)), ((43301/200000),(275721/500000)), ((43301/200000),(275721/500000)), ((56483/125000),(156699/200000)), ((163501/200000),1), ((31/251),(243939/500000)), ((76729191/251000000),(243941/500000)), ((163501/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((312196180343/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4299334723279/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6576883455619/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((14071127829/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-33032571/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4299334723279/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((312196180343/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((14072230713/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6576990867561/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((15407/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-12610864895587/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((285872342747/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1137551965737/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-238126304997/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb20 := (Bracket.fact (3,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb21 := (Bracket.fact (8,1,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (8,1,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨159, false, (13294528179537/50200000000000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨139, false, (16771427879537/25100000000000)⟩, ⟨138, false, (16771374061623/25100000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨269, false, (31151329300509/50200000000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (46104471/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (9455018482936213/12600200000000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (7762891438377/25100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (7762837620463/25100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (9971020379537/50200000000000)⟩, ⟨249, true, (1251089103/3150050000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (1251100147/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (82798683950999/251000000000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (3889305663/31500500000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (13294528179537/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((13294528179537/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (36165542842383/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((36165542842383/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (16771427879537/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((16771427879537/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (16771374061623/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16771374061623/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (143270809/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((143270809/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (53802395079/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((53802395079/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (31151329300509/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((31151329300509/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (143270809/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((143270809/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (46104471/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((46104471/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (1575978899/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((1575978899/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (9455018482936213/12600200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((9455018482936213/12600200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (7762891438377/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-7762891438377/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (7762837620463/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-7762837620463/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (9971020379537/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-9971020379537/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (1251089103/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1251089103/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (1251100147/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1251100147/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (82798683950999/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-82798683950999/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (3889305663/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-3889305663/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 4 6
def clause : Clause := [[(1,[234, 56]), (-1,[346, 25]), (-1,[246, 35]), (-1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(1,[267, 59]), (-1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (-1,[157, 29]), (1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 9 3 1 7 8
def clause : Clause := [[(1,[137, 289]), (-1,[178, 239]), (-1,[378, 129]), (-1,[138, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (2,6,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,5,6,9⟩
def clause : Clause := [[(-1,[235, 369]), (1,[236, 359]), (-1,[239, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 45, 52, 48, 4], ⟨136, true, (15853/100000)⟩⟩, ⟨.polynomial 1, [80, 39, 79, 40, 23], ⟨589, true, (5997/62500)⟩⟩, ⟨.polynomial 2, [60, 33, 55, 40, 6], ⟨145, true, (26639/200000)⟩⟩, ⟨.polynomial 3, [60, 34, 51, 0, 8], ⟨149, true, (58017/500000)⟩⟩, ⟨.polynomial 4, [79, 29, 76, 33, 21], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [70, 3, 64, 44, 15], ⟨489, true, (6913/62500)⟩⟩, ⟨.polynomial 6, [84, 0, 78, 44, 26], ⟨589, true, (3973/31250)⟩⟩, ⟨.polynomial 7, [67, 2, 66, 30, 15], ⟨789, true, (61009/500000)⟩⟩]
def state0 : List Endpoint := [⟨789, true, (61009/500000)⟩, ⟨589, true, (3973/31250)⟩, ⟨489, true, (6913/62500)⟩, ⟨689, true, (120173/1000000)⟩, ⟨149, true, (58017/500000)⟩, ⟨145, true, (26639/200000)⟩, ⟨589, true, (5997/62500)⟩, ⟨136, true, (15853/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 97, 74, 92, 78, 90, 23], ⟨56, true, (31147/250000)⟩⟩, ⟨.polynomial 9, [52, 98, 69, 93, 77, 89, 27], ⟨237, true, (183933/1000000)⟩⟩, ⟨.polynomial 10, [33, 99, 70, 1, 71, 90, 28], ⟨267, true, (107451/1000000)⟩⟩, ⟨.polynomial 11, [95, 71, 62, 96, 91, 79, 20], ⟨37, true, (96571/500000)⟩⟩, ⟨.polynomial 12, [94, 72, 52, 97, 92, 76, 21], ⟨47, true, (56561/500000)⟩⟩, ⟨.polynomial 13, [94, 73, 46, 98, 93, 76, 22], ⟨17, true, (19587/200000)⟩⟩, ⟨.polynomial 14, [41, 82, 58, 77, 63, 74, 21], ⟨137, true, (125657/1000000)⟩⟩, ⟨.polynomial 15, [44, 98, 90, 63, 92, 60, 16], ⟨16, true, (143269/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (143269/1000000)⟩, ⟨137, true, (125657/1000000)⟩, ⟨17, true, (19587/200000)⟩, ⟨47, true, (56561/500000)⟩, ⟨37, true, (96571/500000)⟩, ⟨267, true, (107451/1000000)⟩, ⟨237, true, (183933/1000000)⟩, ⟨56, true, (31147/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 99, 90, 61, 91, 59, 17], ⟨67, true, (14157/125000)⟩⟩, ⟨.polynomial 17, [54, 60, 47, 71, 53, 62, 19], ⟨467, true, (47411/500000)⟩⟩, ⟨.polynomial 18, [54, 60, 45, 72, 53, 61, 20], ⟨478, true, (12071/100000)⟩⟩, ⟨.polynomial 19, [71, 46, 66, 51, 70, 48, 22], ⟨567, true, (47411/500000)⟩⟩, ⟨.polynomial 20, [72, 45, 65, 52, 70, 49, 23], ⟨569, true, (12071/100000)⟩⟩, ⟨.polynomial 21, [79, 50, 18, 67, 74, 55, 27], ⟨568, true, (100873/1000000)⟩⟩, ⟨.polynomial 22, [112, 17, 88, 94, 109, 16, 29], ⟨46, true, (112171/1000000)⟩⟩, ⟨.polynomial 23, [112, 15, 103, 82, 109, 16, 39], ⟨257, true, (27853/250000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (27853/250000)⟩, ⟨46, true, (112171/1000000)⟩, ⟨568, true, (100873/1000000)⟩, ⟨569, true, (12071/100000)⟩, ⟨567, true, (47411/500000)⟩, ⟨478, true, (12071/100000)⟩, ⟨467, true, (47411/500000)⟩, ⟨67, true, (14157/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [12, 97, 67], ⟨39, true, (189571/500000)⟩⟩, ⟨.polynomial 25, [105, 11, 58], ⟨15, true, (56787/200000)⟩⟩, ⟨.polynomial 26, [10, 101, 55], ⟨18, true, (329269/1000000)⟩⟩, ⟨.polynomial 27, [10, 102, 51], ⟨78, true, (37407/125000)⟩⟩, ⟨.polynomial 28, [11, 101, 51], ⟨69, true, (37407/125000)⟩⟩, ⟨.polynomial 29, [19, 89, 72], ⟨239, true, (369933/1000000)⟩⟩, ⟨.polynomial 30, [19, 92, 54], ⟨278, true, (293451/1000000)⟩⟩, ⟨.polynomial 31, [20, 91, 54], ⟨269, true, (293451/1000000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (293451/1000000)⟩, ⟨278, true, (293451/1000000)⟩, ⟨239, true, (369933/1000000)⟩, ⟨69, true, (37407/125000)⟩, ⟨78, true, (37407/125000)⟩, ⟨18, true, (329269/1000000)⟩, ⟨15, true, (56787/200000)⟩, ⟨39, true, (189571/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, true, (293451/1000000)⟩, ⟨278, true, (293451/1000000)⟩, ⟨239, true, (369933/1000000)⟩, ⟨69, true, (37407/125000)⟩, ⟨78, true, (37407/125000)⟩, ⟨18, true, (329269/1000000)⟩, ⟨15, true, (56787/200000)⟩, ⟨39, true, (189571/500000)⟩, ⟨257, true, (27853/250000)⟩, ⟨46, true, (112171/1000000)⟩, ⟨568, true, (100873/1000000)⟩, ⟨569, true, (12071/100000)⟩, ⟨567, true, (47411/500000)⟩, ⟨478, true, (12071/100000)⟩, ⟨467, true, (47411/500000)⟩, ⟨67, true, (14157/125000)⟩, ⟨16, true, (143269/1000000)⟩, ⟨137, true, (125657/1000000)⟩, ⟨17, true, (19587/200000)⟩, ⟨47, true, (56561/500000)⟩, ⟨789, true, (61009/500000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨149, true, (58017/500000)⟩, ⟨145, true, (26639/200000)⟩, ⟨136, true, (15853/100000)⟩, ⟨159, false, (13294528179537/50200000000000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨139, false, (16771427879537/25100000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (46104471/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (9971020379537/50200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (3889305663/31500500000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 28, 29, 31, 32, 33, 34, 36, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 65, 68, 70, 71, 73, 75, 77, 78, 79, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 101, 103, 104, 105, 107, 108, 110, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [63, 59, 14], ⟨347, true, (140411/500000)⟩⟩, ⟨.polynomial 33, [61, 60, 13], ⟨357, true, (140411/500000)⟩⟩, ⟨.polynomial 34, [62, 59, 13], ⟨359, true, (30671/100000)⟩⟩, ⟨.polynomial 35, [20, 59, 48], ⟨139, true, (311657/1000000)⟩⟩, ⟨.polynomial 36, [62, 61, 25], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 37, [57, 19, 54], ⟨146, true, (140411/500000)⟩⟩, ⟨.polynomial 38, [58, 19, 52], ⟨148, true, (30671/100000)⟩⟩, ⟨.polynomial 39, [53, 52, 27], ⟨189, true, (154009/500000)⟩⟩]
def state4 : List Endpoint := [⟨189, true, (154009/500000)⟩, ⟨148, true, (30671/100000)⟩, ⟨146, true, (140411/500000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (311657/1000000)⟩, ⟨359, true, (30671/100000)⟩, ⟨357, true, (140411/500000)⟩, ⟨347, true, (140411/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [8, 39], ⟨256, true, (25943/200000)⟩⟩, ⟨.polynomial 41, [4, 37], ⟨358, true, (67669/500000)⟩⟩, ⟨.polynomial 42, [84], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 43, [17], ⟨13, true, (56787/200000)⟩⟩, ⟨.polynomial 44, [35], ⟨134, false, (173361/200000)⟩⟩, ⟨.polynomial 44, [77], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 45, [75], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 67, 33, 34, 94, 68, 65], ⟨579, true, (28993/250000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨13, true, (56787/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (67669/500000)⟩, ⟨256, true, (25943/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 67, 34, 96, 25, 71, 10], ⟨467, true, (122167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [57, 1, 93, 97, 102, 8, 17], ⟨267, true, (68543/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [57, 66, 95, 34, 96, 56], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [58, 67, 96, 35, 102, 88, 49], ⟨269, false, (301631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [59, 68, 97, 36, 101, 43, 74], ⟨456, true, (107927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [60, 69, 98, 37, 96, 13], ⟨689, true, (123757/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 65, 98, 37, 103, 1, 75], ⟨457, true, (106709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 1, 26, 100, 112, 96, 25], ⟨236, true, (122383/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (122383/1000000)⟩, ⟨457, true, (106709/1000000)⟩, ⟨689, true, (123757/1000000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨269, false, (301631/500000)⟩, ⟨69, false, (1297/2000)⟩, ⟨267, true, (68543/500000)⟩, ⟨467, true, (122167/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 44, 100, 28, 113, 97, 26], ⟨237, true, (187551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 88, 96, 1, 33, 23, 2], ⟨567, true, (65953/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [62, 86, 17, 2, 96, 88, 80], ⟨468, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 3,8, true⟩, [61, 83, 94, 2, 62, 53], ⟨378, false, (479351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [60, 38, 96, 19, 112, 108, 32], ⟨67, true, (3919/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [60, 13, 96, 37, 115, 35, 107], ⟨17, true, (31027/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [10, 73, 97, 12, 102, 9, 83], ⟨457, true, (107737/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [11, 74, 98, 13, 97, 9], ⟨789, true, (63033/500000)⟩⟩]
def state7 : List Endpoint := [⟨789, true, (63033/500000)⟩, ⟨457, true, (107737/1000000)⟩, ⟨17, true, (31027/250000)⟩, ⟨67, true, (3919/31250)⟩, ⟨378, false, (479351/1000000)⟩, ⟨468, true, (28993/250000)⟩, ⟨567, true, (65953/500000)⟩, ⟨237, true, (187551/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨789, true, (63033/500000)⟩, ⟨457, true, (107737/1000000)⟩, ⟨17, true, (31027/250000)⟩, ⟨67, true, (3919/31250)⟩, ⟨378, false, (479351/1000000)⟩, ⟨468, true, (28993/250000)⟩, ⟨567, true, (65953/500000)⟩, ⟨236, true, (122383/1000000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨267, true, (68543/500000)⟩, ⟨467, true, (122167/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨13, true, (56787/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (67669/500000)⟩, ⟨148, true, (30671/100000)⟩, ⟨146, true, (140411/500000)⟩, ⟨139, true, (311657/1000000)⟩, ⟨359, true, (30671/100000)⟩, ⟨357, true, (140411/500000)⟩, ⟨347, true, (140411/500000)⟩, ⟨278, true, (293451/1000000)⟩, ⟨239, true, (369933/1000000)⟩, ⟨18, true, (329269/1000000)⟩, ⟨39, true, (189571/500000)⟩, ⟨137, true, (125657/1000000)⟩, ⟨149, true, (58017/500000)⟩, ⟨145, true, (26639/200000)⟩, ⟨136, true, (15853/100000)⟩, ⟨159, false, (13294528179537/50200000000000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨139, false, (16771427879537/25100000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (3889305663/31500500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 31, 33, 34, 37, 39, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 107, 109, 110, 112, 113, 114, 115, 118, 119, 120, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [37, 0, 70, 24, 81, 75], ⟨79, true, (93803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [15, 20, 32, 67, 22, 58, 56], ⟨569, true, (40559/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 58, 30, 25, 66, 32], ⟨157, true, (11721/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [39, 0, 31, 25, 68, 61, 21], ⟨478, true, (161471/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [39, 2, 64, 67, 89, 87, 85], ⟨26, true, (22247/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [40, 3, 65, 68, 85, 32], ⟨36, true, (149109/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,9, false⟩, [41, 4, 66, 69, 46, 44], ⟨269, false, (600621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [42, 5, 67, 70, 71, 27], ⟨136, true, (3277/20000)⟩⟩]
def state8 : List Endpoint := [⟨136, true, (3277/20000)⟩, ⟨269, false, (600621/1000000)⟩, ⟨36, true, (149109/1000000)⟩, ⟨26, true, (22247/200000)⟩, ⟨478, true, (161471/1000000)⟩, ⟨157, true, (11721/125000)⟩, ⟨569, true, (40559/250000)⟩, ⟨79, true, (93803/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [43, 6, 68, 71, 22, 38, 37], ⟨146, false, (543743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [44, 7, 69, 72, 45, 64], ⟨156, false, (575729/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 1,9, false⟩, [45, 8, 70, 73, 44, 42], ⟨169, false, (617/1250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [15, 60, 72, 73, 26, 13, 37], ⟨16, true, (4873/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 66, 22, 68, 96, 94, 7], ⟨27, true, (2201/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 67, 23, 69, 80, 5], ⟨137, true, (146723/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [4, 68, 20, 11, 94, 29, 8], ⟨37, true, (97/400)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [4, 63, 65, 69, 31, 22, 40], ⟨237, true, (49633/250000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (49633/250000)⟩, ⟨37, true, (97/400)⟩, ⟨137, true, (146723/1000000)⟩, ⟨27, true, (2201/20000)⟩, ⟨16, true, (4873/25000)⟩, ⟨169, false, (617/1250)⟩, ⟨156, false, (575729/1000000)⟩, ⟨146, false, (543743/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [1, 15, 75], ⟨39, true, (429303/1000000)⟩⟩, ⟨.polynomial 47, [95, 16, 28], ⟨59, true, (12111/40000)⟩⟩, ⟨.polynomial 48, [6, 94, 71], ⟨18, true, (9523/25000)⟩⟩, ⟨.polynomial 49, [22, 95, 68], ⟨78, true, (19463/62500)⟩⟩, ⟨.polynomial 50, [4, 90, 79], ⟨239, true, (96133/250000)⟩⟩, ⟨.polynomial 51, [93, 92, 26], ⟨248, true, (75493/250000)⟩⟩, ⟨.polynomial 52, [31, 92, 70], ⟨269, true, (161543/500000)⟩⟩, ⟨.polynomial 53, [32, 94, 72], ⟨278, true, (161543/500000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (161543/500000)⟩, ⟨269, true, (161543/500000)⟩, ⟨248, true, (75493/250000)⟩, ⟨239, true, (96133/250000)⟩, ⟨78, true, (19463/62500)⟩, ⟨18, true, (9523/25000)⟩, ⟨59, true, (12111/40000)⟩, ⟨39, true, (429303/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [87, 86, 30], ⟨357, true, (158953/500000)⟩⟩, ⟨.polynomial 55, [88, 85, 23], ⟨359, true, (87059/250000)⟩⟩, ⟨.polynomial 56, [12, 85, 76], ⟨139, true, (332723/1000000)⟩⟩, ⟨.polynomial 57, [83, 37, 81], ⟨146, true, (308167/1000000)⟩⟩, ⟨.polynomial 58, [84, 24, 79], ⟨148, true, (347471/1000000)⟩⟩, ⟨.polynomial 59, [80, 79, 29], ⟨189, true, (156033/500000)⟩⟩, ⟨.polynomial 60, [98, 22, 97, 93, 66], ⟨346, true, (24181/250000)⟩⟩, ⟨.polynomial 0, [95, 91, 94, 4, 66], ⟨136, true, (167283/1000000)⟩⟩]
def state11 : List Endpoint := [⟨136, true, (167283/1000000)⟩, ⟨346, true, (24181/250000)⟩, ⟨189, true, (156033/500000)⟩, ⟨148, true, (347471/1000000)⟩, ⟨146, true, (308167/1000000)⟩, ⟨139, true, (332723/1000000)⟩, ⟨359, true, (87059/250000)⟩, ⟨357, true, (158953/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [90, 61, 89, 3, 45], ⟨489, true, (140869/1000000)⟩⟩, ⟨.polynomial 62, [50, 90, 7, 91, 45], ⟨589, true, (18371/125000)⟩⟩, ⟨.polynomial 63, [98, 90, 20, 64, 48], ⟨157, true, (19401/200000)⟩⟩, ⟨.polynomial 64, [102, 89, 3, 91, 26], ⟨137, true, (14731/100000)⟩⟩, ⟨.polynomial 4, [112, 6, 111, 89, 80], ⟨689, true, (124257/1000000)⟩⟩, ⟨.polynomial 7, [107, 0, 106, 85, 30], ⟨789, true, (63349/500000)⟩⟩, ⟨.polynomial 9, [97, 121, 108, 118, 17, 116, 83], ⟨237, true, (4071/20000)⟩⟩, ⟨.polynomial 65, [118, 3, 40, 54, 117, 106, 75], ⟨47, true, (5509/40000)⟩⟩]
def state12 : List Endpoint := [⟨47, true, (5509/40000)⟩, ⟨237, true, (4071/20000)⟩, ⟨789, true, (63349/500000)⟩, ⟨689, true, (124257/1000000)⟩, ⟨137, true, (14731/100000)⟩, ⟨157, true, (19401/200000)⟩, ⟨589, true, (18371/125000)⟩, ⟨489, true, (140869/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨47, true, (5509/40000)⟩, ⟨237, true, (4071/20000)⟩, ⟨789, true, (63349/500000)⟩, ⟨689, true, (124257/1000000)⟩, ⟨137, true, (14731/100000)⟩, ⟨157, true, (19401/200000)⟩, ⟨589, true, (18371/125000)⟩, ⟨489, true, (140869/1000000)⟩, ⟨136, true, (167283/1000000)⟩, ⟨346, true, (24181/250000)⟩, ⟨148, true, (347471/1000000)⟩, ⟨146, true, (308167/1000000)⟩, ⟨359, true, (87059/250000)⟩, ⟨357, true, (158953/500000)⟩, ⟨278, true, (161543/500000)⟩, ⟨269, true, (161543/500000)⟩, ⟨248, true, (75493/250000)⟩, ⟨78, true, (19463/62500)⟩, ⟨18, true, (9523/25000)⟩, ⟨59, true, (12111/40000)⟩, ⟨39, true, (429303/1000000)⟩, ⟨27, true, (2201/20000)⟩, ⟨16, true, (4873/25000)⟩, ⟨169, false, (617/1250)⟩, ⟨146, false, (543743/1000000)⟩, ⟨269, false, (600621/1000000)⟩, ⟨26, true, (22247/200000)⟩, ⟨79, true, (93803/1000000)⟩, ⟨457, true, (107737/1000000)⟩, ⟨17, true, (31027/250000)⟩, ⟨378, false, (479351/1000000)⟩, ⟨567, true, (65953/500000)⟩, ⟨236, true, (122383/1000000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨467, true, (122167/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨145, true, (26639/200000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨29, true, (3889305663/31500500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 29, 31, 33, 35, 39, 41, 42, 44, 46, 47, 48, 50, 52, 53, 54, 70, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 16, [53, 20, 17, 64, 79, 63, 39], ⟨67, true, (134529/1000000)⟩⟩, ⟨.polynomial 22, [87, 4, 76, 79, 27, 8, 43], ⟨46, true, (29827/250000)⟩⟩, ⟨.polynomial 23, [87, 4, 83, 74, 23, 8, 49], ⟨257, true, (117307/1000000)⟩⟩, ⟨.polynomial 25, [84, 32, 8], ⟨15, true, (314113/1000000)⟩⟩, ⟨.polynomial 27, [3, 83, 57], ⟨78, true, (320529/1000000)⟩⟩, ⟨.polynomial 28, [4, 32, 57], ⟨69, true, (80333/250000)⟩⟩, ⟨.polynomial 66, [38, 81, 15], ⟨234, true, (312107/1000000)⟩⟩, ⟨.polynomial 29, [8, 80, 70], ⟨239, true, (7791/20000)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (7791/20000)⟩, ⟨234, true, (312107/1000000)⟩, ⟨69, true, (80333/250000)⟩, ⟨78, true, (320529/1000000)⟩, ⟨15, true, (314113/1000000)⟩, ⟨257, true, (117307/1000000)⟩, ⟨46, true, (29827/250000)⟩, ⟨67, true, (134529/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [17, 74, 42], ⟨347, true, (311891/1000000)⟩⟩, ⟨.polynomial 35, [13, 72, 63], ⟨139, true, (33331/100000)⟩⟩, ⟨.polynomial 36, [75, 74, 13], ⟨389, true, (310257/1000000)⟩⟩, ⟨.polynomial 67, [16, 42, 69], ⟨156, true, (321911/1000000)⟩⟩, ⟨.polynomial 39, [67, 66, 14], ⟨189, true, (156349/500000)⟩⟩, ⟨.polynomial 40, [28, 56], ⟨256, true, (71407/500000)⟩⟩, ⟨.polynomial 41, [3, 54], ⟨358, true, (137143/1000000)⟩⟩, ⟨.polynomial 68, [71, 39], ⟨149, true, (65353/500000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (65353/500000)⟩, ⟨358, true, (137143/1000000)⟩, ⟨256, true, (71407/500000)⟩, ⟨189, true, (156349/500000)⟩, ⟨156, true, (321911/1000000)⟩, ⟨389, true, (310257/1000000)⟩, ⟨139, true, (33331/100000)⟩, ⟨347, true, (311891/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [9], ⟨123, true, (312107/1000000)⟩⟩, ⟨.polynomial 43, [13], ⟨13, true, (314113/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [69, 78, 47, 18, 37, 79, 77], ⟨579, true, (29727/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 24, 48, 100, 17, 52, 30], ⟨467, true, (27563/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 1, 47, 101, 46, 6, 35], ⟨267, true, (19567/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [69, 78, 100, 43, 99, 8], ⟨689, true, (24867/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 0, 16, 101, 109, 99, 14], ⟨236, true, (24893/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 32, 98, 0, 20, 36, 51], ⟨567, true, (69377/500000)⟩⟩]
def state15 : List Endpoint := [⟨567, true, (69377/500000)⟩, ⟨236, true, (24893/200000)⟩, ⟨689, true, (24867/200000)⟩, ⟨267, true, (19567/125000)⟩, ⟨467, true, (27563/200000)⟩, ⟨579, true, (29727/250000)⟩, ⟨13, true, (314113/1000000)⟩, ⟨123, true, (312107/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [69, 91, 10, 1, 40, 93, 86], ⟨468, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [69, 0, 99, 100, 46, 25, 20], ⟨67, true, (17951/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [69, 7, 99, 23, 110, 22, 106], ⟨17, true, (5161/40000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [52, 79, 100, 6, 103, 60, 88], ⟨457, true, (53901/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [53, 80, 101, 7, 100, 6], ⟨789, true, (12671/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [71, 0, 102, 43, 112, 107], ⟨79, true, (11737/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [67, 41, 38, 39, 42, 91, 89], ⟨569, true, (183741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [68, 91, 35, 22, 99, 69], ⟨157, true, (19419/200000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (19419/200000)⟩, ⟨569, true, (183741/1000000)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨17, true, (5161/40000)⟩, ⟨67, true, (17951/125000)⟩, ⟨468, true, (118809/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨157, true, (19419/200000)⟩, ⟨569, true, (183741/1000000)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨17, true, (5161/40000)⟩, ⟨67, true, (17951/125000)⟩, ⟨567, true, (69377/500000)⟩, ⟨236, true, (24893/200000)⟩, ⟨267, true, (19567/125000)⟩, ⟨467, true, (27563/200000)⟩, ⟨13, true, (314113/1000000)⟩, ⟨123, true, (312107/1000000)⟩, ⟨149, true, (65353/500000)⟩, ⟨358, true, (137143/1000000)⟩, ⟨156, true, (321911/1000000)⟩, ⟨139, true, (33331/100000)⟩, ⟨347, true, (311891/1000000)⟩, ⟨239, true, (7791/20000)⟩, ⟨137, true, (14731/100000)⟩, ⟨136, true, (167283/1000000)⟩, ⟨148, true, (347471/1000000)⟩, ⟨359, true, (87059/250000)⟩, ⟨357, true, (158953/500000)⟩, ⟨18, true, (9523/25000)⟩, ⟨169, false, (617/1250)⟩, ⟨26, true, (22247/200000)⟩, ⟨378, false, (479351/1000000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨145, true, (26639/200000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 17, 20, 22, 23, 24, 36, 40, 42, 44, 45, 50, 55, 58, 62, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 52, 19, 17, 22, 53, 51], ⟨579, true, (1881/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [36, 16, 21, 60, 62, 55, 22], ⟨468, true, (3/25)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 2, 21, 25, 63, 56, 23], ⟨478, true, (185297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [37, 4, 59, 62, 63, 19], ⟨136, true, (83689/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [38, 5, 60, 63, 35, 36, 17], ⟨146, false, (541353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [32, 50, 62, 63, 16, 10, 29], ⟨16, true, (42761/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 56, 16, 58, 82, 80, 32], ⟨27, true, (55063/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [2, 57, 17, 59, 69, 3], ⟨137, true, (147977/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (147977/1000000)⟩, ⟨27, true, (55063/500000)⟩, ⟨16, true, (42761/200000)⟩, ⟨146, false, (541353/1000000)⟩, ⟨136, true, (83689/500000)⟩, ⟨478, true, (185297/1000000)⟩, ⟨468, true, (3/25)⟩, ⟨579, true, (1881/15625)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [33, 52, 54, 58, 20, 16, 26], ⟨237, true, (52441/250000)⟩⟩, ⟨.polynomial 48, [3, 79, 58], ⟨18, true, (79961/200000)⟩⟩, ⟨.polynomial 69, [16, 12, 54], ⟨69, true, (41313/125000)⟩⟩, ⟨.polynomial 49, [17, 81, 56], ⟨78, true, (41201/125000)⟩⟩, ⟨.polynomial 50, [3, 77, 67], ⟨239, true, (98941/250000)⟩⟩, ⟨.polynomial 52, [22, 78, 57], ⟨269, true, (42817/125000)⟩⟩, ⟨.polynomial 54, [73, 72, 21], ⟨357, true, (162377/500000)⟩⟩, ⟨.polynomial 55, [74, 71, 16], ⟨359, true, (369741/1000000)⟩⟩]
def state18 : List Endpoint := [⟨359, true, (369741/1000000)⟩, ⟨357, true, (162377/500000)⟩, ⟨269, true, (42817/125000)⟩, ⟨239, true, (98941/250000)⟩, ⟨78, true, (41201/125000)⟩, ⟨69, true, (41313/125000)⟩, ⟨18, true, (79961/200000)⟩, ⟨237, true, (52441/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [8, 71, 62], ⟨139, true, (333977/1000000)⟩⟩, ⟨.polynomial 57, [69, 27, 67], ⟨146, true, (64763/200000)⟩⟩, ⟨.polynomial 58, [70, 15, 65], ⟨148, true, (371297/1000000)⟩⟩, ⟨.polynomial 59, [66, 65, 22], ⟨189, true, (31271/100000)⟩⟩, ⟨.polynomial 60, [83, 16, 82, 79, 55], ⟨346, true, (97221/1000000)⟩⟩, ⟨.polynomial 0, [81, 77, 80, 4, 55], ⟨136, true, (167487/1000000)⟩⟩, ⟨.polynomial 61, [76, 35, 75, 3, 52], ⟨489, true, (152569/1000000)⟩⟩, ⟨.polynomial 62, [37, 76, 7, 77, 52], ⟨589, true, (38513/250000)⟩⟩]
def state19 : List Endpoint := [⟨589, true, (38513/250000)⟩, ⟨489, true, (152569/1000000)⟩, ⟨136, true, (167487/1000000)⟩, ⟨346, true, (97221/1000000)⟩, ⟨189, true, (31271/100000)⟩, ⟨148, true, (371297/1000000)⟩, ⟨146, true, (64763/200000)⟩, ⟨139, true, (333977/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [84, 76, 16, 56, 55], ⟨157, true, (48599/500000)⟩⟩, ⟨.polynomial 64, [87, 75, 3, 77, 20], ⟨137, true, (36999/250000)⟩⟩, ⟨.polynomial 4, [96, 6, 95, 75, 67], ⟨689, true, (7771/62500)⟩⟩, ⟨.polynomial 65, [100, 1, 31, 38, 99, 89, 62], ⟨47, true, (70797/500000)⟩⟩, ⟨.polynomial 22, [104, 1, 95, 97, 54, 5, 64], ⟨46, true, (7553/62500)⟩⟩, ⟨.polynomial 23, [104, 32, 101, 93, 22, 5, 69], ⟨257, true, (29553/250000)⟩⟩, ⟨.polynomial 25, [102, 35, 5], ⟨15, true, (319223/1000000)⟩⟩, ⟨.polynomial 66, [39, 98, 10], ⟨234, true, (157343/500000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (157343/500000)⟩, ⟨15, true, (319223/1000000)⟩, ⟨257, true, (29553/250000)⟩, ⟨46, true, (7553/62500)⟩, ⟨47, true, (70797/500000)⟩, ⟨689, true, (7771/62500)⟩, ⟨137, true, (36999/250000)⟩, ⟨157, true, (48599/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [11, 90, 42], ⟨347, true, (82009/250000)⟩⟩, ⟨.polynomial 35, [7, 88, 79], ⟨139, true, (83499/250000)⟩⟩, ⟨.polynomial 67, [9, 41, 84], ⟨156, true, (41119/125000)⟩⟩, ⟨.polynomial 40, [21, 72], ⟨256, true, (37853/250000)⟩⟩, ⟨.polynomial 70, [20, 69], ⟨589, true, (80717/500000)⟩⟩, ⟨.polynomial 68, [85, 32], ⟨149, true, (65679/500000)⟩⟩, ⟨.polynomial 42, [6], ⟨123, true, (157343/500000)⟩⟩, ⟨.polynomial 43, [8], ⟨13, true, (319223/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (319223/1000000)⟩, ⟨123, true, (157343/500000)⟩, ⟨149, true, (65679/500000)⟩, ⟨589, true, (80717/500000)⟩, ⟨256, true, (37853/250000)⟩, ⟨156, true, (41119/125000)⟩, ⟨139, true, (83499/250000)⟩, ⟨347, true, (82009/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨13, true, (319223/1000000)⟩, ⟨123, true, (157343/500000)⟩, ⟨149, true, (65679/500000)⟩, ⟨589, true, (80717/500000)⟩, ⟨256, true, (37853/250000)⟩, ⟨156, true, (41119/125000)⟩, ⟨139, true, (83499/250000)⟩, ⟨347, true, (82009/250000)⟩, ⟨15, true, (319223/1000000)⟩, ⟨257, true, (29553/250000)⟩, ⟨46, true, (7553/62500)⟩, ⟨47, true, (70797/500000)⟩, ⟨689, true, (7771/62500)⟩, ⟨137, true, (36999/250000)⟩, ⟨157, true, (48599/500000)⟩, ⟨136, true, (167487/1000000)⟩, ⟨346, true, (97221/1000000)⟩, ⟨148, true, (371297/1000000)⟩, ⟨146, true, (64763/200000)⟩, ⟨359, true, (369741/1000000)⟩, ⟨357, true, (162377/500000)⟩, ⟨269, true, (42817/125000)⟩, ⟨239, true, (98941/250000)⟩, ⟨78, true, (41201/125000)⟩, ⟨69, true, (41313/125000)⟩, ⟨18, true, (79961/200000)⟩, ⟨27, true, (55063/500000)⟩, ⟨468, true, (3/25)⟩, ⟨579, true, (1881/15625)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨17, true, (5161/40000)⟩, ⟨169, false, (617/1250)⟩, ⟨26, true, (22247/200000)⟩, ⟨378, false, (479351/1000000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨145, true, (26639/200000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 33, 38, 39, 42, 43, 44, 45, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 14, 32, 78, 10, 36, 18], ⟨467, true, (561/4000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 29, 30, 79, 35, 5, 22], ⟨267, true, (161771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 14, 26, 78, 85, 76, 24], ⟨236, true, (31281/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 19, 76, 0, 12, 23, 34], ⟨567, true, (69953/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [49, 31, 76, 77, 30, 15, 27], ⟨67, true, (145487/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [49, 33, 76, 14, 85, 13, 82], ⟨17, true, (64929/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [44, 24, 21, 22, 25, 65, 63], ⟨569, true, (98191/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [45, 65, 20, 14, 73, 46], ⟨157, true, (97201/1000000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (97201/1000000)⟩, ⟨569, true, (98191/500000)⟩, ⟨17, true, (64929/500000)⟩, ⟨67, true, (145487/1000000)⟩, ⟨567, true, (69953/500000)⟩, ⟨236, true, (31281/250000)⟩, ⟨267, true, (161771/1000000)⟩, ⟨467, true, (561/4000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 66, 21, 15, 27, 67, 65], ⟨579, true, (122691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [51, 14, 24, 74, 76, 69, 26], ⟨468, true, (3829/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 2, 23, 30, 77, 70, 27], ⟨478, true, (196113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [52, 4, 73, 76, 77, 17], ⟨136, true, (16749/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [53, 5, 74, 77, 50, 51, 14], ⟨146, false, (270623/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [48, 64, 76, 77, 13, 7, 38], ⟨16, true, (21897/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 70, 13, 72, 96, 94, 48], ⟨27, true, (110129/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [2, 71, 14, 73, 83, 3], ⟨137, true, (74013/500000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (74013/500000)⟩, ⟨27, true, (110129/1000000)⟩, ⟨16, true, (21897/100000)⟩, ⟨146, false, (270623/500000)⟩, ⟨136, true, (16749/100000)⟩, ⟨478, true, (196113/1000000)⟩, ⟨468, true, (3829/31250)⟩, ⟨579, true, (122691/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [49, 66, 68, 72, 17, 13, 38], ⟨237, true, (211831/1000000)⟩⟩, ⟨.polynomial 48, [3, 93, 72], ⟨18, true, (40497/100000)⟩⟩, ⟨.polynomial 69, [13, 47, 68], ⟨69, true, (332383/1000000)⟩⟩, ⟨.polynomial 49, [14, 95, 70], ⟨78, true, (331487/1000000)⟩⟩, ⟨.polynomial 50, [3, 91, 81], ⟨239, true, (397831/1000000)⟩⟩, ⟨.polynomial 52, [19, 92, 71], ⟨269, true, (347771/1000000)⟩⟩, ⟨.polynomial 54, [87, 86, 18], ⟨357, true, (162953/500000)⟩⟩, ⟨.polynomial 55, [88, 85, 16], ⟨359, true, (191191/500000)⟩⟩]
def state24 : List Endpoint := [⟨359, true, (191191/500000)⟩, ⟨357, true, (162953/500000)⟩, ⟨269, true, (347771/1000000)⟩, ⟨239, true, (397831/1000000)⟩, ⟨78, true, (331487/1000000)⟩, ⟨69, true, (332383/1000000)⟩, ⟨18, true, (40497/100000)⟩, ⟨237, true, (211831/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨359, true, (191191/500000)⟩, ⟨357, true, (162953/500000)⟩, ⟨269, true, (347771/1000000)⟩, ⟨239, true, (397831/1000000)⟩, ⟨78, true, (331487/1000000)⟩, ⟨69, true, (332383/1000000)⟩, ⟨18, true, (40497/100000)⟩, ⟨137, true, (74013/500000)⟩, ⟨27, true, (110129/1000000)⟩, ⟨146, false, (270623/500000)⟩, ⟨136, true, (16749/100000)⟩, ⟨478, true, (196113/1000000)⟩, ⟨468, true, (3829/31250)⟩, ⟨579, true, (122691/1000000)⟩, ⟨17, true, (64929/500000)⟩, ⟨567, true, (69953/500000)⟩, ⟨236, true, (31281/250000)⟩, ⟨467, true, (561/4000)⟩, ⟨13, true, (319223/1000000)⟩, ⟨149, true, (65679/500000)⟩, ⟨589, true, (80717/500000)⟩, ⟨689, true, (7771/62500)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨169, false, (617/1250)⟩, ⟨26, true, (22247/200000)⟩, ⟨378, false, (479351/1000000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨145, true, (26639/200000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 18, 20, 21, 23, 24, 26, 27, 36, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [7, 53, 44], ⟨139, true, (167013/500000)⟩⟩, ⟨.polynomial 57, [51, 18, 49], ⟨146, true, (261/800)⟩⟩, ⟨.polynomial 58, [52, 13, 47], ⟨148, true, (382113/1000000)⟩⟩, ⟨.polynomial 60, [64, 13, 63, 60, 37], ⟨346, true, (97237/1000000)⟩⟩, ⟨.polynomial 0, [62, 58, 61, 3, 37], ⟨136, true, (33499/200000)⟩⟩, ⟨.polynomial 61, [57, 24, 56, 2, 34], ⟨489, true, (78027/500000)⟩⟩, ⟨.polynomial 63, [64, 56, 13, 37, 36], ⟨157, true, (19441/200000)⟩⟩, ⟨.polynomial 64, [67, 55, 2, 57, 16], ⟨137, true, (148027/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (148027/1000000)⟩, ⟨157, true, (19441/200000)⟩, ⟨489, true, (78027/500000)⟩, ⟨136, true, (33499/200000)⟩, ⟨346, true, (97237/1000000)⟩, ⟨148, true, (382113/1000000)⟩, ⟨146, true, (261/800)⟩, ⟨139, true, (167013/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [79, 0, 32, 26, 78, 68, 42], ⟨47, true, (35557/250000)⟩⟩, ⟨.polynomial 22, [83, 30, 74, 76, 35, 3, 44], ⟨46, true, (60651/500000)⟩⟩, ⟨.polynomial 23, [83, 33, 80, 72, 18, 30, 49], ⟨257, true, (5957/50000)⟩⟩, ⟨.polynomial 25, [81, 25, 4], ⟨15, true, (320063/1000000)⟩⟩, ⟨.polynomial 66, [28, 77, 8], ⟨234, true, (315361/1000000)⟩⟩, ⟨.polynomial 32, [9, 69, 30], ⟨347, true, (330487/1000000)⟩⟩, ⟨.polynomial 67, [7, 29, 62], ⟨156, true, (330111/1000000)⟩⟩, ⟨.polynomial 40, [17, 51], ⟨256, true, (76863/500000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (76863/500000)⟩, ⟨156, true, (330111/1000000)⟩, ⟨347, true, (330487/1000000)⟩, ⟨234, true, (315361/1000000)⟩, ⟨15, true, (320063/1000000)⟩, ⟨257, true, (5957/50000)⟩, ⟨46, true, (60651/500000)⟩, ⟨47, true, (35557/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [16, 48], ⟨589, true, (166953/1000000)⟩⟩, ⟨.polynomial 68, [63, 26], ⟨149, true, (131387/1000000)⟩⟩, ⟨.polynomial 42, [5], ⟨123, true, (315361/1000000)⟩⟩, ⟨.polynomial 43, [7], ⟨13, true, (320063/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 13, 34, 90, 10, 48, 18], ⟨467, true, (140661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 34, 43, 91, 47, 5, 23], ⟨267, true, (81589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 43, 27, 90, 97, 88, 25], ⟨236, true, (125343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 19, 88, 0, 12, 24, 47], ⟨567, true, (28041/200000)⟩⟩]
def state27 : List Endpoint := [⟨567, true, (28041/200000)⟩, ⟨236, true, (125343/1000000)⟩, ⟨267, true, (81589/500000)⟩, ⟨467, true, (140661/1000000)⟩, ⟨13, true, (320063/1000000)⟩, ⟨123, true, (315361/1000000)⟩, ⟨149, true, (131387/1000000)⟩, ⟨589, true, (166953/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 36, 88, 89, 32, 15, 28], ⟨67, true, (145843/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [61, 38, 88, 14, 97, 13, 94], ⟨17, true, (25999/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [56, 24, 21, 22, 26, 77, 75], ⟨569, true, (100959/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 77, 19, 13, 27, 78, 76], ⟨579, true, (124047/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [62, 13, 23, 85, 89, 88], ⟨346, true, (48619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [63, 14, 24, 86, 88, 81, 26], ⟨468, true, (30919/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 23, 22, 31, 89, 82, 27], ⟨478, true, (401/2000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [64, 4, 85, 88, 61, 62, 13], ⟨146, false, (270621/500000)⟩⟩]
def state28 : List Endpoint := [⟨146, false, (270621/500000)⟩, ⟨478, true, (401/2000)⟩, ⟨468, true, (30919/250000)⟩, ⟨346, true, (48619/500000)⟩, ⟨579, true, (124047/1000000)⟩, ⟨569, true, (100959/500000)⟩, ⟨17, true, (25999/200000)⟩, ⟨67, true, (145843/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨146, false, (270621/500000)⟩, ⟨478, true, (401/2000)⟩, ⟨468, true, (30919/250000)⟩, ⟨346, true, (48619/500000)⟩, ⟨579, true, (124047/1000000)⟩, ⟨569, true, (100959/500000)⟩, ⟨17, true, (25999/200000)⟩, ⟨67, true, (145843/1000000)⟩, ⟨567, true, (28041/200000)⟩, ⟨236, true, (125343/1000000)⟩, ⟨267, true, (81589/500000)⟩, ⟨467, true, (140661/1000000)⟩, ⟨13, true, (320063/1000000)⟩, ⟨123, true, (315361/1000000)⟩, ⟨149, true, (131387/1000000)⟩, ⟨589, true, (166953/1000000)⟩, ⟨256, true, (76863/500000)⟩, ⟨157, true, (19441/200000)⟩, ⟨136, true, (33499/200000)⟩, ⟨239, true, (397831/1000000)⟩, ⟨18, true, (40497/100000)⟩, ⟨27, true, (110129/1000000)⟩, ⟨689, true, (7771/62500)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨169, false, (617/1250)⟩, ⟨26, true, (22247/200000)⟩, ⟨378, false, (479351/1000000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 27, 35, 38, 40, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [28, 43, 55, 56, 12, 6, 20], ⟨16, true, (220219/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [1, 49, 12, 51, 60, 19], ⟨137, true, (37007/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [28, 44, 46, 50, 15, 11, 21], ⟨237, true, (53121/250000)⟩⟩, ⟨.polynomial 71, [71, 9, 20], ⟨15, true, (1601/5000)⟩⟩, ⟨.polynomial 48, [3, 70, 51], ⟨18, true, (406219/1000000)⟩⟩, ⟨.polynomial 49, [12, 71, 48], ⟨78, true, (331843/1000000)⟩⟩, ⟨.polynomial 72, [15, 22, 63], ⟨235, true, (372069/1000000)⟩⟩, ⟨.polynomial 50, [4, 68, 60], ⟨239, true, (99621/250000)⟩⟩]
def state29 : List Endpoint := [⟨239, true, (99621/250000)⟩, ⟨235, true, (372069/1000000)⟩, ⟨78, true, (331843/1000000)⟩, ⟨18, true, (406219/1000000)⟩, ⟨15, true, (1601/5000)⟩, ⟨237, true, (53121/250000)⟩, ⟨137, true, (37007/250000)⟩, ⟨16, true, (220219/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [18, 69, 50], ⟨269, true, (174589/500000)⟩⟩, ⟨.polynomial 73, [12, 65, 20], ⟨347, true, (330899/1000000)⟩⟩, ⟨.polynomial 54, [67, 66, 18], ⟨357, true, (65241/200000)⟩⟩, ⟨.polynomial 55, [68, 65, 16], ⟨359, true, (193959/500000)⟩⟩, ⟨.polynomial 57, [62, 23, 60], ⟨146, true, (326661/1000000)⟩⟩, ⟨.polynomial 58, [63, 14, 58], ⟨148, true, (773/2000)⟩⟩, ⟨.polynomial 74, [31, 22, 62], ⟨156, true, (33041/100000)⟩⟩, ⟨.polynomial 75, [8, 69, 7, 72, 48], ⟨236, true, (25109/200000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (25109/200000)⟩, ⟨156, true, (33041/100000)⟩, ⟨148, true, (773/2000)⟩, ⟨146, true, (326661/1000000)⟩, ⟨359, true, (193959/500000)⟩, ⟨357, true, (65241/200000)⟩, ⟨347, true, (330899/1000000)⟩, ⟨269, true, (174589/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [68, 30, 67, 2, 46], ⟨489, true, (157397/1000000)⟩⟩, ⟨.polynomial 65, [86, 15, 42, 29, 85, 76, 51], ⟨47, true, (35583/250000)⟩⟩, ⟨.polynomial 22, [90, 40, 81, 83, 45, 1, 53], ⟨46, true, (121477/1000000)⟩⟩, ⟨.polynomial 23, [90, 43, 87, 79, 40, 34, 58], ⟨257, true, (119833/1000000)⟩⟩, ⟨.polynomial 66, [4, 83, 23], ⟨234, true, (315783/1000000)⟩⟩, ⟨.polynomial 76, [5, 37, 78], ⟨235, true, (372271/1000000)⟩⟩, ⟨.polynomial 40, [13, 58], ⟨256, true, (38587/250000)⟩⟩, ⟨.polynomial 70, [11, 55], ⟨589, true, (16937/100000)⟩⟩]
def state31 : List Endpoint := [⟨589, true, (16937/100000)⟩, ⟨256, true, (38587/250000)⟩, ⟨235, true, (372271/1000000)⟩, ⟨234, true, (315783/1000000)⟩, ⟨257, true, (119833/1000000)⟩, ⟨46, true, (121477/1000000)⟩, ⟨47, true, (35583/250000)⟩, ⟨489, true, (157397/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [70, 24], ⟨149, true, (32847/250000)⟩⟩, ⟨.polynomial 42, [4], ⟨123, true, (315783/1000000)⟩⟩, ⟨.polynomial 43, [22], ⟨13, true, (1601/5000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 44, 33, 95, 8, 56, 14], ⟨467, true, (17593/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 32, 51, 96, 55, 5, 19], ⟨267, true, (40889/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 32, 92, 13, 9, 18, 54], ⟨567, true, (2807/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [67, 32, 92, 93, 51, 12, 24], ⟨67, true, (36477/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [67, 35, 92, 11, 101, 27, 98], ⟨17, true, (130017/1000000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (130017/1000000)⟩, ⟨67, true, (36477/250000)⟩, ⟨567, true, (2807/20000)⟩, ⟨267, true, (40889/250000)⟩, ⟨467, true, (17593/125000)⟩, ⟨13, true, (1601/5000)⟩, ⟨123, true, (315783/1000000)⟩, ⟨149, true, (32847/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨17, true, (130017/1000000)⟩, ⟨67, true, (36477/250000)⟩, ⟨567, true, (2807/20000)⟩, ⟨267, true, (40889/250000)⟩, ⟨467, true, (17593/125000)⟩, ⟨13, true, (1601/5000)⟩, ⟨123, true, (315783/1000000)⟩, ⟨149, true, (32847/250000)⟩, ⟨589, true, (16937/100000)⟩, ⟨256, true, (38587/250000)⟩, ⟨235, true, (372271/1000000)⟩, ⟨156, true, (33041/100000)⟩, ⟨148, true, (773/2000)⟩, ⟨146, true, (326661/1000000)⟩, ⟨359, true, (193959/500000)⟩, ⟨357, true, (65241/200000)⟩, ⟨347, true, (330899/1000000)⟩, ⟨269, true, (174589/500000)⟩, ⟨239, true, (99621/250000)⟩, ⟨18, true, (406219/1000000)⟩, ⟨137, true, (37007/250000)⟩, ⟨346, true, (48619/500000)⟩, ⟨157, true, (19441/200000)⟩, ⟨136, true, (33499/200000)⟩, ⟨27, true, (110129/1000000)⟩, ⟨689, true, (7771/62500)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨169, false, (617/1250)⟩, ⟨26, true, (22247/200000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 35, 49, 50, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [37, 25, 17, 62, 70, 19, 67], ⟨16, true, (55267/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [34, 14, 24, 22, 15, 53, 51], ⟨569, true, (204141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [35, 53, 22, 18, 16, 54, 52], ⟨579, true, (124641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [39, 14, 26, 60, 61, 56, 15], ⟨468, true, (124141/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 26, 24, 19, 62, 57, 16], ⟨478, true, (202231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [40, 3, 60, 62, 15, 23], ⟨236, true, (62789/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [35, 50, 52, 55, 12, 0, 24], ⟨237, true, (212833/1000000)⟩⟩, ⟨.polynomial 71, [75, 7, 29], ⟨15, true, (160111/500000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (160111/500000)⟩, ⟨237, true, (212833/1000000)⟩, ⟨236, true, (62789/500000)⟩, ⟨478, true, (202231/1000000)⟩, ⟨468, true, (124141/1000000)⟩, ⟨579, true, (124641/1000000)⟩, ⟨569, true, (204141/1000000)⟩, ⟨16, true, (55267/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [7, 74, 56], ⟨18, true, (101767/250000)⟩⟩, ⟨.polynomial 49, [10, 75, 54], ⟨78, true, (82977/250000)⟩⟩, ⟨.polynomial 72, [4, 19, 67], ⟨235, true, (186463/500000)⟩⟩, ⟨.polynomial 50, [4, 72, 65], ⟨239, true, (398833/1000000)⟩⟩, ⟨.polynomial 52, [15, 73, 56], ⟨269, true, (87389/250000)⟩⟩, ⟨.polynomial 73, [34, 69, 17], ⟨347, true, (165491/500000)⟩⟩, ⟨.polynomial 54, [71, 70, 16], ⟨357, true, (6527/20000)⟩⟩, ⟨.polynomial 55, [72, 70, 13], ⟨359, true, (390141/1000000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (390141/1000000)⟩, ⟨357, true, (6527/20000)⟩, ⟨347, true, (165491/500000)⟩, ⟨269, true, (87389/250000)⟩, ⟨239, true, (398833/1000000)⟩, ⟨235, true, (186463/500000)⟩, ⟨78, true, (82977/250000)⟩, ⟨18, true, (101767/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [67, 20, 65], ⟨146, true, (40843/125000)⟩⟩, ⟨.polynomial 58, [68, 12, 64], ⟨148, true, (388231/1000000)⟩⟩, ⟨.polynomial 74, [40, 20, 67], ⟨156, true, (66111/200000)⟩⟩, ⟨.polynomial 75, [8, 74, 7, 76, 54], ⟨236, true, (62871/500000)⟩⟩, ⟨.polynomial 61, [73, 27, 72, 2, 52], ⟨489, true, (157923/1000000)⟩⟩, ⟨.polynomial 65, [90, 41, 49, 26, 89, 80, 57], ⟨47, true, (142349/1000000)⟩⟩, ⟨.polynomial 22, [94, 47, 85, 87, 52, 1, 59], ⟨46, true, (60773/500000)⟩⟩, ⟨.polynomial 23, [94, 50, 91, 83, 47, 31, 64], ⟨257, true, (120137/1000000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (120137/1000000)⟩, ⟨46, true, (60773/500000)⟩, ⟨47, true, (142349/1000000)⟩, ⟨489, true, (157923/1000000)⟩, ⟨236, true, (62871/500000)⟩, ⟨156, true, (66111/200000)⟩, ⟨148, true, (388231/1000000)⟩, ⟨146, true, (40843/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [4, 87, 45], ⟨234, true, (15799/50000)⟩⟩, ⟨.polynomial 76, [5, 34, 82], ⟨235, true, (37309/100000)⟩⟩, ⟨.polynomial 40, [13, 64], ⟨256, true, (30903/200000)⟩⟩, ⟨.polynomial 70, [11, 61], ⟨589, true, (170341/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨123, true, (15799/50000)⟩⟩, ⟨.polynomial 43, [21], ⟨13, true, (160111/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 52, 30, 98, 7, 61, 13], ⟨467, true, (70383/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [73, 28, 57, 99, 61, 4, 18], ⟨267, true, (81829/500000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (81829/500000)⟩, ⟨467, true, (70383/500000)⟩, ⟨13, true, (160111/500000)⟩, ⟨123, true, (15799/50000)⟩, ⟨589, true, (170341/1000000)⟩, ⟨256, true, (30903/200000)⟩, ⟨235, true, (37309/100000)⟩, ⟨234, true, (15799/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 53, 95, 12, 8, 17, 60], ⟨567, true, (28083/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 29, 95, 96, 57, 11, 23], ⟨67, true, (456/3125)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [72, 31, 95, 10, 104, 26, 101], ⟨17, true, (130021/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [72, 60, 22, 97, 105, 26, 102], ⟨16, true, (110777/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [69, 19, 59, 57, 20, 88, 86], ⟨569, true, (205007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [70, 88, 57, 23, 21, 89, 87], ⟨579, true, (1561/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [74, 19, 61, 95, 96, 91, 20], ⟨468, true, (4973/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [75, 61, 59, 24, 97, 92, 21], ⟨478, true, (8117/40000)⟩⟩]
def state37 : List Endpoint := [⟨478, true, (8117/40000)⟩, ⟨468, true, (4973/40000)⟩, ⟨579, true, (1561/12500)⟩, ⟨569, true, (205007/1000000)⟩, ⟨16, true, (110777/500000)⟩, ⟨17, true, (130021/1000000)⟩, ⟨67, true, (456/3125)⟩, ⟨567, true, (28083/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨478, true, (8117/40000)⟩, ⟨468, true, (4973/40000)⟩, ⟨579, true, (1561/12500)⟩, ⟨569, true, (205007/1000000)⟩, ⟨16, true, (110777/500000)⟩, ⟨17, true, (130021/1000000)⟩, ⟨67, true, (456/3125)⟩, ⟨567, true, (28083/200000)⟩, ⟨267, true, (81829/500000)⟩, ⟨467, true, (70383/500000)⟩, ⟨13, true, (160111/500000)⟩, ⟨123, true, (15799/50000)⟩, ⟨589, true, (170341/1000000)⟩, ⟨256, true, (30903/200000)⟩, ⟨235, true, (37309/100000)⟩, ⟨239, true, (398833/1000000)⟩, ⟨149, true, (32847/250000)⟩, ⟨137, true, (37007/250000)⟩, ⟨346, true, (48619/500000)⟩, ⟨157, true, (19441/200000)⟩, ⟨136, true, (33499/200000)⟩, ⟨27, true, (110129/1000000)⟩, ⟨689, true, (7771/62500)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨169, false, (617/1250)⟩, ⟨26, true, (22247/200000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨389, false, (36165542842383/62750000000000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 28, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [32, 3, 52, 54, 14, 15], ⟨236, true, (15721/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [27, 42, 44, 47, 12, 0, 16], ⟨237, true, (106527/500000)⟩⟩, ⟨.polynomial 48, [6, 65, 47], ⟨18, true, (203777/500000)⟩⟩, ⟨.polynomial 49, [9, 66, 45], ⟨78, true, (4149/12500)⟩⟩, ⟨.polynomial 72, [3, 17, 58], ⟨235, true, (373283/1000000)⟩⟩, ⟨.polynomial 50, [3, 63, 56], ⟨239, true, (199527/500000)⟩⟩, ⟨.polynomial 52, [14, 64, 47], ⟨269, true, (174829/500000)⟩⟩, ⟨.polynomial 73, [25, 60, 16], ⟨347, true, (82751/250000)⟩⟩]
def state38 : List Endpoint := [⟨347, true, (82751/250000)⟩, ⟨269, true, (174829/500000)⟩, ⟨239, true, (199527/500000)⟩, ⟨235, true, (373283/1000000)⟩, ⟨78, true, (4149/12500)⟩, ⟨18, true, (203777/500000)⟩, ⟨237, true, (106527/500000)⟩, ⟨236, true, (15721/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [62, 61, 15], ⟨357, true, (65283/200000)⟩⟩, ⟨.polynomial 55, [63, 61, 12], ⟨359, true, (391007/1000000)⟩⟩, ⟨.polynomial 57, [58, 19, 56], ⟨146, true, (163383/500000)⟩⟩, ⟨.polynomial 58, [59, 11, 55], ⟨148, true, (15557/40000)⟩⟩, ⟨.polynomial 75, [7, 64, 6, 66, 44], ⟨236, true, (31459/250000)⟩⟩, ⟨.polynomial 61, [63, 29, 62, 1, 42], ⟨489, true, (79067/500000)⟩⟩, ⟨.polynomial 65, [80, 31, 39, 24, 79, 70, 47], ⟨47, true, (142351/1000000)⟩⟩, ⟨.polynomial 22, [84, 37, 75, 77, 42, 1, 49], ⟨46, true, (121573/1000000)⟩⟩]
def state39 : List Endpoint := [⟨46, true, (121573/1000000)⟩, ⟨47, true, (142351/1000000)⟩, ⟨489, true, (79067/500000)⟩, ⟨236, true, (31459/250000)⟩, ⟨148, true, (15557/40000)⟩, ⟨146, true, (163383/500000)⟩, ⟨359, true, (391007/1000000)⟩, ⟨357, true, (65283/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 23, [84, 40, 81, 73, 37, 28, 54], ⟨257, true, (120259/1000000)⟩⟩, ⟨.polynomial 66, [4, 77, 35], ⟨234, true, (158037/500000)⟩⟩, ⟨.polynomial 76, [5, 31, 72], ⟨235, true, (373351/1000000)⟩⟩, ⟨.polynomial 40, [12, 54], ⟨256, true, (483/3125)⟩⟩, ⟨.polynomial 70, [10, 51], ⟨589, true, (170719/1000000)⟩⟩, ⟨.polynomial 42, [3], ⟨123, true, (158037/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 41, 27, 87, 6, 50, 11], ⟨467, true, (140773/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [62, 25, 46, 88, 50, 3, 16], ⟨267, true, (32737/200000)⟩⟩]
def state40 : List Endpoint := [⟨267, true, (32737/200000)⟩, ⟨467, true, (140773/1000000)⟩, ⟨123, true, (158037/500000)⟩, ⟨589, true, (170719/1000000)⟩, ⟨256, true, (483/3125)⟩, ⟨235, true, (373351/1000000)⟩, ⟨234, true, (158037/500000)⟩, ⟨257, true, (120259/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 42, 84, 11, 7, 15, 49], ⟨567, true, (70221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 26, 84, 85, 46, 10, 21], ⟨67, true, (72961/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [60, 48, 19, 85, 93, 23, 90], ⟨16, true, (22179/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [57, 16, 47, 45, 17, 76, 74], ⟨569, true, (205341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [58, 76, 45, 20, 18, 77, 75], ⟨579, true, (124973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 48, 46, 20, 84, 79, 17], ⟨478, true, (40641/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [62, 2, 82, 84, 11, 24], ⟨236, true, (125847/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [57, 72, 74, 77, 9, 0, 25], ⟨237, true, (213163/1000000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (213163/1000000)⟩, ⟨236, true, (125847/1000000)⟩, ⟨478, true, (40641/200000)⟩, ⟨579, true, (124973/1000000)⟩, ⟨569, true, (205341/1000000)⟩, ⟨16, true, (22179/100000)⟩, ⟨67, true, (72961/500000)⟩, ⟨567, true, (70221/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨237, true, (213163/1000000)⟩, ⟨236, true, (125847/1000000)⟩, ⟨478, true, (40641/200000)⟩, ⟨579, true, (124973/1000000)⟩, ⟨569, true, (205341/1000000)⟩, ⟨16, true, (22179/100000)⟩, ⟨67, true, (72961/500000)⟩, ⟨567, true, (70221/500000)⟩, ⟨267, true, (32737/200000)⟩, ⟨467, true, (140773/1000000)⟩, ⟨589, true, (170719/1000000)⟩, ⟨256, true, (483/3125)⟩, ⟨17, true, (130021/1000000)⟩, ⟨149, true, (32847/250000)⟩, ⟨137, true, (37007/250000)⟩, ⟨346, true, (48619/500000)⟩, ⟨157, true, (19441/200000)⟩, ⟨136, true, (33499/200000)⟩, ⟨27, true, (110129/1000000)⟩, ⟨689, true, (7771/62500)⟩, ⟨79, true, (11737/125000)⟩, ⟨789, true, (12671/100000)⟩, ⟨457, true, (53901/500000)⟩, ⟨26, true, (22247/200000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨359, false, (143270809/251000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 37, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [5, 56, 38], ⟨18, true, (40779/100000)⟩⟩, ⟨.polynomial 49, [7, 57, 37], ⟨78, true, (165961/500000)⟩⟩, ⟨.polynomial 72, [3, 13, 49], ⟨235, true, (373407/1000000)⟩⟩, ⟨.polynomial 50, [3, 54, 47], ⟨239, true, (399163/1000000)⟩⟩, ⟨.polynomial 52, [12, 55, 39], ⟨269, true, (69937/200000)⟩⟩, ⟨.polynomial 73, [20, 51, 14], ⟨347, true, (331011/1000000)⟩⟩, ⟨.polynomial 54, [53, 52, 13], ⟨357, true, (163221/500000)⟩⟩, ⟨.polynomial 55, [54, 52, 11], ⟨359, true, (391341/1000000)⟩⟩]
def state42 : List Endpoint := [⟨359, true, (391341/1000000)⟩, ⟨357, true, (163221/500000)⟩, ⟨347, true, (331011/1000000)⟩, ⟨269, true, (69937/200000)⟩, ⟨239, true, (399163/1000000)⟩, ⟨235, true, (373407/1000000)⟩, ⟨78, true, (165961/500000)⟩, ⟨18, true, (40779/100000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 57, [49, 17, 47], ⟨146, true, (326773/1000000)⟩⟩, ⟨.polynomial 58, [50, 11, 46], ⟨148, true, (77841/200000)⟩⟩, ⟨.polynomial 75, [7, 55, 6, 57, 37], ⟨236, true, (62937/500000)⟩⟩, ⟨.polynomial 61, [54, 24, 53, 1, 36], ⟨489, true, (158219/1000000)⟩⟩, ⟨.polynomial 22, [73, 31, 65, 67, 35, 0, 41], ⟨46, true, (7599/62500)⟩⟩, ⟨.polynomial 23, [73, 34, 71, 63, 31, 23, 45], ⟨257, true, (120307/1000000)⟩⟩, ⟨.polynomial 40, [9, 44], ⟨256, true, (38643/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 31, 27, 73, 2, 39, 6], ⟨467, true, (17597/125000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (17597/125000)⟩, ⟨256, true, (38643/250000)⟩, ⟨257, true, (120307/1000000)⟩, ⟨46, true, (7599/62500)⟩, ⟨489, true, (158219/1000000)⟩, ⟨236, true, (62937/500000)⟩, ⟨148, true, (77841/200000)⟩, ⟨146, true, (326773/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 19, 36, 74, 39, 1, 11], ⟨267, true, (163693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 32, 70, 6, 3, 10, 39], ⟨567, true, (140453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 37, 13, 70, 77, 17, 75], ⟨16, true, (221897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [45, 10, 36, 34, 11, 61, 59], ⟨569, true, (20547/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 61, 34, 14, 12, 62, 60], ⟨579, true, (125009/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 37, 35, 14, 69, 64, 11], ⟨478, true, (101659/500000)⟩⟩, ⟨.polynomial 48, [3, 78, 60], ⟨18, true, (407897/1000000)⟩⟩, ⟨.polynomial 52, [6, 74, 58], ⟨269, true, (349693/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (349693/1000000)⟩, ⟨18, true, (407897/1000000)⟩, ⟨478, true, (101659/500000)⟩, ⟨579, true, (125009/1000000)⟩, ⟨569, true, (20547/100000)⟩, ⟨16, true, (221897/1000000)⟩, ⟨567, true, (140453/1000000)⟩, ⟨267, true, (163693/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨269, true, (349693/1000000)⟩, ⟨18, true, (407897/1000000)⟩, ⟨478, true, (101659/500000)⟩, ⟨579, true, (125009/1000000)⟩, ⟨569, true, (20547/100000)⟩, ⟨567, true, (140453/1000000)⟩, ⟨467, true, (17597/125000)⟩, ⟨78, true, (165961/500000)⟩, ⟨17, true, (130021/1000000)⟩, ⟨149, true, (32847/250000)⟩, ⟨137, true, (37007/250000)⟩, ⟨346, true, (48619/500000)⟩, ⟨157, true, (19441/200000)⟩, ⟨136, true, (33499/200000)⟩, ⟨689, true, (7771/62500)⟩, ⟨79, true, (11737/125000)⟩, ⟨26, true, (22247/200000)⟩, ⟨456, true, (107927/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (53802395079/63001000000)⟩, ⟨259, false, (143270809/251000000)⟩, ⟨59, false, (1575978899/3150050000)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 6, 8, 22, 36, 37, 38, 39, 40, 41, 43, 44, 47, 48, 49, 50, 52, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 73, [11, 34, 6], ⟨347, true, (165507/500000)⟩⟩, ⟨.polynomial 54, [36, 35, 6], ⟨357, true, (326453/1000000)⟩⟩, ⟨.polynomial 55, [37, 35, 6], ⟨359, true, (39147/100000)⟩⟩, ⟨.polynomial 57, [33, 9, 31], ⟨146, true, (40847/125000)⟩⟩, ⟨.polynomial 58, [34, 6, 30], ⟨148, true, (194659/500000)⟩⟩, ⟨.polynomial 74, [17, 10, 33], ⟨156, true, (165329/500000)⟩⟩, ⟨.polynomial 61, [38, 15, 37, 1, 24], ⟨489, true, (158253/1000000)⟩⟩, ⟨.polynomial 22, [55, 21, 48, 50, 23, 0, 28], ⟨46, true, (121589/1000000)⟩⟩]
def state45 : List Endpoint := [⟨46, true, (121589/1000000)⟩, ⟨489, true, (158253/1000000)⟩, ⟨156, true, (165329/500000)⟩, ⟨148, true, (194659/500000)⟩, ⟨146, true, (40847/125000)⟩, ⟨359, true, (39147/100000)⟩, ⟨357, true, (326453/1000000)⟩, ⟨347, true, (165507/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 40, [8, 30], ⟨256, true, (6183/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [33, 21, 17, 55, 1, 26, 5], ⟨467, true, (140777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [33, 13, 25, 56, 26, 1, 10], ⟨267, true, (32739/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [32, 25, 11, 51, 58, 12, 56], ⟨16, true, (27743/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [31, 8, 25, 23, 9, 43, 41], ⟨569, true, (205519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [32, 43, 23, 12, 10, 44, 42], ⟨579, true, (125023/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [34, 8, 27, 49, 50, 46, 9], ⟨468, true, (3111/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 27, 25, 13, 51, 47, 10], ⟨478, true, (50841/250000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (50841/250000)⟩, ⟨468, true, (3111/25000)⟩, ⟨579, true, (125023/1000000)⟩, ⟨569, true, (205519/1000000)⟩, ⟨16, true, (27743/125000)⟩, ⟨267, true, (32739/200000)⟩, ⟨467, true, (140777/1000000)⟩, ⟨256, true, (6183/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 47, [62, 31, 2], ⟨59, true, (311919/1000000)⟩⟩, ⟨.polynomial 48, [5, 61, 44], ⟨18, true, (50993/125000)⟩⟩, ⟨.polynomial 51, [59, 58, 3], ⟨248, true, (7761/25000)⟩⟩, ⟨.polynomial 52, [8, 58, 44], ⟨269, true, (69939/200000)⟩⟩, ⟨.polynomial 73, [31, 54, 10], ⟨347, true, (66203/200000)⟩⟩, ⟨.polynomial 55, [56, 54, 8], ⟨359, true, (391519/1000000)⟩⟩, ⟨.polynomial 57, [52, 12, 50], ⟨146, true, (326777/1000000)⟩⟩, ⟨.polynomial 58, [53, 7, 49], ⟨148, true, (97341/250000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (97341/250000)⟩, ⟨146, true, (326777/1000000)⟩, ⟨359, true, (391519/1000000)⟩, ⟨347, true, (66203/200000)⟩, ⟨269, true, (69939/200000)⟩, ⟨248, true, (7761/25000)⟩, ⟨18, true, (50993/125000)⟩, ⟨59, true, (311919/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨148, true, (97341/250000)⟩, ⟨146, true, (326777/1000000)⟩, ⟨359, true, (391519/1000000)⟩, ⟨347, true, (66203/200000)⟩, ⟨269, true, (69939/200000)⟩, ⟨248, true, (7761/25000)⟩, ⟨18, true, (50993/125000)⟩, ⟨59, true, (311919/1000000)⟩, ⟨78, true, (165961/500000)⟩, ⟨137, true, (37007/250000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (173361/200000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 31, 34, 42, 43, 53, 54, 55, 57, 59, 60, 61, 62, 63, 66, 67, 68, 70, 71, 73] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [11, 13, 9, 3, 2, 14, 12], ⟨579, true, (31257/250000)⟩⟩]
def state48 : List Endpoint := [⟨579, true, (31257/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-50993/125000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-311919/1000000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-391519/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-97341/250000),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-31257/250000),[])]
def factor8 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-326777/1000000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-165961/500000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-69939/200000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-7761/25000),[])]
def factor28 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor30 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (50993/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((50993/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (311919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((311919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (391519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((391519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (97341/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((97341/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (31257/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((31257/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (326777/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((326777/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (165961/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((165961/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (69939/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((69939/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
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
  · have he := hb (⟨248, true, (7761/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((7761/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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

def terminalBox : Box := [((126079/1000000),(212417/500000)), ((16401/125000),(306247/1000000)), ((41653/62500),(868789/1000000)), ((311751/500000),(417421/500000)), ((41653/62500),(868789/1000000)), ((311751/500000),(417421/500000)), ((280051/500000),(387907/500000)), ((219079/1000000),(508079/1000000)), ((160277/500000),(252889/500000)), ((552171/1000000),(23183/31250)), ((847207/1000000),1), ((126079/1000000),(111373/250000)), ((76729191/251000000),(238659/500000)), ((215529/250000),1)]

def box0 : Box := [((31/251),(453541/1000000)), ((31/251),(76573/250000)), ((107207/200000),(220/251)), ((300321/500000),(220/251)), ((132313/200000),(220/251)), ((107207/200000),(220/251)), ((56483/125000),(156699/200000)), ((43301/200000),(275721/500000)), ((43301/200000),(275721/500000)), ((56483/125000),(156699/200000)), ((840007/1000000),1), ((31/251),(487131/1000000)), ((76729191/251000000),(30311/62500)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(468551/1000000)⟩, ⟨1,0,false,(453541/1000000)⟩, ⟨1,4,true,(132313/200000)⟩, ⟨2,1,false,(76573/250000)⟩, ⟨2,10,true,(840007/1000000)⟩, ⟨3,12,false,(30311/62500)⟩, ⟨4,11,false,(487131/1000000)⟩, ⟨5,3,true,(300321/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(453541/1000000)), ((31/251),(76573/250000)), ((107207/200000),(220/251)), ((300321/500000),(220/251)), ((132313/200000),(220/251)), ((107207/200000),(837071/1000000)), ((102529/200000),(156699/200000)), ((43301/200000),(270591/500000)), ((29883/100000),(536201/1000000)), ((455427/1000000),(765811/1000000)), ((840007/1000000),1), ((31/251),(487131/1000000)), ((76729191/251000000),(30311/62500)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(837071/1000000)⟩, ⟨7,9,false,(780961/1000000)⟩, ⟨8,7,false,(270591/500000)⟩, ⟨9,9,false,(765811/1000000)⟩, ⟨10,8,false,(536201/1000000)⟩, ⟨11,8,true,(29883/100000)⟩, ⟨12,9,true,(455427/1000000)⟩, ⟨13,6,true,(102529/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(453541/1000000)), ((32673/250000),(76573/250000)), ((132313/200000),(869669/1000000)), ((300321/500000),(8351/10000)), ((132313/200000),(869669/1000000)), ((300321/500000),(8351/10000)), ((102529/200000),(156699/200000)), ((43301/200000),(270591/500000)), ((29883/100000),(536201/1000000)), ((455427/1000000),(765811/1000000)), ((840007/1000000),1), ((31/251),(487131/1000000)), ((76729191/251000000),(30311/62500)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨14,3,false,(837071/1000000)⟩, ⟨14,5,true,(300321/500000)⟩, ⟨15,2,true,(132313/200000)⟩, ⟨16,2,false,(869669/1000000)⟩, ⟨17,4,false,(869669/1000000)⟩, ⟨18,3,false,(8351/10000)⟩, ⟨19,5,false,(8351/10000)⟩, ⟨20,1,true,(32673/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125849/1000000),(425749/1000000)), ((32781/250000),(76573/250000)), ((132313/200000),(869669/1000000)), ((300321/500000),(8351/10000)), ((662519/1000000),(869669/1000000)), ((300321/500000),(8351/10000)), ((102529/200000),(156699/200000)), ((43301/200000),(270591/500000)), ((29883/100000),(536201/1000000)), ((46323/100000),(765811/1000000)), ((840007/1000000),1), ((125923/1000000),(477811/1000000)), ((76729191/251000000),(30311/62500)), ((102339/125000),1)]
def cutGroup3 : List Cut := [⟨21,0,false,(425749/1000000)⟩, ⟨22,9,true,(46323/100000)⟩, ⟨23,0,true,(125849/1000000)⟩, ⟨24,1,true,(32781/250000)⟩, ⟨25,13,true,(102339/125000)⟩, ⟨1,4,true,(662519/1000000)⟩, ⟨26,11,true,(125923/1000000)⟩, ⟨27,11,false,(477811/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125849/1000000),(425749/1000000)), ((32781/250000),(306281/1000000)), ((132313/200000),(868863/1000000)), ((155531/250000),(8351/10000)), ((662519/1000000),(869669/1000000)), ((300321/500000),(8351/10000)), ((102529/200000),(156699/200000)), ((43301/200000),(270591/500000)), ((29883/100000),(536201/1000000)), ((46323/100000),(765811/1000000)), ((423553/500000),1), ((125923/1000000),(55717/125000)), ((76729191/251000000),(9563/20000)), ((25751/31250),1)]
def cutGroup4 : List Cut := [⟨2,1,false,(306281/1000000)⟩, ⟨2,10,true,(423553/500000)⟩, ⟨2,13,true,(25751/31250)⟩, ⟨28,2,false,(868863/1000000)⟩, ⟨29,3,true,(621817/1000000)⟩, ⟨3,12,false,(9563/20000)⟩, ⟨4,11,false,(55717/125000)⟩, ⟨5,3,true,(155531/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125849/1000000),(425749/1000000)), ((32781/250000),(306281/1000000)), ((132313/200000),(868863/1000000)), ((155531/250000),(8351/10000)), ((662519/1000000),(869669/1000000)), ((300321/500000),(8351/10000)), ((102529/200000),(776273/1000000)), ((109443/500000),(508323/1000000)), ((317197/1000000),(506703/1000000)), ((133289/250000),(7421/10000)), ((423553/500000),1), ((125923/1000000),(55717/125000)), ((76729191/251000000),(9563/20000)), ((211989/250000),1)]
def cutGroup5 : List Cut := [⟨6,13,true,(211989/250000)⟩, ⟨8,7,false,(508323/1000000)⟩, ⟨9,9,false,(7421/10000)⟩, ⟨10,8,false,(506703/1000000)⟩, ⟨10,9,true,(133289/250000)⟩, ⟨30,7,true,(109443/500000)⟩, ⟨11,8,true,(317197/1000000)⟩, ⟨31,6,false,(776273/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((6303/50000),(425749/1000000)), ((32781/250000),(306281/1000000)), ((662519/1000000),(868837/1000000)), ((155531/250000),(8351/10000)), ((662519/1000000),(868863/1000000)), ((155531/250000),(8351/10000)), ((557907/1000000),(776273/1000000)), ((109443/500000),(508323/1000000)), ((317197/1000000),(506703/1000000)), ((133289/250000),(7421/10000)), ((423553/500000),1), ((6303/50000),(55717/125000)), ((76729191/251000000),(9563/20000)), ((211989/250000),1)]
def cutGroup6 : List Cut := [⟨13,6,true,(519029/1000000)⟩, ⟨32,6,true,(557907/1000000)⟩, ⟨14,5,true,(155531/250000)⟩, ⟨15,2,true,(662519/1000000)⟩, ⟨15,4,false,(868863/1000000)⟩, ⟨33,0,true,(6303/50000)⟩, ⟨34,11,true,(6303/50000)⟩, ⟨16,2,false,(868837/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126079/1000000),(425113/1000000)), ((16401/125000),(306281/1000000)), ((662519/1000000),(868837/1000000)), ((155531/250000),(104357/125000)), ((165653/250000),(868837/1000000)), ((155531/250000),(104357/125000)), ((557907/1000000),(776273/1000000)), ((109443/500000),(508323/1000000)), ((317197/1000000),(506703/1000000)), ((133289/250000),(7421/10000)), ((423553/500000),1), ((126079/1000000),(55717/125000)), ((76729191/251000000),(9563/20000)), ((211989/250000),1)]
def cutGroup7 : List Cut := [⟨17,4,false,(868837/1000000)⟩, ⟨18,3,false,(104357/125000)⟩, ⟨19,5,false,(104357/125000)⟩, ⟨20,1,true,(16401/125000)⟩, ⟨21,0,false,(425113/1000000)⟩, ⟨23,0,true,(126079/1000000)⟩, ⟨1,4,true,(165653/250000)⟩, ⟨26,11,true,(126079/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126079/1000000),(425113/1000000)), ((16401/125000),(306247/1000000)), ((662519/1000000),(868789/1000000)), ((311751/500000),(104357/125000)), ((41653/62500),(868837/1000000)), ((155531/250000),(104357/125000)), ((557907/1000000),(776273/1000000)), ((109443/500000),(508323/1000000)), ((317197/1000000),(506703/1000000)), ((133289/250000),(7421/10000)), ((847207/1000000),1), ((126079/1000000),(111373/250000)), ((76729191/251000000),(238659/500000)), ((211989/250000),1)]
def cutGroup8 : List Cut := [⟨2,1,false,(306247/1000000)⟩, ⟨2,10,true,(847207/1000000)⟩, ⟨28,2,false,(868789/1000000)⟩, ⟨29,3,true,(622249/1000000)⟩, ⟨3,4,true,(41653/62500)⟩, ⟨3,12,false,(238659/500000)⟩, ⟨4,11,false,(111373/250000)⟩, ⟨5,3,true,(311751/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126079/1000000),(212417/500000)), ((16401/125000),(306247/1000000)), ((662519/1000000),(868789/1000000)), ((311751/500000),(104357/125000)), ((41653/62500),(868837/1000000)), ((155531/250000),(104357/125000)), ((557907/1000000),(776273/1000000)), ((219079/1000000),(508079/1000000)), ((160277/500000),(252889/500000)), ((552171/1000000),(23183/31250)), ((847207/1000000),1), ((126079/1000000),(111373/250000)), ((76729191/251000000),(238659/500000)), ((215529/250000),1)]
def cutGroup9 : List Cut := [⟨6,13,true,(215529/250000)⟩, ⟨8,7,false,(508079/1000000)⟩, ⟨9,9,false,(23183/31250)⟩, ⟨10,0,false,(212417/500000)⟩, ⟨10,8,false,(252889/500000)⟩, ⟨10,9,true,(552171/1000000)⟩, ⟨30,7,true,(219079/1000000)⟩, ⟨11,8,true,(160277/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨31,6,false,(387907/500000)⟩, ⟨32,6,true,(280051/500000)⟩, ⟨14,5,true,(311751/500000)⟩, ⟨15,2,true,(41653/62500)⟩, ⟨15,4,false,(868789/1000000)⟩, ⟨18,3,false,(417421/500000)⟩, ⟨19,5,false,(417421/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  exact coordinate_bounds p hbox hs hstate48


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-59192692373/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-55261431753/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((5002251639/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-102594092927/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-19486487167/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-41753744873/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((15980388409/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((1975649849/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-225371386723/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-178021155351/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-131934874571/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-52453239977/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-16067/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-11382344269/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-4487176518461/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((6658096047/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-16969331457/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (2,6,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb20 := (Bracket.fact (3,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb21 := (Bracket.fact (8,1,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (8,1,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨389, false, (31015130399861/62750000000000)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨138, false, (719200589/1250000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨269, false, (152201325840343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨125, false, (193970172091/250000000000)⟩, ⟨124, false, (417421/500000)⟩, ⟨235, false, (737581/1000000)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨89, false, (873921/1000000)⟩, ⟨18, false, (708763/1000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨14, false, (708763/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (199702271253/500000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (46912751561/500000000000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (178601026959/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨127, true, (178021155351/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (311751/500000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (198892546371/1000000000000)⟩, ⟨123, true, (112293021951/500000000000)⟩, ⟨235, true, (360201/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (13909293017/125000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (46288948779/100000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (27369444961/125000000000)⟩, ⟨39, true, (10574502342763/25100000000000)⟩, ⟨35, true, (41653/62500)⟩, ⟨29, true, (6782799857757/50200000000000)⟩, ⟨27, true, (48160903451/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (31015130399861/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((31015130399861/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (10038514059/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((10038514059/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (719200589/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((719200589/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (8833553/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((8833553/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (868789/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((868789/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (79657937406197/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((79657937406197/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (417421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((417421/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (212545038259343/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((212545038259343/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (152201325840343/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((152201325840343/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1959390413/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1959390413/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (8833553/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((8833553/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (193970172091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((193970172091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (417421/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((417421/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (737581/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((737581/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (307881798601/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((307881798601/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (873921/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((873921/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (708763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((708763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (7719827471313/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((7719827471313/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (615765498007/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((615765498007/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (708763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((708763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (199702271253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-199702271253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (46912751561/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-46912751561/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (82579/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-82579/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (178601026959/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-178601026959/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (131211/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-131211/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (27849564270297/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-27849564270297/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (178021155351/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-178021155351/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (311751/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-311751/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (56029827909/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-56029827909/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (198892546371/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-198892546371/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,1) true (112293021951/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-112293021951/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (360201/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-360201/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (13909293017/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-13909293017/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (46288948779/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-46288948779/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (27369444961/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-27369444961/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (10574502342763/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-10574502342763/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (41653/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-41653/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (6782799857757/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-6782799857757/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (48160903451/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-48160903451/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (4967263099/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-4967263099/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (23918109623/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-23918109623/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,5,6,9⟩
def clause : Clause := [[(-1,[235, 369]), (1,[236, 359]), (-1,[239, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (-1,[57, 124]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (-1,[357, 29]), (-1,[57, 239]), (1,[37, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (-1,[157, 29]), (1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 9 3 1 7 8
def clause : Clause := [[(1,[137, 289]), (-1,[178, 239]), (-1,[378, 129]), (-1,[138, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 2 6 7 8
def clause : Clause := [[(1,[267, 389]), (-1,[678, 239]), (-1,[278, 369]), (-1,[268, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(1,[467, 389]), (-1,[678, 349]), (-1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,6,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (-1,[456, 239]), (1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (1,[46, 128]), (-1,[26, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 72, 26], ⟨18, true, (148637/500000)⟩⟩, ⟨.polynomial 1, [67, 58, 40], ⟨239, true, (96223/250000)⟩⟩, ⟨.polynomial 2, [70, 43, 0, 51, 5], ⟨236, true, (61529/500000)⟩⟩, ⟨.polynomial 3, [53, 44, 52, 47, 6], ⟨136, true, (160699/1000000)⟩⟩, ⟨.polynomial 4, [54, 37, 50, 42, 10], ⟨157, true, (23927/250000)⟩⟩, ⟨.polynomial 5, [59, 34, 49, 43, 9], ⟨149, true, (127327/1000000)⟩⟩, ⟨.polynomial 6, [78, 28, 75, 32, 22], ⟨689, true, (127671/1000000)⟩⟩, ⟨.polynomial 7, [64, 0, 63, 27, 15], ⟨789, true, (126019/1000000)⟩⟩]
def state0 : List Endpoint := [⟨789, true, (126019/1000000)⟩, ⟨689, true, (127671/1000000)⟩, ⟨149, true, (127327/1000000)⟩, ⟨157, true, (23927/250000)⟩, ⟨136, true, (160699/1000000)⟩, ⟨236, true, (61529/500000)⟩, ⟨239, true, (96223/250000)⟩, ⟨18, true, (148637/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [47, 94, 65, 89, 6, 85, 25], ⟨237, true, (236237/1000000)⟩⟩, ⟨.polynomial 9, [42, 85, 33, 88, 41, 86, 27], ⟨478, true, (145117/1000000)⟩⟩, ⟨.polynomial 10, [89, 71, 46, 95, 87, 73, 21], ⟨47, true, (136219/1000000)⟩⟩, ⟨.polynomial 11, [92, 68, 59, 93, 88, 9, 21], ⟨37, true, (30073/125000)⟩⟩, ⟨.polynomial 12, [90, 69, 7, 94, 89, 72, 22], ⟨17, true, (52847/500000)⟩⟩, ⟨.polynomial 13, [37, 11, 53, 73, 58, 70, 20], ⟨137, true, (73013/500000)⟩⟩, ⟨.polynomial 14, [78, 10, 51, 81, 76, 64, 20], ⟨256, true, (145469/1000000)⟩⟩, ⟨.polynomial 15, [41, 95, 87, 59, 14, 56, 15], ⟨16, true, (1877/10000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (1877/10000)⟩, ⟨256, true, (145469/1000000)⟩, ⟨137, true, (73013/500000)⟩, ⟨17, true, (52847/500000)⟩, ⟨37, true, (30073/125000)⟩, ⟨47, true, (136219/1000000)⟩, ⟨478, true, (145117/1000000)⟩, ⟨237, true, (236237/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 96, 87, 57, 88, 55, 16], ⟨67, true, (9329/62500)⟩⟩, ⟨.polynomial 17, [38, 15, 75, 58, 76, 56, 17], ⟨267, true, (28483/200000)⟩⟩, ⟨.polynomial 18, [39, 69, 8, 59, 49, 57, 18], ⟨467, true, (56007/500000)⟩⟩, ⟨.polynomial 19, [105, 52, 96, 82, 102, 57, 38], ⟨257, true, (16291/125000)⟩⟩, ⟨.polynomial 20, [69, 44, 63, 50, 68, 46, 22], ⟨567, true, (7793/62500)⟩⟩, ⟨.polynomial 21, [70, 43, 62, 51, 68, 47, 23], ⟨569, true, (2418/15625)⟩⟩, ⟨.polynomial 22, [10, 92, 61], ⟨39, true, (53323/125000)⟩⟩, ⟨.polynomial 23, [100, 10, 18], ⟨15, true, (147201/500000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (147201/500000)⟩, ⟨39, true, (53323/125000)⟩, ⟨569, true, (2418/15625)⟩, ⟨567, true, (7793/62500)⟩, ⟨257, true, (16291/125000)⟩, ⟨467, true, (56007/500000)⟩, ⟨267, true, (28483/200000)⟩, ⟨67, true, (9329/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [8, 96, 50], ⟨18, true, (3737/10000)⟩⟩, ⟨.polynomial 25, [8, 95, 45], ⟨69, true, (10477/31250)⟩⟩, ⟨.polynomial 26, [23, 88, 79], ⟨234, true, (154529/500000)⟩⟩, ⟨.polynomial 27, [24, 12, 76], ⟨235, true, (361527/1000000)⟩⟩, ⟨.polynomial 28, [19, 85, 67], ⟨239, true, (422237/1000000)⟩⟩, ⟨.polynomial 29, [9, 86, 57], ⟨259, true, (39541/125000)⟩⟩, ⟨.polynomial 30, [12, 89, 51], ⟨278, true, (65683/200000)⟩⟩, ⟨.polynomial 31, [13, 88, 51], ⟨269, true, (65683/200000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (65683/200000)⟩, ⟨278, true, (65683/200000)⟩, ⟨259, true, (39541/125000)⟩, ⟨239, true, (422237/1000000)⟩, ⟨235, true, (361527/1000000)⟩, ⟨234, true, (154529/500000)⟩, ⟨69, true, (10477/31250)⟩, ⟨18, true, (3737/10000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨269, true, (65683/200000)⟩, ⟨278, true, (65683/200000)⟩, ⟨259, true, (39541/125000)⟩, ⟨239, true, (422237/1000000)⟩, ⟨235, true, (361527/1000000)⟩, ⟨234, true, (154529/500000)⟩, ⟨69, true, (10477/31250)⟩, ⟨18, true, (3737/10000)⟩, ⟨15, true, (147201/500000)⟩, ⟨39, true, (53323/125000)⟩, ⟨569, true, (2418/15625)⟩, ⟨567, true, (7793/62500)⟩, ⟨257, true, (16291/125000)⟩, ⟨467, true, (56007/500000)⟩, ⟨67, true, (9329/62500)⟩, ⟨16, true, (1877/10000)⟩, ⟨137, true, (73013/500000)⟩, ⟨17, true, (52847/500000)⟩, ⟨47, true, (136219/1000000)⟩, ⟨478, true, (145117/1000000)⟩, ⟨789, true, (126019/1000000)⟩, ⟨149, true, (127327/1000000)⟩, ⟨157, true, (23927/250000)⟩, ⟨136, true, (160699/1000000)⟩, ⟨389, false, (31015130399861/62750000000000)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨125, false, (193970172091/250000000000)⟩, ⟨124, false, (417421/500000)⟩, ⟨235, false, (737581/1000000)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨89, false, (873921/1000000)⟩, ⟨18, false, (708763/1000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨14, false, (708763/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨127, true, (178021155351/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (311751/500000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27369444961/125000000000)⟩, ⟨35, true, (41653/62500)⟩, ⟨29, true, (6782799857757/50200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 26, 27, 28, 32, 33, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 61, 65, 66, 67, 70, 71, 72, 73, 74, 75, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 101, 102, 104, 105, 107, 109, 111, 113, 114, 116, 117, 118, 119, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 58, 13], ⟨347, true, (149007/500000)⟩⟩, ⟨.polynomial 33, [60, 59, 12], ⟨357, true, (9709/31250)⟩⟩, ⟨.polynomial 34, [61, 58, 12], ⟨359, true, (21297/62500)⟩⟩, ⟨.polynomial 35, [19, 57, 47], ⟨139, true, (166013/500000)⟩⟩, ⟨.polynomial 36, [54, 17, 52], ⟨146, true, (149007/500000)⟩⟩, ⟨.polynomial 37, [55, 24, 50], ⟨148, true, (331117/1000000)⟩⟩, ⟨.polynomial 38, [51, 50, 26], ⟨189, true, (312019/1000000)⟩⟩, ⟨.polynomial 39, [7, 39], ⟨256, true, (147643/1000000)⟩⟩]
def state4 : List Endpoint := [⟨256, true, (147643/1000000)⟩, ⟨189, true, (312019/1000000)⟩, ⟨148, true, (331117/1000000)⟩, ⟨146, true, (149007/500000)⟩, ⟨139, true, (166013/500000)⟩, ⟨359, true, (21297/62500)⟩, ⟨357, true, (9709/31250)⟩, ⟨347, true, (149007/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [5, 32], ⟨589, true, (44029/250000)⟩⟩, ⟨.polynomial 41, [14], ⟨123, true, (154529/500000)⟩⟩, ⟨.polynomial 42, [18], ⟨13, true, (147201/500000)⟩⟩, ⟨.polynomial 43, [74], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 62, 29, 30, 90, 63, 61], ⟨579, true, (23481/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [53, 35, 30, 92, 99, 85, 84], ⟨247, true, (262239/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [53, 1, 89, 93, 97, 6, 14], ⟨267, true, (18477/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [53, 62, 91, 30, 92, 52], ⟨69, false, (79047/125000)⟩⟩]
def state5 : List Endpoint := [⟨69, false, (79047/125000)⟩, ⟨267, true, (18477/125000)⟩, ⟨247, true, (262239/1000000)⟩, ⟨579, true, (23481/200000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (147201/500000)⟩, ⟨123, true, (154529/500000)⟩, ⟨589, true, (44029/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [54, 63, 92, 31, 98, 84, 46], ⟨269, false, (144431/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 64, 93, 32, 97, 70, 69], ⟨456, true, (23799/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [56, 65, 94, 33, 92, 11], ⟨689, true, (33001/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 61, 94, 33, 99, 1, 70], ⟨457, true, (57673/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 1, 26, 96, 107, 93, 23], ⟨236, true, (32009/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 83, 91, 0, 33, 19, 1], ⟨567, true, (147111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 72, 91, 8, 24, 73, 71], ⟨579, true, (58939/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 45, 92, 35, 93, 5, 18], ⟨467, true, (133401/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (133401/1000000)⟩, ⟨579, true, (58939/500000)⟩, ⟨567, true, (147111/1000000)⟩, ⟨236, true, (32009/250000)⟩, ⟨457, true, (57673/500000)⟩, ⟨689, true, (33001/250000)⟩, ⟨456, true, (23799/200000)⟩, ⟨269, false, (144431/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [56, 1, 90, 36, 108, 32, 101], ⟨17, true, (126263/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 67, 91, 10, 97, 7, 76], ⟨457, true, (118291/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 68, 92, 11, 91, 7], ⟨789, true, (132967/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [57, 0, 93, 28, 109, 101], ⟨79, true, (19487/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [57, 23, 51, 90, 25, 79, 77], ⟨569, true, (567/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 79, 45, 28, 89, 82], ⟨157, true, (53099/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 80, 46, 29, 27, 81, 79], ⟨579, true, (120599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 1, 47, 29, 92, 83, 25], ⟨478, true, (178153/1000000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (178153/1000000)⟩, ⟨579, true, (120599/1000000)⟩, ⟨157, true, (53099/500000)⟩, ⟨569, true, (567/3125)⟩, ⟨79, true, (19487/200000)⟩, ⟨789, true, (132967/1000000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨17, true, (126263/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨478, true, (178153/1000000)⟩, ⟨579, true, (120599/1000000)⟩, ⟨157, true, (53099/500000)⟩, ⟨569, true, (567/3125)⟩, ⟨79, true, (19487/200000)⟩, ⟨789, true, (132967/1000000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨17, true, (126263/1000000)⟩, ⟨467, true, (133401/1000000)⟩, ⟨567, true, (147111/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨269, false, (144431/250000)⟩, ⟨267, true, (18477/125000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (147201/500000)⟩, ⟨123, true, (154529/500000)⟩, ⟨589, true, (44029/250000)⟩, ⟨256, true, (147643/1000000)⟩, ⟨139, true, (166013/500000)⟩, ⟨359, true, (21297/62500)⟩, ⟨239, true, (422237/1000000)⟩, ⟨235, true, (361527/1000000)⟩, ⟨18, true, (3737/10000)⟩, ⟨39, true, (53323/125000)⟩, ⟨149, true, (127327/1000000)⟩, ⟨389, false, (31015130399861/62750000000000)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨235, false, (737581/1000000)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨18, false, (708763/1000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨14, false, (708763/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (311751/500000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27369444961/125000000000)⟩, ⟨35, true, (41653/62500)⟩, ⟨29, true, (6782799857757/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 17, 20, 21, 22, 23, 24, 28, 29, 35, 36, 39, 41, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [27, 3, 54, 57, 79, 77, 75], ⟨26, true, (117411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [28, 4, 55, 58, 75, 24], ⟨36, true, (180523/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [29, 5, 56, 59, 23, 22], ⟨236, true, (25889/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [30, 6, 57, 60, 61, 21], ⟨136, true, (169457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [31, 7, 58, 61, 34, 55, 28], ⟨146, false, (510773/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [32, 8, 59, 62, 33, 52], ⟨156, false, (283227/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [32, 47, 61, 62, 20, 13, 28], ⟨16, true, (222513/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,9, false⟩, [33, 48, 62, 63, 26, 8, 23], ⟨569, true, (92223/500000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (92223/500000)⟩, ⟨16, true, (222513/1000000)⟩, ⟨156, false, (283227/500000)⟩, ⟨146, false, (510773/1000000)⟩, ⟨136, true, (169457/1000000)⟩, ⟨236, true, (25889/200000)⟩, ⟨36, true, (180523/1000000)⟩, ⟨26, true, (117411/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [3, 54, 16, 56, 86, 84, 7], ⟨27, true, (115351/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 55, 17, 57, 69, 5], ⟨137, true, (31443/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [4, 56, 19, 12, 84, 24, 8], ⟨37, true, (72469/250000)⟩⟩, ⟨.polynomial 44, [0, 15, 63], ⟨39, true, (480311/1000000)⟩⟩, ⟨.polynomial 45, [84, 16, 13], ⟨59, true, (155517/500000)⟩⟩, ⟨.polynomial 0, [6, 83, 58], ⟨18, true, (408513/1000000)⟩⟩, ⟨.polynomial 46, [11, 31, 71], ⟨235, true, (46261/125000)⟩⟩, ⟨.polynomial 47, [27, 79, 56], ⟨278, true, (41727/125000)⟩⟩]
def state9 : List Endpoint := [⟨278, true, (41727/125000)⟩, ⟨235, true, (46261/125000)⟩, ⟨18, true, (408513/1000000)⟩, ⟨59, true, (155517/500000)⟩, ⟨39, true, (480311/1000000)⟩, ⟨37, true, (72469/250000)⟩, ⟨137, true, (31443/200000)⟩, ⟨27, true, (115351/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [73, 72, 25], ⟨357, true, (333111/1000000)⟩⟩, ⟨.polynomial 49, [74, 71, 9], ⟨359, true, (185223/500000)⟩⟩, ⟨.polynomial 50, [14, 73, 63], ⟨138, true, (355457/1000000)⟩⟩, ⟨.polynomial 51, [9, 71, 61], ⟨139, true, (68643/200000)⟩⟩, ⟨.polynomial 52, [68, 28, 66], ⟨146, true, (319401/1000000)⟩⟩, ⟨.polynomial 53, [69, 21, 64], ⟨148, true, (364153/1000000)⟩⟩, ⟨.polynomial 54, [65, 64, 27], ⟨189, true, (318967/1000000)⟩⟩, ⟨.polynomial 55, [97, 77, 11, 80, 50], ⟨36, true, (189397/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (189397/1000000)⟩, ⟨189, true, (318967/1000000)⟩, ⟨148, true, (364153/1000000)⟩, ⟨146, true, (319401/1000000)⟩, ⟨139, true, (68643/200000)⟩, ⟨138, true, (355457/1000000)⟩, ⟨359, true, (185223/500000)⟩, ⟨357, true, (333111/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [9, 78, 44, 81, 51], ⟨236, true, (130859/1000000)⟩⟩, ⟨.polynomial 56, [86, 21, 85, 82, 53], ⟨346, true, (49941/500000)⟩⟩, ⟨.polynomial 3, [84, 80, 83, 6, 53], ⟨136, true, (34261/200000)⟩⟩, ⟨.polynomial 4, [85, 75, 17, 78, 57], ⟨157, true, (27103/250000)⟩⟩, ⟨.polynomial 6, [98, 5, 97, 73, 64], ⟨689, true, (26583/200000)⟩⟩, ⟨.polynomial 7, [92, 0, 91, 69, 40], ⟨789, true, (133113/1000000)⟩⟩, ⟨.polynomial 8, [82, 107, 93, 104, 50, 102, 67], ⟨237, true, (48659/200000)⟩⟩, ⟨.polynomial 13, [74, 51, 84, 96, 12, 94, 62], ⟨137, true, (6341/40000)⟩⟩]
def state11 : List Endpoint := [⟨137, true, (6341/40000)⟩, ⟨237, true, (48659/200000)⟩, ⟨789, true, (133113/1000000)⟩, ⟨689, true, (26583/200000)⟩, ⟨157, true, (27103/250000)⟩, ⟨136, true, (34261/200000)⟩, ⟨346, true, (49941/500000)⟩, ⟨236, true, (130859/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [110, 89, 98, 106, 31, 93, 66], ⟨46, true, (129043/1000000)⟩⟩, ⟨.polynomial 58, [106, 1, 39, 47, 105, 93, 61], ⟨47, true, (77163/500000)⟩⟩, ⟨.polynomial 14, [102, 7, 44, 49, 100, 92, 64], ⟨256, true, (3347/20000)⟩⟩, ⟨.polynomial 15, [80, 23, 105, 15, 21, 89, 60], ⟨16, true, (115909/500000)⟩⟩, ⟨.polynomial 17, [77, 56, 20, 90, 100, 88, 61], ⟨267, true, (39939/250000)⟩⟩, ⟨.polynomial 19, [114, 85, 109, 104, 28, 88, 76], ⟨257, true, (134763/1000000)⟩⟩, ⟨.polynomial 23, [110, 45, 10], ⟨15, true, (13107/40000)⟩⟩, ⟨.polynomial 24, [3, 109, 84], ⟨18, true, (208909/500000)⟩⟩]
def state12 : List Endpoint := [⟨18, true, (208909/500000)⟩, ⟨15, true, (13107/40000)⟩, ⟨257, true, (134763/1000000)⟩, ⟨267, true, (39939/250000)⟩, ⟨16, true, (115909/500000)⟩, ⟨256, true, (3347/20000)⟩, ⟨47, true, (77163/500000)⟩, ⟨46, true, (129043/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨18, true, (208909/500000)⟩, ⟨15, true, (13107/40000)⟩, ⟨257, true, (134763/1000000)⟩, ⟨267, true, (39939/250000)⟩, ⟨16, true, (115909/500000)⟩, ⟨256, true, (3347/20000)⟩, ⟨47, true, (77163/500000)⟩, ⟨46, true, (129043/1000000)⟩, ⟨137, true, (6341/40000)⟩, ⟨237, true, (48659/200000)⟩, ⟨789, true, (133113/1000000)⟩, ⟨157, true, (27103/250000)⟩, ⟨136, true, (34261/200000)⟩, ⟨346, true, (49941/500000)⟩, ⟨236, true, (130859/1000000)⟩, ⟨36, true, (189397/1000000)⟩, ⟨148, true, (364153/1000000)⟩, ⟨146, true, (319401/1000000)⟩, ⟨359, true, (185223/500000)⟩, ⟨357, true, (333111/1000000)⟩, ⟨59, true, (155517/500000)⟩, ⟨156, false, (283227/500000)⟩, ⟨146, false, (510773/1000000)⟩, ⟨26, true, (117411/1000000)⟩, ⟨79, true, (19487/200000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨17, true, (126263/1000000)⟩, ⟨467, true, (133401/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨269, false, (144431/250000)⟩, ⟨145, false, (153/500)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨18, false, (708763/1000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨14, false, (708763/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (311751/500000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (41653/62500)⟩, ⟨29, true, (6782799857757/50200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 22, 23, 27, 34, 35, 39, 44, 46, 47, 48, 50, 51, 53, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [14, 5, 61], ⟨235, true, (391209/1000000)⟩⟩, ⟨.polynomial 28, [10, 68, 57], ⟨239, true, (85859/200000)⟩⟩, ⟨.polynomial 30, [5, 70, 47], ⟨278, true, (86439/250000)⟩⟩, ⟨.polynomial 31, [6, 70, 47], ⟨269, true, (86439/250000)⟩⟩, ⟨.polynomial 32, [17, 64, 31], ⟨347, true, (326283/1000000)⟩⟩, ⟨.polynomial 35, [13, 61, 51], ⟨139, true, (13781/40000)⟩⟩, ⟨.polynomial 38, [53, 52, 16], ⟨189, true, (319113/1000000)⟩⟩, ⟨.polynomial 59, [55, 29], ⟨149, true, (69849/500000)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (69849/500000)⟩, ⟨189, true, (319113/1000000)⟩, ⟨139, true, (13781/40000)⟩, ⟨347, true, (326283/1000000)⟩, ⟨269, true, (86439/250000)⟩, ⟨278, true, (86439/250000)⟩, ⟨239, true, (85859/200000)⟩, ⟨235, true, (391209/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 42, [9], ⟨13, true, (13107/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [52, 61, 35, 15, 29, 62, 60], ⟨579, true, (121609/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 21, 36, 86, 17, 38, 27], ⟨467, true, (151031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 1, 35, 87, 34, 16, 7], ⟨267, true, (42613/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [52, 61, 86, 16, 85, 5], ⟨689, true, (26587/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 26, 83, 27, 15, 32, 38], ⟨567, true, (153407/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [52, 4, 81, 16, 93, 15, 89], ⟨17, true, (65879/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [44, 59, 82, 3, 81, 2], ⟨789, true, (133117/1000000)⟩⟩]
def state14 : List Endpoint := [⟨789, true, (133117/1000000)⟩, ⟨17, true, (65879/500000)⟩, ⟨567, true, (153407/1000000)⟩, ⟨689, true, (26587/200000)⟩, ⟨267, true, (42613/250000)⟩, ⟨467, true, (151031/1000000)⟩, ⟨579, true, (121609/1000000)⟩, ⟨13, true, (13107/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [52, 0, 83, 13, 94, 89], ⟨79, true, (97459/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [52, 34, 29, 30, 35, 70, 68], ⟨569, true, (199147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 70, 26, 13, 80, 73], ⟨157, true, (108671/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 71, 27, 14, 37, 72, 70], ⟨579, true, (123907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 1, 28, 39, 83, 74, 36], ⟨478, true, (39393/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [53, 3, 79, 82, 20, 19], ⟨236, true, (135513/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [54, 4, 80, 83, 84, 16], ⟨136, true, (171521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [55, 5, 81, 84, 58, 78, 15], ⟨146, false, (50873/100000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (50873/100000)⟩, ⟨136, true, (171521/1000000)⟩, ⟨236, true, (135513/1000000)⟩, ⟨478, true, (39393/200000)⟩, ⟨579, true, (123907/1000000)⟩, ⟨157, true, (108671/1000000)⟩, ⟨569, true, (199147/1000000)⟩, ⟨79, true, (97459/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨146, false, (50873/100000)⟩, ⟨136, true, (171521/1000000)⟩, ⟨236, true, (135513/1000000)⟩, ⟨478, true, (39393/200000)⟩, ⟨579, true, (123907/1000000)⟩, ⟨157, true, (108671/1000000)⟩, ⟨569, true, (199147/1000000)⟩, ⟨79, true, (97459/1000000)⟩, ⟨17, true, (65879/500000)⟩, ⟨567, true, (153407/1000000)⟩, ⟨467, true, (151031/1000000)⟩, ⟨13, true, (13107/40000)⟩, ⟨239, true, (85859/200000)⟩, ⟨18, true, (208909/500000)⟩, ⟨256, true, (3347/20000)⟩, ⟨36, true, (189397/1000000)⟩, ⟨156, false, (283227/500000)⟩, ⟨26, true, (117411/1000000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨145, false, (153/500)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨14, false, (708763/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (311751/500000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (41653/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 22, 24, 29, 39, 45, 47, 49, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [21, 33, 47, 48, 11, 8, 13], ⟨16, true, (243387/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 39, 11, 41, 67, 65, 18], ⟨27, true, (1443/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [18, 40, 11, 7, 65, 13, 17], ⟨37, true, (305167/1000000)⟩⟩, ⟨.polynomial 44, [0, 10, 47], ⟨39, true, (247813/500000)⟩⟩, ⟨.polynomial 60, [66, 12, 9], ⟨15, true, (333429/1000000)⟩⟩, ⟨.polynomial 0, [4, 65, 42], ⟨18, true, (429387/1000000)⟩⟩, ⟨.polynomial 46, [8, 20, 55], ⟨235, true, (395863/1000000)⟩⟩, ⟨.polynomial 48, [56, 55, 16], ⟨357, true, (339407/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (339407/1000000)⟩, ⟨235, true, (395863/1000000)⟩, ⟨18, true, (429387/1000000)⟩, ⟨15, true, (333429/1000000)⟩, ⟨39, true, (247813/500000)⟩, ⟨37, true, (305167/1000000)⟩, ⟨27, true, (1443/12500)⟩, ⟨16, true, (243387/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [57, 54, 14], ⟨359, true, (385147/1000000)⟩⟩, ⟨.polynomial 50, [10, 56, 46], ⟨138, true, (357521/1000000)⟩⟩, ⟨.polynomial 52, [50, 20, 48], ⟨146, true, (337031/1000000)⟩⟩, ⟨.polynomial 53, [51, 14, 46], ⟨148, true, (76593/200000)⟩⟩, ⟨.polynomial 55, [75, 58, 8, 61, 34], ⟨36, true, (95963/500000)⟩⟩, ⟨.polynomial 2, [6, 59, 25, 62, 35], ⟨236, true, (136281/1000000)⟩⟩, ⟨.polynomial 56, [67, 15, 66, 63, 37], ⟨346, true, (100193/1000000)⟩⟩, ⟨.polynomial 8, [59, 80, 70, 78, 27, 77, 45], ⟨237, true, (244629/1000000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (244629/1000000)⟩, ⟨346, true, (100193/1000000)⟩, ⟨236, true, (136281/1000000)⟩, ⟨36, true, (95963/500000)⟩, ⟨148, true, (76593/200000)⟩, ⟨146, true, (337031/1000000)⟩, ⟨138, true, (357521/1000000)⟩, ⟨359, true, (385147/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 13, [51, 28, 61, 72, 6, 71, 42], ⟨137, true, (159527/1000000)⟩⟩, ⟨.polynomial 61, [76, 63, 36, 29, 74, 8, 41], ⟨256, true, (169751/1000000)⟩⟩, ⟨.polynomial 19, [83, 58, 80, 76, 16, 61, 50], ⟨257, true, (134783/1000000)⟩⟩, ⟨.polynomial 62, [85, 56, 76, 13, 36, 7, 46], ⟨46, true, (5241/40000)⟩⟩, ⟨.polynomial 27, [6, 2, 69], ⟨235, true, (49879/125000)⟩⟩, ⟨.polynomial 28, [5, 76, 65], ⟨239, true, (430629/1000000)⟩⟩, ⟨.polynomial 32, [7, 70, 32], ⟨347, true, (10757/31250)⟩⟩, ⟨.polynomial 35, [6, 67, 57], ⟨139, true, (345527/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (345527/1000000)⟩, ⟨347, true, (10757/31250)⟩, ⟨239, true, (430629/1000000)⟩, ⟨235, true, (49879/125000)⟩, ⟨46, true, (5241/40000)⟩, ⟨257, true, (134783/1000000)⟩, ⟨256, true, (169751/1000000)⟩, ⟨137, true, (159527/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 59, [60, 24], ⟨149, true, (28051/200000)⟩⟩, ⟨.polynomial 42, [20], ⟨13, true, (333429/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 31, 34, 88, 6, 45, 15], ⟨467, true, (2407/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 12, 84, 13, 8, 19, 45], ⟨567, true, (15437/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [56, 32, 83, 9, 92, 23, 89], ⟨17, true, (33177/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [54, 18, 30, 14, 20, 70, 68], ⟨569, true, (210941/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [55, 70, 13, 7, 80, 73], ⟨157, true, (108869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 71, 14, 8, 22, 72, 70], ⟨579, true, (15693/125000)⟩⟩]
def state19 : List Endpoint := [⟨579, true, (15693/125000)⟩, ⟨157, true, (108869/1000000)⟩, ⟨569, true, (210941/1000000)⟩, ⟨17, true, (33177/250000)⟩, ⟨567, true, (15437/100000)⟩, ⟨467, true, (2407/15625)⟩, ⟨13, true, (333429/1000000)⟩, ⟨149, true, (28051/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 1, 15, 24, 83, 74, 20], ⟨478, true, (206279/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [55, 3, 79, 82, 12, 11], ⟨236, true, (5481/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [56, 4, 80, 83, 84, 10], ⟨136, true, (85843/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [57, 5, 81, 84, 60, 78, 10], ⟨146, false, (254319/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [57, 69, 83, 84, 10, 7, 30], ⟨16, true, (247909/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 75, 10, 77, 103, 101, 54], ⟨27, true, (28861/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [54, 76, 10, 7, 101, 12, 25], ⟨37, true, (61679/200000)⟩⟩, ⟨.polynomial 44, [0, 46, 83], ⟨39, true, (249427/500000)⟩⟩]
def state20 : List Endpoint := [⟨39, true, (249427/500000)⟩, ⟨37, true, (61679/200000)⟩, ⟨27, true, (28861/250000)⟩, ⟨16, true, (247909/1000000)⟩, ⟨146, false, (254319/500000)⟩, ⟨136, true, (85843/500000)⟩, ⟨236, true, (5481/40000)⟩, ⟨478, true, (206279/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨39, true, (249427/500000)⟩, ⟨27, true, (28861/250000)⟩, ⟨16, true, (247909/1000000)⟩, ⟨136, true, (85843/500000)⟩, ⟨236, true, (5481/40000)⟩, ⟨478, true, (206279/1000000)⟩, ⟨579, true, (15693/125000)⟩, ⟨157, true, (108869/1000000)⟩, ⟨569, true, (210941/1000000)⟩, ⟨17, true, (33177/250000)⟩, ⟨567, true, (15437/100000)⟩, ⟨467, true, (2407/15625)⟩, ⟨239, true, (430629/1000000)⟩, ⟨256, true, (169751/1000000)⟩, ⟨79, true, (97459/1000000)⟩, ⟨156, false, (283227/500000)⟩, ⟨26, true, (117411/1000000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨145, false, (153/500)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨14, false, (708763/1000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (311751/500000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (41653/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 22, 47, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [60, 9, 7], ⟨15, true, (334577/1000000)⟩⟩, ⟨.polynomial 0, [3, 59, 36], ⟨18, true, (433909/1000000)⟩⟩, ⟨.polynomial 46, [6, 15, 49], ⟨235, true, (12493/31250)⟩⟩, ⟨.polynomial 48, [50, 49, 13], ⟨357, true, (34037/100000)⟩⟩, ⟨.polynomial 49, [51, 48, 12], ⟨359, true, (396941/1000000)⟩⟩, ⟨.polynomial 50, [8, 50, 40], ⟨138, true, (178843/500000)⟩⟩, ⟨.polynomial 52, [44, 17, 42], ⟨146, true, (21253/62500)⟩⟩, ⟨.polynomial 53, [45, 12, 41], ⟨148, true, (392279/1000000)⟩⟩]
def state21 : List Endpoint := [⟨148, true, (392279/1000000)⟩, ⟨146, true, (21253/62500)⟩, ⟨138, true, (178843/500000)⟩, ⟨359, true, (396941/1000000)⟩, ⟨357, true, (34037/100000)⟩, ⟨235, true, (12493/31250)⟩, ⟨18, true, (433909/1000000)⟩, ⟨15, true, (334577/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [69, 52, 8, 55, 29], ⟨36, true, (192459/1000000)⟩⟩, ⟨.polynomial 2, [6, 53, 21, 56, 30], ⟨236, true, (34287/250000)⟩⟩, ⟨.polynomial 56, [61, 13, 60, 57, 32], ⟨346, true, (50109/500000)⟩⟩, ⟨.polynomial 8, [53, 74, 64, 72, 23, 71, 40], ⟨237, true, (244881/1000000)⟩⟩, ⟨.polynomial 13, [46, 24, 55, 66, 6, 65, 37], ⟨137, true, (159691/1000000)⟩⟩, ⟨.polynomial 61, [70, 57, 31, 25, 68, 8, 36], ⟨256, true, (17173/100000)⟩⟩, ⟨.polynomial 19, [77, 52, 74, 70, 15, 55, 45], ⟨257, true, (2106/15625)⟩⟩, ⟨.polynomial 62, [79, 50, 70, 13, 31, 7, 41], ⟨46, true, (132957/1000000)⟩⟩]
def state22 : List Endpoint := [⟨46, true, (132957/1000000)⟩, ⟨257, true, (2106/15625)⟩, ⟨256, true, (17173/100000)⟩, ⟨137, true, (159691/1000000)⟩, ⟨237, true, (244881/1000000)⟩, ⟨346, true, (50109/500000)⟩, ⟨236, true, (34287/250000)⟩, ⟨36, true, (192459/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [6, 2, 63], ⟨235, true, (200939/500000)⟩⟩, ⟨.polynomial 28, [5, 70, 59], ⟨239, true, (430881/1000000)⟩⟩, ⟨.polynomial 32, [7, 64, 29], ⟨347, true, (173633/500000)⟩⟩, ⟨.polynomial 35, [6, 61, 52], ⟨139, true, (345691/1000000)⟩⟩, ⟨.polynomial 42, [19], ⟨13, true, (334577/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 28, 30, 81, 5, 39, 14], ⟨467, true, (154849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 11, 77, 12, 7, 18, 39], ⟨567, true, (38629/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [50, 29, 76, 8, 85, 22, 82], ⟨17, true, (66449/500000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (66449/500000)⟩, ⟨567, true, (38629/250000)⟩, ⟨467, true, (154849/1000000)⟩, ⟨13, true, (334577/1000000)⟩, ⟨139, true, (345691/1000000)⟩, ⟨347, true, (173633/500000)⟩, ⟨239, true, (430881/1000000)⟩, ⟨235, true, (200939/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [48, 17, 27, 13, 19, 63, 61], ⟨569, true, (216801/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [49, 63, 12, 6, 73, 66], ⟨157, true, (54451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 64, 13, 7, 21, 65, 63], ⟨579, true, (63429/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 1, 14, 23, 76, 67, 19], ⟨478, true, (841/4000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [49, 3, 72, 75, 11, 10], ⟨236, true, (137537/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [50, 4, 73, 76, 77, 9], ⟨136, true, (171713/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [50, 62, 75, 76, 9, 6, 28], ⟨16, true, (9973/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [46, 67, 8, 5, 92, 10, 22], ⟨37, true, (77261/250000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (77261/250000)⟩, ⟨16, true, (9973/40000)⟩, ⟨136, true, (171713/1000000)⟩, ⟨236, true, (137537/1000000)⟩, ⟨478, true, (841/4000)⟩, ⟨579, true, (63429/500000)⟩, ⟨157, true, (54451/500000)⟩, ⟨569, true, (216801/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨37, true, (77261/250000)⟩, ⟨16, true, (9973/40000)⟩, ⟨136, true, (171713/1000000)⟩, ⟨236, true, (137537/1000000)⟩, ⟨478, true, (841/4000)⟩, ⟨579, true, (63429/500000)⟩, ⟨157, true, (54451/500000)⟩, ⟨569, true, (216801/1000000)⟩, ⟨17, true, (66449/500000)⟩, ⟨567, true, (38629/250000)⟩, ⟨467, true, (154849/1000000)⟩, ⟨239, true, (430881/1000000)⟩, ⟨257, true, (2106/15625)⟩, ⟨256, true, (17173/100000)⟩, ⟨79, true, (97459/1000000)⟩, ⟨156, false, (283227/500000)⟩, ⟨26, true, (117411/1000000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨145, false, (153/500)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (41653/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17, 18, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 44, [0, 14, 41], ⟨39, true, (499503/1000000)⟩⟩, ⟨.polynomial 60, [59, 9, 7], ⟨15, true, (837/2500)⟩⟩, ⟨.polynomial 0, [3, 58, 36], ⟨18, true, (17413/40000)⟩⟩, ⟨.polynomial 46, [6, 16, 49], ⟨235, true, (402267/1000000)⟩⟩, ⟨.polynomial 48, [50, 49, 13], ⟨357, true, (85129/250000)⟩⟩, ⟨.polynomial 49, [51, 48, 12], ⟨359, true, (402801/1000000)⟩⟩, ⟨.polynomial 50, [8, 50, 40], ⟨138, true, (357713/1000000)⟩⟩, ⟨.polynomial 52, [44, 17, 42], ⟨146, true, (340849/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (340849/1000000)⟩, ⟨138, true, (357713/1000000)⟩, ⟨359, true, (402801/1000000)⟩, ⟨357, true, (85129/250000)⟩, ⟨235, true, (402267/1000000)⟩, ⟨18, true, (17413/40000)⟩, ⟨15, true, (837/2500)⟩, ⟨39, true, (499503/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [45, 12, 41], ⟨148, true, (317/800)⟩⟩, ⟨.polynomial 55, [68, 52, 8, 55, 30], ⟨36, true, (96283/500000)⟩⟩, ⟨.polynomial 2, [6, 53, 21, 56, 31], ⟨236, true, (137601/1000000)⟩⟩, ⟨.polynomial 56, [61, 13, 60, 57, 33], ⟨346, true, (50111/500000)⟩⟩, ⟨.polynomial 8, [53, 73, 64, 71, 23, 70, 41], ⟨237, true, (244929/1000000)⟩⟩, ⟨.polynomial 13, [46, 24, 55, 66, 6, 65, 38], ⟨137, true, (79861/500000)⟩⟩, ⟨.polynomial 61, [69, 57, 32, 25, 68, 8, 37], ⟨256, true, (34527/200000)⟩⟩, ⟨.polynomial 62, [77, 49, 69, 12, 31, 6, 41], ⟨46, true, (3343/25000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (3343/25000)⟩, ⟨256, true, (34527/200000)⟩, ⟨137, true, (79861/500000)⟩, ⟨237, true, (244929/1000000)⟩, ⟨346, true, (50111/500000)⟩, ⟨236, true, (137601/1000000)⟩, ⟨36, true, (96283/500000)⟩, ⟨148, true, (317/800)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [5, 1, 62], ⟨235, true, (100809/250000)⟩⟩, ⟨.polynomial 28, [4, 69, 58], ⟨239, true, (430929/1000000)⟩⟩, ⟨.polynomial 32, [6, 63, 28], ⟨347, true, (348071/1000000)⟩⟩, ⟨.polynomial 35, [5, 60, 51], ⟨139, true, (172861/500000)⟩⟩, ⟨.polynomial 42, [18], ⟨13, true, (837/2500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 27, 29, 79, 5, 39, 13], ⟨467, true, (77553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 10, 76, 11, 34, 17, 39], ⟨567, true, (77269/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [50, 28, 75, 35, 83, 21, 80], ⟨17, true, (26587/200000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (26587/200000)⟩, ⟨567, true, (77269/500000)⟩, ⟨467, true, (77553/500000)⟩, ⟨13, true, (837/2500)⟩, ⟨139, true, (172861/500000)⟩, ⟨347, true, (348071/1000000)⟩, ⟨239, true, (430929/1000000)⟩, ⟨235, true, (100809/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [48, 16, 26, 12, 18, 62, 60], ⟨569, true, (43897/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [49, 62, 11, 6, 72, 65], ⟨157, true, (27227/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 63, 12, 7, 20, 64, 62], ⟨579, true, (127511/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 1, 13, 22, 75, 66, 18], ⟨478, true, (13241/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [49, 3, 71, 74, 11, 10], ⟨236, true, (137769/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [50, 4, 72, 75, 76, 9], ⟨136, true, (171719/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [50, 61, 74, 75, 9, 6, 27], ⟨16, true, (62431/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [46, 66, 8, 5, 90, 10, 21], ⟨37, true, (309171/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (309171/1000000)⟩, ⟨16, true, (62431/250000)⟩, ⟨136, true, (171719/1000000)⟩, ⟨236, true, (137769/1000000)⟩, ⟨478, true, (13241/62500)⟩, ⟨579, true, (127511/1000000)⟩, ⟨157, true, (27227/250000)⟩, ⟨569, true, (43897/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨37, true, (309171/1000000)⟩, ⟨16, true, (62431/250000)⟩, ⟨136, true, (171719/1000000)⟩, ⟨236, true, (137769/1000000)⟩, ⟨478, true, (13241/62500)⟩, ⟨579, true, (127511/1000000)⟩, ⟨157, true, (27227/250000)⟩, ⟨569, true, (43897/200000)⟩, ⟨17, true, (26587/200000)⟩, ⟨567, true, (77269/500000)⟩, ⟨467, true, (77553/500000)⟩, ⟨239, true, (430929/1000000)⟩, ⟨256, true, (34527/200000)⟩, ⟨257, true, (2106/15625)⟩, ⟨79, true, (97459/1000000)⟩, ⟨156, false, (283227/500000)⟩, ⟨26, true, (117411/1000000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨145, false, (153/500)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨349, false, (79657937406197/125500000000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨59, false, (7719827471313/15687500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (82579/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (56029827909/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (41653/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4967263099/25000000000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [0, 14, 41], ⟨39, true, (49963/100000)⟩⟩, ⟨.polynomial 60, [59, 9, 7], ⟨15, true, (334843/1000000)⟩⟩, ⟨.polynomial 0, [3, 58, 36], ⟨18, true, (108931/250000)⟩⟩, ⟨.polynomial 46, [6, 15, 49], ⟨235, true, (100851/250000)⟩⟩, ⟨.polynomial 48, [50, 49, 13], ⟨357, true, (170269/500000)⟩⟩, ⟨.polynomial 49, [51, 48, 12], ⟨359, true, (81097/200000)⟩⟩, ⟨.polynomial 50, [8, 50, 40], ⟨138, true, (357719/1000000)⟩⟩, ⟨.polynomial 52, [44, 17, 42], ⟨146, true, (170553/500000)⟩⟩]
def state29 : List Endpoint := [⟨146, true, (170553/500000)⟩, ⟨138, true, (357719/1000000)⟩, ⟨359, true, (81097/200000)⟩, ⟨357, true, (170269/500000)⟩, ⟨235, true, (100851/250000)⟩, ⟨18, true, (108931/250000)⟩, ⟨15, true, (334843/1000000)⟩, ⟨39, true, (49963/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [45, 12, 41], ⟨148, true, (12433/31250)⟩⟩, ⟨.polynomial 55, [68, 52, 8, 55, 30], ⟨36, true, (192587/1000000)⟩⟩, ⟨.polynomial 2, [6, 53, 21, 56, 31], ⟨236, true, (137797/1000000)⟩⟩, ⟨.polynomial 56, [61, 13, 60, 57, 33], ⟨346, true, (100223/1000000)⟩⟩, ⟨.polynomial 8, [53, 73, 64, 71, 23, 70, 41], ⟨237, true, (122469/500000)⟩⟩, ⟨.polynomial 13, [46, 24, 55, 66, 6, 65, 38], ⟨137, true, (9983/62500)⟩⟩, ⟨.polynomial 61, [69, 57, 32, 25, 68, 8, 37], ⟨256, true, (86519/500000)⟩⟩, ⟨.polynomial 62, [77, 49, 69, 12, 31, 6, 41], ⟨46, true, (16751/125000)⟩⟩]
def state30 : List Endpoint := [⟨46, true, (16751/125000)⟩, ⟨256, true, (86519/500000)⟩, ⟨137, true, (9983/62500)⟩, ⟨237, true, (122469/500000)⟩, ⟨346, true, (100223/1000000)⟩, ⟨236, true, (137797/1000000)⟩, ⟨36, true, (192587/1000000)⟩, ⟨148, true, (12433/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [5, 1, 62], ⟨235, true, (80767/200000)⟩⟩, ⟨.polynomial 28, [4, 69, 58], ⟨239, true, (215469/500000)⟩⟩, ⟨.polynomial 32, [6, 63, 28], ⟨347, true, (348329/1000000)⟩⟩, ⟨.polynomial 35, [5, 60, 51], ⟨139, true, (5402/15625)⟩⟩, ⟨.polynomial 42, [18], ⟨13, true, (334843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 27, 29, 79, 5, 39, 13], ⟨467, true, (38799/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 10, 76, 11, 35, 17, 39], ⟨567, true, (154541/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [50, 28, 75, 36, 83, 21, 80], ⟨17, true, (66471/500000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (66471/500000)⟩, ⟨567, true, (154541/1000000)⟩, ⟨467, true, (38799/250000)⟩, ⟨13, true, (334843/1000000)⟩, ⟨139, true, (5402/15625)⟩, ⟨347, true, (348329/1000000)⟩, ⟨239, true, (215469/500000)⟩, ⟨235, true, (80767/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [48, 16, 26, 12, 18, 62, 60], ⟨569, true, (220677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [49, 62, 11, 6, 72, 65], ⟨157, true, (108909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [50, 63, 12, 7, 20, 64, 62], ⟨579, true, (12781/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 1, 13, 22, 75, 66, 18], ⟨478, true, (212493/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [49, 3, 71, 74, 11, 10], ⟨236, true, (137869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [50, 4, 72, 75, 76, 9], ⟨136, true, (4293/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [50, 61, 74, 75, 9, 6, 27], ⟨16, true, (24983/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [46, 66, 8, 5, 90, 10, 21], ⟨37, true, (61839/200000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (61839/200000)⟩, ⟨16, true, (24983/100000)⟩, ⟨136, true, (4293/25000)⟩, ⟨236, true, (137869/1000000)⟩, ⟨478, true, (212493/1000000)⟩, ⟨579, true, (12781/100000)⟩, ⟨157, true, (108909/1000000)⟩, ⟨569, true, (220677/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (61839/200000)⟩, ⟨16, true, (24983/100000)⟩, ⟨136, true, (4293/25000)⟩, ⟨236, true, (137869/1000000)⟩, ⟨478, true, (212493/1000000)⟩, ⟨579, true, (12781/100000)⟩, ⟨157, true, (108909/1000000)⟩, ⟨569, true, (220677/1000000)⟩, ⟨17, true, (66471/500000)⟩, ⟨567, true, (154541/1000000)⟩, ⟨467, true, (38799/250000)⟩, ⟨239, true, (215469/500000)⟩, ⟨256, true, (86519/500000)⟩, ⟨257, true, (2106/15625)⟩, ⟨79, true, (97459/1000000)⟩, ⟨156, false, (283227/500000)⟩, ⟨26, true, (117411/1000000)⟩, ⟨457, true, (118291/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨145, false, (153/500)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨289, false, (212545038259343/251000000000000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨259, false, (8833553/15687500)⟩, ⟨234, false, (307881798601/500000000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (131211/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (27849564270297/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (41653/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [0, 14, 37], ⟨39, true, (249827/500000)⟩⟩, ⟨.polynomial 60, [53, 9, 7], ⟨15, true, (334851/1000000)⟩⟩, ⟨.polynomial 0, [3, 52, 33], ⟨18, true, (43583/100000)⟩⟩, ⟨.polynomial 46, [6, 15, 45], ⟨235, true, (403907/1000000)⟩⟩, ⟨.polynomial 48, [46, 45, 13], ⟨357, true, (340541/1000000)⟩⟩, ⟨.polynomial 49, [47, 44, 12], ⟨359, true, (406677/1000000)⟩⟩, ⟨.polynomial 50, [8, 46, 37], ⟨138, true, (8943/25000)⟩⟩, ⟨.polynomial 52, [41, 17, 39], ⟨146, true, (85299/250000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (85299/250000)⟩, ⟨138, true, (8943/25000)⟩, ⟨359, true, (406677/1000000)⟩, ⟨357, true, (340541/1000000)⟩, ⟨235, true, (403907/1000000)⟩, ⟨18, true, (43583/100000)⟩, ⟨15, true, (334851/1000000)⟩, ⟨39, true, (249827/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [42, 12, 38], ⟨148, true, (398493/1000000)⟩⟩, ⟨.polynomial 55, [62, 48, 8, 51, 30], ⟨36, true, (192591/1000000)⟩⟩, ⟨.polynomial 2, [6, 49, 21, 52, 31], ⟨236, true, (137881/1000000)⟩⟩, ⟨.polynomial 56, [56, 13, 55, 53, 33], ⟨346, true, (1566/15625)⟩⟩, ⟨.polynomial 13, [42, 23, 50, 60, 5, 59, 36], ⟨137, true, (159729/1000000)⟩⟩, ⟨.polynomial 62, [68, 44, 62, 10, 29, 4, 38], ⟨46, true, (33529/250000)⟩⟩, ⟨.polynomial 42, [12], ⟨13, true, (334851/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 21, 23, 67, 1, 33, 7], ⟨467, true, (38807/250000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (38807/250000)⟩, ⟨13, true, (334851/1000000)⟩, ⟨46, true, (33529/250000)⟩, ⟨137, true, (159729/1000000)⟩, ⟨346, true, (1566/15625)⟩, ⟨236, true, (137881/1000000)⟩, ⟨36, true, (192591/1000000)⟩, ⟨148, true, (398493/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 4, 65, 5, 29, 11, 33], ⟨567, true, (77271/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [43, 22, 64, 30, 71, 15, 68], ⟨17, true, (132943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [41, 10, 20, 6, 12, 53, 51], ⟨569, true, (110599/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 25, 6, 14, 62, 55, 10], ⟨478, true, (26593/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [40, 49, 60, 61, 5, 2, 17], ⟨16, true, (249857/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [36, 53, 4, 27, 74, 6, 11], ⟨37, true, (773/2500)⟩⟩, ⟨.polynomial 44, [0, 36, 59], ⟨39, true, (499659/1000000)⟩⟩, ⟨.polynomial 60, [75, 5, 29], ⟨15, true, (83713/250000)⟩⟩]
def state35 : List Endpoint := [⟨15, true, (83713/250000)⟩, ⟨39, true, (499659/1000000)⟩, ⟨37, true, (773/2500)⟩, ⟨16, true, (249857/1000000)⟩, ⟨478, true, (26593/125000)⟩, ⟨569, true, (110599/500000)⟩, ⟨17, true, (132943/1000000)⟩, ⟨567, true, (77271/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨15, true, (83713/250000)⟩, ⟨39, true, (499659/1000000)⟩, ⟨16, true, (249857/1000000)⟩, ⟨478, true, (26593/125000)⟩, ⟨569, true, (110599/500000)⟩, ⟨17, true, (132943/1000000)⟩, ⟨567, true, (77271/500000)⟩, ⟨467, true, (38807/250000)⟩, ⟨137, true, (159729/1000000)⟩, ⟨346, true, (1566/15625)⟩, ⟨138, true, (8943/25000)⟩, ⟨136, true, (4293/25000)⟩, ⟨157, true, (108909/1000000)⟩, ⟨79, true, (97459/1000000)⟩, ⟨26, true, (117411/1000000)⟩, ⟨456, true, (23799/200000)⟩, ⟨145, false, (153/500)⟩, ⟨378, false, (10038514059/25000000000)⟩, ⟨359, false, (8833553/15687500)⟩, ⟨135, false, (868789/1000000)⟩, ⟨134, false, (417421/500000)⟩, ⟨128, false, (1959390413/2500000000)⟩, ⟨15, false, (615765498007/1000000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (41653/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (23918109623/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 17, 26, 30, 38, 40, 42, 43, 44, 45, 46, 47, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 76, 77, 78, 79, 80] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [2, 41, 25], ⟨18, true, (435857/1000000)⟩⟩, ⟨.polynomial 48, [36, 35, 7], ⟨357, true, (170271/500000)⟩⟩, ⟨.polynomial 49, [37, 34, 6], ⟨359, true, (203599/500000)⟩⟩, ⟨.polynomial 52, [31, 10, 29], ⟨146, true, (85307/250000)⟩⟩, ⟨.polynomial 53, [32, 7, 28], ⟨148, true, (49843/125000)⟩⟩, ⟨.polynomial 55, [48, 37, 6, 40, 23], ⟨36, true, (12037/62500)⟩⟩, ⟨.polynomial 62, [51, 31, 46, 5, 20, 1, 27], ⟨46, true, (134157/1000000)⟩⟩, ⟨.polynomial 42, [7], ⟨13, true, (83713/250000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (83713/250000)⟩, ⟨46, true, (134157/1000000)⟩, ⟨36, true, (12037/62500)⟩, ⟨148, true, (49843/125000)⟩, ⟨146, true, (85307/250000)⟩, ⟨359, true, (203599/500000)⟩, ⟨357, true, (170271/500000)⟩, ⟨18, true, (435857/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [30, 20, 13, 50, 1, 23, 4], ⟨467, true, (3881/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [29, 5, 20, 18, 6, 38, 36], ⟨569, true, (221423/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 22, 18, 8, 46, 40, 5], ⟨478, true, (212843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [28, 34, 44, 45, 3, 16, 10], ⟨16, true, (31233/125000)⟩⟩, ⟨.polynomial 0, [0, 53, 37], ⟨18, true, (54483/125000)⟩⟩, ⟨.polynomial 63, [22, 47, 4], ⟨347, true, (21779/62500)⟩⟩, ⟨.polynomial 49, [49, 46, 4], ⟨359, true, (407423/1000000)⟩⟩, ⟨.polynomial 52, [43, 6, 41], ⟨146, true, (8531/25000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (8531/25000)⟩, ⟨359, true, (407423/1000000)⟩, ⟨347, true, (21779/62500)⟩, ⟨18, true, (54483/125000)⟩, ⟨16, true, (31233/125000)⟩, ⟨478, true, (212843/1000000)⟩, ⟨569, true, (221423/1000000)⟩, ⟨467, true, (3881/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 53, [44, 5, 40], ⟨148, true, (398843/1000000)⟩⟩, ⟨.polynomial 62, [62, 42, 57, 4, 31, 0, 38], ⟨46, true, (134173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 30, 23, 60, 0, 33, 2], ⟨467, true, (31049/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [39, 3, 30, 28, 4, 48, 46], ⟨569, true, (221519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 48, 28, 6, 5, 49, 47], ⟨579, true, (64013/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 33, 29, 19, 57, 51, 4], ⟨478, true, (106441/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [39, 45, 55, 56, 14, 27, 9], ⟨16, true, (49973/200000)⟩⟩, ⟨.polynomial 45, [65, 36, 2], ⟨59, true, (63697/200000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (63697/200000)⟩, ⟨16, true, (49973/200000)⟩, ⟨478, true, (106441/500000)⟩, ⟨579, true, (64013/500000)⟩, ⟨569, true, (221519/1000000)⟩, ⟨467, true, (31049/200000)⟩, ⟨46, true, (134173/1000000)⟩, ⟨148, true, (398843/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨59, true, (63697/200000)⟩, ⟨16, true, (49973/200000)⟩, ⟨478, true, (106441/500000)⟩, ⟨569, true, (221519/1000000)⟩, ⟨467, true, (31049/200000)⟩, ⟨36, true, (12037/62500)⟩, ⟨138, true, (8943/25000)⟩, ⟨145, false, (153/500)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 4, 5, 18, 34, 40, 48, 49, 50, 51, 52, 55, 56, 59, 60, 61, 62, 63, 65, 66, 68, 70] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 0, [1, 20, 9], ⟨18, true, (87173/200000)⟩⟩, ⟨.polynomial 49, [16, 15, 4], ⟨359, true, (407519/1000000)⟩⟩, ⟨.polynomial 52, [14, 6, 12], ⟨146, true, (68249/200000)⟩⟩, ⟨.polynomial 53, [15, 5, 11], ⟨148, true, (199441/500000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (199441/500000)⟩, ⟨146, true, (68249/200000)⟩, ⟨359, true, (407519/1000000)⟩, ⟨18, true, (87173/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-87173/200000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-63697/200000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-407519/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-199441/500000),[])]
def factor4 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-68249/200000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-12037/62500),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor16 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-8943/25000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (87173/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((87173/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (63697/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((63697/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (407519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((407519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (199441/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((199441/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (68249/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((68249/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (12037/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((12037/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, true, (8943/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((8943/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((12667/100000),(79621/200000)), ((131501/1000000),(306237/1000000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((106619/125000),1), ((35567/250000),(27193/62500)), ((76729191/251000000),(458313/1000000)), ((217057/250000),1)]

def box0 : Box := [((126079/1000000),(398977/1000000)), ((16401/125000),(306247/1000000)), ((41653/62500),(868789/1000000)), ((630227/1000000),(417421/500000)), ((68833/100000),(868789/1000000)), ((311751/500000),(417421/500000)), ((280051/500000),(387907/500000)), ((219079/1000000),(493597/1000000)), ((160277/500000),(252889/500000)), ((552171/1000000),(23183/31250)), ((847207/1000000),1), ((126079/1000000),(10899/25000)), ((76729191/251000000),(46127/100000)), ((431511/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(398977/1000000)⟩, ⟨1,4,true,(335063/500000)⟩, ⟨2,4,true,(68833/100000)⟩, ⟨2,12,false,(46127/100000)⟩, ⟨3,11,false,(10899/25000)⟩, ⟨4,3,true,(630227/1000000)⟩, ⟨5,13,true,(431511/500000)⟩, ⟨6,7,false,(493597/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((126079/1000000),(398977/1000000)), ((16401/125000),(306247/1000000)), ((41653/62500),(868789/1000000)), ((630227/1000000),(417421/500000)), ((68833/100000),(868789/1000000)), ((630227/1000000),(417421/500000)), ((567879/1000000),(775789/1000000)), ((55881/250000),(493597/1000000)), ((321147/1000000),(505731/1000000)), ((138893/250000),(370921/500000)), ((847207/1000000),1), ((126079/1000000),(10899/25000)), ((76729191/251000000),(46127/100000)), ((431511/500000),1)]
def cutGroup1 : List Cut := [⟨7,9,false,(370921/500000)⟩, ⟨8,8,false,(505731/1000000)⟩, ⟨8,9,true,(138893/250000)⟩, ⟨9,8,true,(321147/1000000)⟩, ⟨10,6,false,(775789/1000000)⟩, ⟨11,7,true,(55881/250000)⟩, ⟨12,6,true,(567879/1000000)⟩, ⟨13,5,true,(630227/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((126079/1000000),(398977/1000000)), ((16401/125000),(306237/1000000)), ((68833/100000),(868789/1000000)), ((157571/250000),(417421/500000)), ((17213/25000),(868789/1000000)), ((630227/1000000),(417421/500000)), ((567879/1000000),(775789/1000000)), ((55881/250000),(493597/1000000)), ((321147/1000000),(505731/1000000)), ((69521/125000),(370921/500000)), ((848637/1000000),1), ((141683/1000000),(10899/25000)), ((76729191/251000000),(46127/100000)), ((867381/1000000),1)]
def cutGroup2 : List Cut := [⟨14,2,true,(68833/100000)⟩, ⟨15,1,false,(306237/1000000)⟩, ⟨16,11,true,(141683/1000000)⟩, ⟨2,4,true,(17213/25000)⟩, ⟨4,3,true,(157571/250000)⟩, ⟨5,13,true,(867381/1000000)⟩, ⟨17,10,true,(848637/1000000)⟩, ⟨8,9,true,(69521/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126079/1000000),(398977/1000000)), ((16401/125000),(306237/1000000)), ((17213/25000),(108229/125000)), ((157571/250000),(417421/500000)), ((17213/25000),(108229/125000)), ((157571/250000),(417421/500000)), ((144451/250000),(775789/1000000)), ((114551/500000),(493597/1000000)), ((321251/1000000),(505731/1000000)), ((69521/125000),(370921/500000)), ((848637/1000000),1), ((141683/1000000),(10899/25000)), ((76729191/251000000),(46127/100000)), ((867381/1000000),1)]
def cutGroup3 : List Cut := [⟨18,7,true,(11397/50000)⟩, ⟨9,8,true,(321251/1000000)⟩, ⟨11,7,true,(114551/500000)⟩, ⟨12,6,true,(144451/250000)⟩, ⟨13,5,true,(157571/250000)⟩, ⟨14,2,true,(17213/25000)⟩, ⟨19,2,false,(108229/125000)⟩, ⟨20,4,false,(108229/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((3957/31250),(79621/200000)), ((131477/1000000),(306237/1000000)), ((17213/25000),(865663/1000000)), ((157571/250000),(83397/100000)), ((17213/25000),(108229/125000)), ((157571/250000),(83397/100000)), ((144451/250000),(775789/1000000)), ((114551/500000),(493597/1000000)), ((321251/1000000),(505731/1000000)), ((69521/125000),(370921/500000)), ((10627/12500),1), ((141683/1000000),(10899/25000)), ((76729191/251000000),(46127/100000)), ((867381/1000000),1)]
def cutGroup4 : List Cut := [⟨21,3,false,(83397/100000)⟩, ⟨22,5,false,(83397/100000)⟩, ⟨23,1,true,(8211/62500)⟩, ⟨24,0,true,(3957/31250)⟩, ⟨25,1,true,(131477/1000000)⟩, ⟨0,0,false,(79621/200000)⟩, ⟨15,10,true,(10627/12500)⟩, ⟨26,2,false,(865663/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((3957/31250),(79621/200000)), ((131477/1000000),(306237/1000000)), ((17213/25000),(865663/1000000)), ((315543/500000),(83397/100000)), ((43119/62500),(108229/125000)), ((157571/250000),(83397/100000)), ((144451/250000),(775789/1000000)), ((114551/500000),(493597/1000000)), ((321251/1000000),(505731/1000000)), ((69521/125000),(370921/500000)), ((106619/125000),1), ((35567/250000),(27193/62500)), ((76729191/251000000),(458313/1000000)), ((217057/250000),1)]
def cutGroup5 : List Cut := [⟨26,10,true,(106619/125000)⟩, ⟨16,11,true,(35567/250000)⟩, ⟨27,3,true,(315339/500000)⟩, ⟨2,4,true,(43119/62500)⟩, ⟨2,12,false,(458313/1000000)⟩, ⟨3,11,false,(27193/62500)⟩, ⟨4,3,true,(315543/500000)⟩, ⟨5,13,true,(217057/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((3957/31250),(79621/200000)), ((131477/1000000),(306237/1000000)), ((17213/25000),(865663/1000000)), ((315543/500000),(83397/100000)), ((43119/62500),(108229/125000)), ((157571/250000),(83397/100000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((106619/125000),1), ((35567/250000),(27193/62500)), ((76729191/251000000),(458313/1000000)), ((217057/250000),1)]
def cutGroup6 : List Cut := [⟨6,7,false,(19709/40000)⟩, ⟨7,9,false,(74097/100000)⟩, ⟨8,8,false,(502557/1000000)⟩, ⟨8,9,true,(111617/200000)⟩, ⟨9,8,true,(40213/125000)⟩, ⟨10,6,false,(772747/1000000)⟩, ⟨11,7,true,(115509/500000)⟩, ⟨12,6,true,(289189/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((12667/100000),(79621/200000)), ((131477/1000000),(306237/1000000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((106619/125000),1), ((35567/250000),(27193/62500)), ((76729191/251000000),(458313/1000000)), ((217057/250000),1)]
def cutGroup7 : List Cut := [⟨13,5,true,(315543/500000)⟩, ⟨14,2,true,(43119/62500)⟩, ⟨14,4,false,(865663/1000000)⟩, ⟨28,0,true,(12667/100000)⟩, ⟨19,2,false,(17311/20000)⟩, ⟨20,4,false,(17311/20000)⟩, ⟨21,3,false,(416943/500000)⟩, ⟨22,5,false,(416943/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨23,1,true,(131501/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state39, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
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
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  exact coordinate_bounds p hbox hs hstate39


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(76729191/251000000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpmmpmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmpph
