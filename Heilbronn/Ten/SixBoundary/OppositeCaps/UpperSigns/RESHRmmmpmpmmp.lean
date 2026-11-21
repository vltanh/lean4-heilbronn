module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHBoundsRmmmpmpmm

/-! The scalar contradiction of the RE/SH route Rmmmpmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpmmp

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

open UpperSigns.RE_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) true hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-2411280939/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-36955872271/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10028200039/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4866092169/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-40112725783/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-67486644827/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4442550377/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-448057181/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-22757812951/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,7,3) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩, ⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb18 := (Bracket.fact (8,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (4,1,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨148, false, (73027/100000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨389, false, (339742244189/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨135, false, (17453/20000)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨124, false, (855023/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745301/1000000)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨38, false, (267990460123/500000000000)⟩, ⟨35, false, (17453/20000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (677081214597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((677081214597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (8368466451/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((8368466451/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (340852858181/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((340852858181/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (573713/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((573713/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (73027/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((73027/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (115858281313/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((115858281313/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (573713/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((573713/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (339742244189/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((339742244189/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (105990202103/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((105990202103/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (17453/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((17453/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (408304490417/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((408304490417/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (112209718259/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((112209718259/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (872651/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((872651/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (268908750543/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((268908750543/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (835363201571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((835363201571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (872651/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((872651/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (855023/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((855023/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (745301/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((745301/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (437624372651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((437624372651/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (218812036879/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((218812036879/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (73027/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((73027/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (51998324371/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51998324371/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (267990460123/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((267990460123/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (17453/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((17453/20000))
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
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (87790281741/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-87790281741/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (426287/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-426287/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (9315928507/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-9315928507/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (426287/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-426287/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (92722489971/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-92722489971/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,8,9⟩
def clause : Clause := [[(-1,[35, 589]), (1,[58, 359]), (-1,[59, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (1,[68, 589]), (-1,[89, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,3,5,1,7⟩
def clause : Clause := [[(-1,[358, 178]), (-1,[138, 578]), (1,[378, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,5,1,6,9⟩
def clause : Clause := [[(-1,[158, 689]), (-1,[568, 189]), (1,[589, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 7 5 1 8 9
def clause : Clause := [[(-1,[158, 379]), (1,[189, 357]), (-1,[589, 137]), (-1,[159, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 6 0 5 1 8
def clause : Clause := [[(-1,[15, 468]), (-1,[158, 46]), (-1,[18, 456]), (1,[58, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 0 5 1 8
def clause : Clause := [[(-1,[15, 678]), (1,[158, 67]), (-1,[18, 567]), (-1,[58, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(-1,[135, 689]), (1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 2 3 4 5
def clause : Clause := [[(-1,[234, 579]), (-1,[345, 279]), (-1,[245, 379]), (1,[235, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(1,[135, 789]), (-1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 8 9 4 5 1 7
def clause : Clause := [[(-1,[145, 789]), (-1,[157, 489]), (-1,[147, 589]), (1,[457, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (-1,[167, 589]), (1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,2,5,8,9⟩
def clause : Clause := [[(1,[235, 389]), (-1,[238, 359]), (-1,[239, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,2,3,5,8⟩
def clause : Clause := [[(-1,[123, 158]), (-1,[125, 138]), (1,[128, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨8,3,5,1,9⟩
def clause : Clause := [[(-1,[358, 189]), (-1,[138, 589]), (1,[389, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (-1,[568, 178]), (1,[578, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 7 5 1 8 9
def clause : Clause := [[(1,[158, 79]), (-1,[189, 57]), (-1,[589, 17]), (-1,[159, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(1,[135, 278]), (-1,[158, 237]), (-1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 1 2 3 8 9
def clause : Clause := [[(-1,[238, 159]), (-1,[389, 125]), (1,[289, 135]), (-1,[239, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (1,[479, 135]), (-1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (-1,[38, 257]), (1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 5 8 2 3 4 9
def clause : Clause := [[(-1,[234, 589]), (1,[349, 258]), (-1,[249, 358]), (-1,[239, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 7 9 2 3 5 8
def clause : Clause := [[(1,[235, 789]), (-1,[358, 279]), (-1,[258, 379]), (-1,[238, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (-1,[46, 289]), (1,[26, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(1,[135]), (-1,[138]), (1,[358]), (-1,[158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (1,[68, 578]), (-1,[78, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C128

namespace C129
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (1,[567, 178]), (-1,[578, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 4 7 2 3 5 8
def clause : Clause := [[(-1,[235, 478]), (-1,[358, 247]), (1,[258, 347]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 5 8 0 3 4 1
def clause : Clause := [[(-1,[34, 158]), (1,[134, 58]), (-1,[14, 358]), (-1,[13, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(-1,[35, 678]), (-1,[358, 67]), (1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 6 8 5 1 7 9
def clause : Clause := [[(-1,[157, 689]), (-1,[179, 568]), (1,[579, 168]), (-1,[159, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 7 9 2 3 4 8
def clause : Clause := [[(1,[234, 789]), (-1,[348, 279]), (-1,[248, 379]), (-1,[238, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 8 9 2 1 6 7
def clause : Clause := [[(-1,[126, 789]), (-1,[167, 289]), (1,[267, 189]), (-1,[127, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(1,[136]), (1,[368]), (-1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(1,[136]), (-1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(1,[578]), (-1,[589]), (1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.supportPent (3,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C149

namespace C150
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (1,[16, 137]), (-1,[17, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,0,4,1,7⟩
def clause : Clause := [[(-1,[46, 167]), (-1,[16, 467]), (1,[67, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨6,3,4,7,8⟩
def clause : Clause := [[(-1,[346, 678]), (1,[367, 468]), (-1,[368, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨8,0,3,5,9⟩
def clause : Clause := [[(-1,[38, 589]), (1,[58, 389]), (-1,[89, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 4 6 0 1 7 8
def clause : Clause := [[(-1,[17, 468]), (-1,[178, 46]), (1,[78, 146]), (-1,[18, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(-1,[35, 168]), (-1,[358, 16]), (1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 6 8 4 5 1 7
def clause : Clause := [[(-1,[145, 678]), (-1,[157, 468]), (-1,[147, 568]), (1,[457, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.1
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.2
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    signed_clause hs C128.terms (by simpa [C128.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 52, 34], ⟨479, false, (387713/1000000)⟩⟩, ⟨.polynomial 1, [3, 46, 41], ⟨168, false, (464847/1000000)⟩⟩, ⟨.polynomial 2, [4, 46, 41], ⟨178, false, (464847/1000000)⟩⟩, ⟨.polynomial 3, [100, 89, 98, 95, 30], ⟨28, true, (51847/500000)⟩⟩, ⟨.polynomial 4, [98, 90, 0, 93, 32], ⟨18, true, (21503/200000)⟩⟩, ⟨.polynomial 5, [101, 74, 99, 78, 23], ⟨29, true, (13229/125000)⟩⟩, ⟨.polynomial 6, [86, 79, 85, 80, 20], ⟨234, true, (51847/500000)⟩⟩, ⟨.polynomial 7, [104, 66, 100, 87, 33], ⟨235, true, (128853/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (128853/1000000)⟩, ⟨234, true, (51847/500000)⟩, ⟨29, true, (13229/125000)⟩, ⟨18, true, (21503/200000)⟩, ⟨28, true, (51847/500000)⟩, ⟨178, false, (464847/1000000)⟩, ⟨168, false, (464847/1000000)⟩, ⟨479, false, (387713/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [99, 81, 98, 84, 37], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [2, 63, 82, 75, 28], ⟨349, true, (294593/1000000)⟩⟩, ⟨.polynomial 10, [3, 56, 83, 72, 22], ⟨248, true, (3577/31250)⟩⟩, ⟨.polynomial 11, [104, 48, 96, 70, 33], ⟨359, true, (177429/1000000)⟩⟩, ⟨.polynomial 12, [101, 51, 99, 55, 34], ⟨157, true, (51693/500000)⟩⟩, ⟨.polynomial 13, [107, 63, 96, 90, 28], ⟨14, true, (121959/1000000)⟩⟩, ⟨.polynomial 14, [9, 56, 97, 57, 14], ⟨15, true, (10803/100000)⟩⟩, ⟨.polynomial 15, [67, 58, 66, 2, 22], ⟨178, true, (6511/40000)⟩⟩]
def state1 : List Endpoint := [⟨178, true, (6511/40000)⟩, ⟨15, true, (10803/100000)⟩, ⟨14, true, (121959/1000000)⟩, ⟨157, true, (51693/500000)⟩, ⟨359, true, (177429/1000000)⟩, ⟨248, true, (3577/31250)⟩, ⟨349, true, (294593/1000000)⟩, ⟨469, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 46, 56, 51, 14], ⟨569, true, (27909/250000)⟩⟩, ⟨.polynomial 17, [69, 56, 64, 4, 14], ⟨457, true, (11787/100000)⟩⟩, ⟨.polynomial 18, [14, 77, 104, 98, 34], ⟨38, true, (55947/500000)⟩⟩, ⟨.polynomial 19, [105, 49, 100, 59, 20], ⟨68, true, (26729/200000)⟩⟩, ⟨.polynomial 20, [100, 63, 90, 79, 36], ⟨138, true, (31761/250000)⟩⟩, ⟨.polynomial 21, [80, 5, 0, 60, 23], ⟨378, true, (6039/62500)⟩⟩, ⟨.polynomial 22, [65, 52, 62, 55, 23], ⟨168, true, (26729/200000)⟩⟩, ⟨.polynomial 23, [96, 81, 90, 13, 43], ⟨479, true, (61679/500000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (61679/500000)⟩, ⟨168, true, (26729/200000)⟩, ⟨378, true, (6039/62500)⟩, ⟨138, true, (31761/250000)⟩, ⟨68, true, (26729/200000)⟩, ⟨38, true, (55947/500000)⟩, ⟨457, true, (11787/100000)⟩, ⟨569, true, (27909/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 111, 76, 119, 99, 9, 48], ⟨127, true, (69371/500000)⟩⟩, ⟨.polynomial 25, [90, 112, 77, 118, 88, 10, 49], ⟨137, true, (20453/125000)⟩⟩, ⟨.polynomial 26, [78, 112, 73, 11, 77, 113, 50], ⟨178, true, (6993/40000)⟩⟩, ⟨.polynomial 27, [120, 103, 87, 123, 115, 20, 46], ⟨36, true, (142019/1000000)⟩⟩, ⟨.polynomial 28, [124, 88, 104, 121, 119, 20, 41], ⟨26, true, (28891/200000)⟩⟩, ⟨.polynomial 29, [72, 87, 66, 3, 71, 7, 29], ⟨357, true, (172723/1000000)⟩⟩, ⟨.polynomial 30, [125, 82, 102, 16, 117, 107, 37], ⟨27, true, (67049/500000)⟩⟩, ⟨.polynomial 31, [124, 83, 1, 17, 118, 96, 38], ⟨37, true, (180971/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (180971/1000000)⟩, ⟨27, true, (67049/500000)⟩, ⟨357, true, (172723/1000000)⟩, ⟨26, true, (28891/200000)⟩, ⟨36, true, (142019/1000000)⟩, ⟨178, true, (6993/40000)⟩, ⟨137, true, (20453/125000)⟩, ⟨127, true, (69371/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [119, 83, 71, 18, 118, 84, 39], ⟨78, true, (108517/500000)⟩⟩, ⟨.polynomial 33, [91, 110, 100, 98, 112, 85, 37], ⟨237, true, (18343/100000)⟩⟩, ⟨.polynomial 34, [65, 111, 101, 87, 102, 86, 38], ⟨267, true, (129403/1000000)⟩⟩, ⟨.polynomial 35, [20, 83, 78, 126, 30, 91, 57], ⟨146, true, (24161/250000)⟩⟩, ⟨.polynomial 36, [21, 83, 31, 18, 122, 88, 38], ⟨47, true, (25657/200000)⟩⟩, ⟨.polynomial 37, [30, 20, 110, 97, 116, 93, 49], ⟨256, true, (62493/500000)⟩⟩, ⟨.polynomial 38, [23, 70, 33, 79, 124, 74, 40], ⟨67, true, (101079/1000000)⟩⟩, ⟨.polynomial 39, [100, 71, 18, 80, 98, 75, 41], ⟨367, true, (18781/200000)⟩⟩]
def state4 : List Endpoint := [⟨367, true, (18781/200000)⟩, ⟨67, true, (101079/1000000)⟩, ⟨256, true, (62493/500000)⟩, ⟨47, true, (25657/200000)⟩, ⟨146, true, (24161/250000)⟩, ⟨267, true, (129403/1000000)⟩, ⟨237, true, (18343/100000)⟩, ⟨78, true, (108517/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨367, true, (18781/200000)⟩, ⟨67, true, (101079/1000000)⟩, ⟨256, true, (62493/500000)⟩, ⟨47, true, (25657/200000)⟩, ⟨146, true, (24161/250000)⟩, ⟨267, true, (129403/1000000)⟩, ⟨237, true, (18343/100000)⟩, ⟨78, true, (108517/500000)⟩, ⟨37, true, (180971/1000000)⟩, ⟨27, true, (67049/500000)⟩, ⟨357, true, (172723/1000000)⟩, ⟨26, true, (28891/200000)⟩, ⟨36, true, (142019/1000000)⟩, ⟨178, true, (6993/40000)⟩, ⟨137, true, (20453/125000)⟩, ⟨127, true, (69371/500000)⟩, ⟨479, true, (61679/500000)⟩, ⟨168, true, (26729/200000)⟩, ⟨138, true, (31761/250000)⟩, ⟨68, true, (26729/200000)⟩, ⟨38, true, (55947/500000)⟩, ⟨569, true, (27909/250000)⟩, ⟨15, true, (10803/100000)⟩, ⟨14, true, (121959/1000000)⟩, ⟨157, true, (51693/500000)⟩, ⟨359, true, (177429/1000000)⟩, ⟨248, true, (3577/31250)⟩, ⟨469, true, (131143/1000000)⟩, ⟨234, true, (51847/500000)⟩, ⟨29, true, (13229/125000)⟩, ⟨18, true, (21503/200000)⟩, ⟨479, false, (387713/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨148, false, (73027/100000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨389, false, (339742244189/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨135, false, (17453/20000)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745301/1000000)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨35, false, (17453/20000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26, 27, 28, 29, 31, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 74, 75, 76, 77, 78, 80, 82, 83, 85, 86, 88, 89, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 111, 112, 113, 116, 117, 118, 120, 122, 123, 124, 126, 127, 131, 133, 134, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [80, 59, 18, 21, 78, 61, 34], ⟨369, true, (79373/500000)⟩⟩, ⟨.polynomial 41, [29, 65, 85, 86, 92, 78, 32], ⟨235, true, (158719/1000000)⟩⟩, ⟨.polynomial 42, [69, 79, 20, 66, 80, 62, 45], ⟨789, true, (117233/1000000)⟩⟩, ⟨.polynomial 43, [79, 0, 27, 72, 75, 66, 35], ⟨457, true, (126811/1000000)⟩⟩, ⟨.polynomial 44, [72, 1, 66, 67, 28, 63, 36], ⟨567, true, (98941/1000000)⟩⟩, ⟨.polynomial 45, [16, 103, 94], ⟨24, true, (66091/200000)⟩⟩, ⟨.polynomial 46, [15, 103, 93], ⟨25, true, (160049/500000)⟩⟩, ⟨.polynomial 47, [19, 105, 89], ⟨34, true, (328019/1000000)⟩⟩]
def state5 : List Endpoint := [⟨34, true, (328019/1000000)⟩, ⟨25, true, (160049/500000)⟩, ⟨24, true, (66091/200000)⟩, ⟨567, true, (98941/1000000)⟩, ⟨457, true, (126811/1000000)⟩, ⟨789, true, (117233/1000000)⟩, ⟨235, true, (158719/1000000)⟩, ⟨369, true, (79373/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [106, 27, 78], ⟨48, true, (63929/200000)⟩⟩, ⟨.polynomial 49, [12, 102, 25], ⟨49, true, (344643/1000000)⟩⟩, ⟨.polynomial 50, [107, 11, 5], ⟨56, true, (14651/50000)⟩⟩, ⟨.polynomial 51, [17, 96, 88], ⟨239, true, (36943/100000)⟩⟩, ⟨.polynomial 52, [101, 17, 83], ⟨247, true, (315403/1000000)⟩⟩, ⟨.polynomial 53, [100, 28, 37], ⟨125, true, (41891/125000)⟩⟩, ⟨.polynomial 54, [96, 14, 85], ⟨347, true, (55981/200000)⟩⟩, ⟨.polynomial 55, [97, 14, 42], ⟨349, true, (382889/1000000)⟩⟩]
def state6 : List Endpoint := [⟨349, true, (382889/1000000)⟩, ⟨347, true, (55981/200000)⟩, ⟨125, true, (41891/125000)⟩, ⟨247, true, (315403/1000000)⟩, ⟨239, true, (36943/100000)⟩, ⟨56, true, (14651/50000)⟩, ⟨49, true, (344643/1000000)⟩, ⟨48, true, (63929/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [26, 30, 40], ⟨135, true, (439733/1000000)⟩⟩, ⟨.polynomial 57, [31, 94, 77], ⟨139, true, (43703/125000)⟩⟩, ⟨.polynomial 58, [14, 90, 42], ⟨145, true, (323197/1000000)⟩⟩, ⟨.polynomial 59, [23, 89, 36], ⟨148, true, (323289/1000000)⟩⟩, ⟨.polynomial 60, [90, 47, 79], ⟨489, true, (317143/1000000)⟩⟩, ⟨.polynomial 61, [45, 16, 83], ⟨156, true, (295327/1000000)⟩⟩, ⟨.polynomial 62, [87, 43, 81], ⟨589, true, (74409/250000)⟩⟩, ⟨.polynomial 63, [36, 83, 20], ⟨189, true, (192529/500000)⟩⟩]
def state7 : List Endpoint := [⟨189, true, (192529/500000)⟩, ⟨589, true, (74409/250000)⟩, ⟨156, true, (295327/1000000)⟩, ⟨489, true, (317143/1000000)⟩, ⟨148, true, (323289/1000000)⟩, ⟨145, true, (323197/1000000)⟩, ⟨139, true, (43703/125000)⟩, ⟨135, true, (439733/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [12, 65], ⟨123, true, (60127/500000)⟩⟩, ⟨.polynomial 65, [47], ⟨13, true, (10803/100000)⟩⟩, ⟨.polynomial 66, [7], ⟨134, false, (676803/1000000)⟩⟩, ⟨.polynomial 67, [111], ⟨135, false, (721/1000)⟩⟩, ⟨.polynomial 67, [11], ⟨345, false, (560267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [87, 118, 127, 40, 58, 77], ⟨269, false, (623151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [88, 119, 128, 41, 20, 118], ⟨469, true, (139991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [88, 118, 128, 40, 89, 80], ⟨247, false, (597/1000)⟩⟩]
def state8 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨469, true, (139991/1000000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨345, false, (560267/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (676803/1000000)⟩, ⟨13, true, (10803/100000)⟩, ⟨123, true, (60127/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [87, 109, 125, 40, 128, 110, 9], ⟨578, true, (329443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [86, 103, 52, 131, 128, 105, 46], ⟨167, true, (5171/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [86, 1, 41, 131, 56, 101], ⟨157, true, (114403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 2, 42, 132, 129, 101, 11], ⟨179, true, (1938/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [86, 113, 121, 42, 124, 20], ⟨479, true, (16797/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [86, 112, 39, 126, 129, 118, 115], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [6, 109, 43, 127, 124, 111, 102], ⟨569, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [87, 2, 124, 26, 139, 62, 133], ⟨17, true, (48043/500000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (48043/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨479, true, (16797/125000)⟩, ⟨179, true, (1938/15625)⟩, ⟨157, true, (114403/1000000)⟩, ⟨167, true, (5171/50000)⟩, ⟨578, true, (329443/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨17, true, (48043/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨479, true, (16797/125000)⟩, ⟨179, true, (1938/15625)⟩, ⟨157, true, (114403/1000000)⟩, ⟨167, true, (5171/50000)⟩, ⟨469, true, (139991/1000000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨345, false, (560267/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (676803/1000000)⟩, ⟨13, true, (10803/100000)⟩, ⟨123, true, (60127/500000)⟩, ⟨589, true, (74409/250000)⟩, ⟨156, true, (295327/1000000)⟩, ⟨489, true, (317143/1000000)⟩, ⟨148, true, (323289/1000000)⟩, ⟨145, true, (323197/1000000)⟩, ⟨139, true, (43703/125000)⟩, ⟨135, true, (439733/1000000)⟩, ⟨347, true, (55981/200000)⟩, ⟨125, true, (41891/125000)⟩, ⟨247, true, (315403/1000000)⟩, ⟨239, true, (36943/100000)⟩, ⟨56, true, (14651/50000)⟩, ⟨48, true, (63929/200000)⟩, ⟨34, true, (328019/1000000)⟩, ⟨25, true, (160049/500000)⟩, ⟨24, true, (66091/200000)⟩, ⟨789, true, (117233/1000000)⟩, ⟨235, true, (158719/1000000)⟩, ⟨369, true, (79373/500000)⟩, ⟨47, true, (25657/200000)⟩, ⟨146, true, (24161/250000)⟩, ⟨237, true, (18343/100000)⟩, ⟨357, true, (172723/1000000)⟩, ⟨137, true, (20453/125000)⟩, ⟨168, true, (26729/200000)⟩, ⟨138, true, (31761/250000)⟩, ⟨38, true, (55947/500000)⟩, ⟨15, true, (10803/100000)⟩, ⟨14, true, (121959/1000000)⟩, ⟨359, true, (177429/1000000)⟩, ⟨248, true, (3577/31250)⟩, ⟨18, true, (21503/200000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨148, false, (73027/100000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨389, false, (339742244189/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨35, false, (17453/20000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 37, 38, 39, 43, 44, 46, 50, 54, 57, 58, 60, 62, 63, 65, 66, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 104, 105, 106, 107, 110, 111, 112, 113, 114, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 136, 137, 138, 139, 140, 141] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [9, 80, 83, 85, 102, 29, 28], ⟨26, true, (2658/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [10, 81, 84, 86, 13, 43, 42], ⟨16, true, (55171/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [11, 82, 85, 87, 37, 25, 92], ⟨267, true, (144927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [12, 83, 86, 88, 27, 94, 92], ⟨269, true, (362897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [13, 84, 87, 89, 14, 57], ⟨156, false, (72109/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [14, 85, 88, 90, 86, 8, 76], ⟨679, true, (24967/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [61, 10, 87, 43, 93, 24, 84], ⟨457, true, (157461/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [62, 11, 88, 44, 90, 22, 8], ⟨567, true, (6357/50000)⟩⟩]
def state10 : List Endpoint := [⟨567, true, (6357/50000)⟩, ⟨457, true, (157461/1000000)⟩, ⟨679, true, (24967/250000)⟩, ⟨156, false, (72109/125000)⟩, ⟨269, true, (362897/1000000)⟩, ⟨267, true, (144927/1000000)⟩, ⟨16, true, (55171/500000)⟩, ⟨26, true, (2658/15625)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [63, 12, 89, 45, 90, 82, 22], ⟨578, true, (169677/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [64, 13, 90, 46, 11, 47, 79], ⟨678, true, (12873/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 15, 87, 3, 39, 38, 111], ⟨27, true, (177163/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 16, 88, 4, 38, 111, 23], ⟨37, true, (104769/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 17, 89, 5, 111, 37, 10], ⟨67, true, (130183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [66, 18, 90, 6, 39, 110, 58], ⟨78, true, (48977/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [67, 19, 91, 7, 107, 36], ⟨127, true, (139329/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [68, 20, 92, 8, 102, 25], ⟨357, false, (404717/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, false, (404717/1000000)⟩, ⟨127, true, (139329/1000000)⟩, ⟨78, true, (48977/200000)⟩, ⟨67, true, (130183/1000000)⟩, ⟨37, true, (104769/500000)⟩, ⟨27, true, (177163/1000000)⟩, ⟨678, true, (12873/125000)⟩, ⟨578, true, (169677/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [69, 21, 93, 9, 100, 98, 55], ⟨378, true, (66247/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [70, 22, 94, 10, 69, 68], ⟨478, false, (270697/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [71, 23, 95, 11, 97, 66], ⟨578, false, (257887/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [72, 24, 96, 12, 36, 93], ⟨178, true, (35393/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [73, 25, 97, 13, 36, 34, 66], ⟨789, false, (32907/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [3, 11, 96, 97, 99, 92, 35], ⟨569, true, (16019/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [71, 92, 29, 97, 43, 5, 103], ⟨367, true, (7913/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [18, 29, 15, 28, 105, 62, 25], ⟨378, true, (74449/500000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (74449/500000)⟩, ⟨367, true, (7913/62500)⟩, ⟨569, true, (16019/125000)⟩, ⟨789, false, (32907/100000)⟩, ⟨178, true, (35393/200000)⟩, ⟨578, false, (257887/500000)⟩, ⟨478, false, (270697/500000)⟩, ⟨378, true, (66247/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,5, false⟩, [72, 4, 15, 29, 65, 88], ⟨57, false, (291429/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [6, 15, 97, 17, 125, 13, 65], ⟨36, true, (199727/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [7, 16, 98, 18, 1, 90], ⟨56, false, (29761/50000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,8, false⟩, [8, 17, 99, 19, 124, 13], ⟨68, true, (7309/40000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [9, 18, 100, 20, 102, 8], ⟨168, true, (170479/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [76, 99, 7, 101, 60, 123, 53], ⟨236, true, (27999/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,1, true⟩, [77, 100, 8, 102, 50, 69, 49], ⟨136, true, (40113/200000)⟩⟩, ⟨.polynomial 68, [30, 130, 123], ⟨24, true, (22257/62500)⟩⟩]
def state13 : List Endpoint := [⟨24, true, (22257/62500)⟩, ⟨136, true, (40113/200000)⟩, ⟨236, true, (27999/200000)⟩, ⟨168, true, (170479/1000000)⟩, ⟨68, true, (7309/40000)⟩, ⟨56, false, (29761/50000)⟩, ⟨36, true, (199727/1000000)⟩, ⟨57, false, (291429/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [21, 130, 122], ⟨25, true, (363163/1000000)⟩⟩, ⟨.polynomial 70, [7, 132, 118], ⟨34, true, (385727/1000000)⟩⟩, ⟨.polynomial 71, [22, 132, 70], ⟨35, true, (475261/1000000)⟩⟩, ⟨.polynomial 72, [134, 7, 110], ⟨48, true, (14749/40000)⟩⟩, ⟨.polynomial 73, [69, 131, 39], ⟨49, true, (355661/1000000)⟩⟩, ⟨.polynomial 74, [23, 132, 67], ⟨89, true, (227559/500000)⟩⟩, ⟨.polynomial 75, [130, 35, 114], ⟨247, true, (330927/1000000)⟩⟩, ⟨.polynomial 76, [129, 24, 44], ⟨125, true, (86683/250000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (86683/250000)⟩, ⟨247, true, (330927/1000000)⟩, ⟨89, true, (227559/500000)⟩, ⟨49, true, (355661/1000000)⟩, ⟨48, true, (14749/40000)⟩, ⟨35, true, (475261/1000000)⟩, ⟨34, true, (385727/1000000)⟩, ⟨25, true, (363163/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨125, true, (86683/250000)⟩, ⟨247, true, (330927/1000000)⟩, ⟨89, true, (227559/500000)⟩, ⟨49, true, (355661/1000000)⟩, ⟨48, true, (14749/40000)⟩, ⟨35, true, (475261/1000000)⟩, ⟨34, true, (385727/1000000)⟩, ⟨25, true, (363163/1000000)⟩, ⟨24, true, (22257/62500)⟩, ⟨136, true, (40113/200000)⟩, ⟨236, true, (27999/200000)⟩, ⟨168, true, (170479/1000000)⟩, ⟨68, true, (7309/40000)⟩, ⟨56, false, (29761/50000)⟩, ⟨378, true, (74449/500000)⟩, ⟨367, true, (7913/62500)⟩, ⟨569, true, (16019/125000)⟩, ⟨789, false, (32907/100000)⟩, ⟨178, true, (35393/200000)⟩, ⟨578, false, (257887/500000)⟩, ⟨357, false, (404717/1000000)⟩, ⟨78, true, (48977/200000)⟩, ⟨67, true, (130183/1000000)⟩, ⟨37, true, (104769/500000)⟩, ⟨678, true, (12873/125000)⟩, ⟨578, true, (169677/500000)⟩, ⟨567, true, (6357/50000)⟩, ⟨457, true, (157461/1000000)⟩, ⟨679, true, (24967/250000)⟩, ⟨269, true, (362897/1000000)⟩, ⟨16, true, (55171/500000)⟩, ⟨17, true, (48043/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨479, true, (16797/125000)⟩, ⟨179, true, (1938/15625)⟩, ⟨157, true, (114403/1000000)⟩, ⟨167, true, (5171/50000)⟩, ⟨469, true, (139991/1000000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (676803/1000000)⟩, ⟨13, true, (10803/100000)⟩, ⟨123, true, (60127/500000)⟩, ⟨239, true, (36943/100000)⟩, ⟨789, true, (117233/1000000)⟩, ⟨369, true, (79373/500000)⟩, ⟨146, true, (24161/250000)⟩, ⟨237, true, (18343/100000)⟩, ⟨357, true, (172723/1000000)⟩, ⟨137, true, (20453/125000)⟩, ⟨138, true, (31761/250000)⟩, ⟨38, true, (55947/500000)⟩, ⟨15, true, (10803/100000)⟩, ⟨359, true, (177429/1000000)⟩, ⟨248, true, (3577/31250)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨389, false, (339742244189/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨35, false, (17453/20000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 30, 31, 32, 33, 34, 36, 38, 40, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 64, 70, 72, 74, 75, 76, 77, 79, 80, 81, 83, 84, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 141, 142] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [91, 15, 83], ⟨347, true, (9769/31250)⟩⟩, ⟨.polynomial 78, [92, 46, 38], ⟨349, true, (391737/1000000)⟩⟩, ⟨.polynomial 79, [50, 51, 37], ⟨135, true, (1803/4000)⟩⟩, ⟨.polynomial 80, [92, 35, 82], ⟨358, true, (304069/1000000)⟩⟩, ⟨.polynomial 81, [31, 88, 39], ⟨145, true, (5701/15625)⟩⟩, ⟨.polynomial 82, [51, 87, 16], ⟨148, true, (360123/1000000)⟩⟩, ⟨.polynomial 0, [90, 39, 40], ⟨149, true, (21963/62500)⟩⟩, ⟨.polynomial 83, [90, 89, 31], ⟨478, true, (36123/125000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (36123/125000)⟩, ⟨149, true, (21963/62500)⟩, ⟨148, true, (360123/1000000)⟩, ⟨145, true, (5701/15625)⟩, ⟨358, true, (304069/1000000)⟩, ⟨135, true, (1803/4000)⟩, ⟨349, true, (391737/1000000)⟩, ⟨347, true, (9769/31250)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [90, 45, 85], ⟨489, true, (325991/1000000)⟩⟩, ⟨.polynomial 85, [44, 35, 45], ⟨156, true, (344963/1000000)⟩⟩, ⟨.polynomial 1, [67, 0, 89], ⟨168, false, (99721/250000)⟩⟩, ⟨.polynomial 86, [90, 27, 88], ⟨589, true, (39269/125000)⟩⟩, ⟨.polynomial 87, [48, 46, 40], ⟨169, true, (8183/25000)⟩⟩, ⟨.polynomial 88, [31, 47, 57], ⟨189, true, (41823/100000)⟩⟩, ⟨.polynomial 3, [120, 116, 21, 65, 89], ⟨28, true, (60263/500000)⟩⟩, ⟨.polynomial 6, [115, 112, 58, 69, 80], ⟨234, true, (61209/500000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (61209/500000)⟩, ⟨28, true, (60263/500000)⟩, ⟨189, true, (41823/100000)⟩, ⟨169, true, (8183/25000)⟩, ⟨589, true, (39269/125000)⟩, ⟨168, false, (99721/250000)⟩, ⟨156, true, (344963/1000000)⟩, ⟨489, true, (325991/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [116, 69, 59, 12, 77], ⟨235, true, (47401/250000)⟩⟩, ⟨.polynomial 8, [121, 114, 20, 115, 93], ⟨469, true, (35369/250000)⟩⟩, ⟨.polynomial 10, [2, 9, 115, 108, 82], ⟨248, true, (25581/200000)⟩⟩, ⟨.polynomial 90, [90, 58, 71, 15, 100], ⟨35, false, (53873/62500)⟩⟩, ⟨.polynomial 12, [72, 45, 123, 101, 91], ⟨157, true, (115627/1000000)⟩⟩, ⟨.polynomial 13, [126, 14, 122, 120, 87], ⟨14, true, (134479/1000000)⟩⟩, ⟨.polynomial 91, [63, 103, 74, 72, 61], ⟨18, true, (123019/1000000)⟩⟩, ⟨.polynomial 14, [0, 103, 124, 104, 78], ⟨15, true, (110119/1000000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (110119/1000000)⟩, ⟨18, true, (123019/1000000)⟩, ⟨14, true, (134479/1000000)⟩, ⟨157, true, (115627/1000000)⟩, ⟨35, false, (53873/62500)⟩, ⟨248, true, (25581/200000)⟩, ⟨469, true, (35369/250000)⟩, ⟨235, true, (47401/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 92, [66, 105, 24, 74, 63], ⟨128, true, (88423/500000)⟩⟩, ⟨.polynomial 15, [109, 106, 19, 4, 85], ⟨178, true, (92539/500000)⟩⟩, ⟨.polynomial 16, [16, 103, 105, 13, 15], ⟨569, true, (156743/1000000)⟩⟩, ⟨.polynomial 18, [12, 23, 129, 127, 94], ⟨38, true, (121133/1000000)⟩⟩, ⟨.polynomial 20, [128, 109, 3, 24, 95], ⟨138, true, (141633/1000000)⟩⟩, ⟨.polynomial 93, [25, 15, 0, 17, 86], ⟨389, true, (205133/1000000)⟩⟩, ⟨.polynomial 94, [111, 54, 109, 4, 49], ⟨168, true, (171941/1000000)⟩⟩, ⟨.polynomial 24, [130, 134, 115, 38, 32, 7, 104], ⟨127, true, (159217/1000000)⟩⟩]
def state18 : List Endpoint := [⟨127, true, (159217/1000000)⟩, ⟨168, true, (171941/1000000)⟩, ⟨389, true, (205133/1000000)⟩, ⟨138, true, (141633/1000000)⟩, ⟨38, true, (121133/1000000)⟩, ⟨569, true, (156743/1000000)⟩, ⟨178, true, (92539/500000)⟩, ⟨128, true, (88423/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [124, 135, 116, 37, 31, 8, 105], ⟨137, true, (85701/500000)⟩⟩, ⟨.polynomial 26, [117, 135, 25, 9, 27, 136, 106], ⟨178, true, (188197/1000000)⟩⟩, ⟨.polynomial 95, [20, 137, 22, 65, 114, 55, 91], ⟨79, true, (109763/1000000)⟩⟩, ⟨.polynomial 96, [116, 82, 6, 131, 31, 3, 74], ⟨278, true, (32747/125000)⟩⟩, ⟨.polynomial 29, [117, 124, 24, 3, 116, 50, 91], ⟨357, true, (95823/500000)⟩⟩, ⟨.polynomial 32, [140, 31, 62, 15, 139, 121, 97], ⟨78, true, (12521/50000)⟩⟩, ⟨.polynomial 97, [21, 84, 127, 137, 48, 33, 78], ⟨256, true, (80561/500000)⟩⟩, ⟨.polynomial 33, [127, 138, 133, 131, 82, 123, 98], ⟨237, true, (198089/1000000)⟩⟩]
def state19 : List Endpoint := [⟨237, true, (198089/1000000)⟩, ⟨256, true, (80561/500000)⟩, ⟨78, true, (12521/50000)⟩, ⟨357, true, (95823/500000)⟩, ⟨278, true, (32747/125000)⟩, ⟨79, true, (109763/1000000)⟩, ⟨178, true, (188197/1000000)⟩, ⟨137, true, (85701/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨237, true, (198089/1000000)⟩, ⟨256, true, (80561/500000)⟩, ⟨78, true, (12521/50000)⟩, ⟨357, true, (95823/500000)⟩, ⟨278, true, (32747/125000)⟩, ⟨79, true, (109763/1000000)⟩, ⟨178, true, (188197/1000000)⟩, ⟨137, true, (85701/500000)⟩, ⟨127, true, (159217/1000000)⟩, ⟨168, true, (171941/1000000)⟩, ⟨389, true, (205133/1000000)⟩, ⟨138, true, (141633/1000000)⟩, ⟨38, true, (121133/1000000)⟩, ⟨569, true, (156743/1000000)⟩, ⟨15, true, (110119/1000000)⟩, ⟨18, true, (123019/1000000)⟩, ⟨14, true, (134479/1000000)⟩, ⟨157, true, (115627/1000000)⟩, ⟨35, false, (53873/62500)⟩, ⟨248, true, (25581/200000)⟩, ⟨469, true, (35369/250000)⟩, ⟨234, true, (61209/500000)⟩, ⟨169, true, (8183/25000)⟩, ⟨589, true, (39269/125000)⟩, ⟨156, true, (344963/1000000)⟩, ⟨489, true, (325991/1000000)⟩, ⟨145, true, (5701/15625)⟩, ⟨358, true, (304069/1000000)⟩, ⟨135, true, (1803/4000)⟩, ⟨349, true, (391737/1000000)⟩, ⟨347, true, (9769/31250)⟩, ⟨125, true, (86683/250000)⟩, ⟨89, true, (227559/500000)⟩, ⟨48, true, (14749/40000)⟩, ⟨34, true, (385727/1000000)⟩, ⟨25, true, (363163/1000000)⟩, ⟨24, true, (22257/62500)⟩, ⟨136, true, (40113/200000)⟩, ⟨68, true, (7309/40000)⟩, ⟨56, false, (29761/50000)⟩, ⟨789, false, (32907/100000)⟩, ⟨357, false, (404717/1000000)⟩, ⟨67, true, (130183/1000000)⟩, ⟨37, true, (104769/500000)⟩, ⟨578, true, (169677/500000)⟩, ⟨679, true, (24967/250000)⟩, ⟨269, true, (362897/1000000)⟩, ⟨16, true, (55171/500000)⟩, ⟨17, true, (48043/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨179, true, (1938/15625)⟩, ⟨167, true, (5171/50000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨239, true, (36943/100000)⟩, ⟨146, true, (24161/250000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 30, 31, 35, 36, 37, 38, 39, 40, 42, 44, 46, 47, 48, 49, 52, 53, 57, 60, 62, 63, 65, 68, 69, 70, 71, 72, 74, 76, 78, 79, 83, 86, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [45, 98, 93, 55, 46, 83, 60], ⟨267, true, (148697/1000000)⟩⟩, ⟨.polynomial 98, [100, 80, 11, 32, 55, 81, 54], ⟨289, true, (1457/3125)⟩⟩, ⟨.polynomial 99, [32, 81, 89, 28, 31, 19, 55], ⟨479, true, (2347/15625)⟩⟩, ⟨.polynomial 100, [108, 47, 102, 105, 15, 98, 44], ⟨28, true, (25437/200000)⟩⟩, ⟨.polynomial 101, [20, 82, 51, 89, 107, 84, 75], ⟨146, true, (49877/500000)⟩⟩, ⟨.polynomial 102, [21, 49, 88, 106, 53, 90, 63], ⟨47, true, (2224/15625)⟩⟩, ⟨.polynomial 103, [27, 29, 102, 33, 60, 91, 70], ⟨258, true, (173791/500000)⟩⟩, ⟨.polynomial 104, [28, 83, 103, 56, 61, 88, 71], ⟨268, true, (39089/250000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (39089/250000)⟩, ⟨258, true, (173791/500000)⟩, ⟨47, true, (2224/15625)⟩, ⟨146, true, (49877/500000)⟩, ⟨28, true, (25437/200000)⟩, ⟨479, true, (2347/15625)⟩, ⟨289, true, (1457/3125)⟩, ⟨267, true, (148697/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [36, 84, 19, 21, 35, 30, 66], ⟨369, true, (6111/31250)⟩⟩, ⟨.polynomial 105, [36, 102, 2, 96, 108, 86, 49], ⟨235, true, (210449/1000000)⟩⟩, ⟨.polynomial 42, [90, 97, 21, 87, 37, 60, 63], ⟨789, true, (80047/500000)⟩⟩, ⟨.polynomial 106, [47, 87, 108, 43, 114, 9, 70], ⟨26, true, (6971/40000)⟩⟩, ⟨.polynomial 43, [38, 1, 29, 37, 95, 35, 68], ⟨457, true, (90813/500000)⟩⟩, ⟨.polynomial 44, [37, 2, 64, 36, 30, 89, 69], ⟨567, true, (142709/1000000)⟩⟩, ⟨.polynomial 45, [2, 117, 111], ⟨24, true, (14411/40000)⟩⟩, ⟨.polynomial 107, [58, 117, 18], ⟨35, true, (61773/125000)⟩⟩]
def state21 : List Endpoint := [⟨35, true, (61773/125000)⟩, ⟨24, true, (14411/40000)⟩, ⟨567, true, (142709/1000000)⟩, ⟨457, true, (90813/500000)⟩, ⟨26, true, (6971/40000)⟩, ⟨789, true, (80047/500000)⟩, ⟨235, true, (210449/1000000)⟩, ⟨369, true, (6111/31250)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 108, [10, 118, 3], ⟨45, true, (208481/500000)⟩⟩, ⟨.polynomial 49, [11, 22, 14], ⟨49, true, (402307/1000000)⟩⟩, ⟨.polynomial 50, [120, 60, 4], ⟨56, true, (91473/250000)⟩⟩, ⟨.polynomial 51, [19, 112, 106], ⟨239, true, (384089/1000000)⟩⟩, ⟨.polynomial 109, [117, 21, 106], ⟨245, true, (173561/500000)⟩⟩, ⟨.polynomial 52, [118, 20, 103], ⟨247, true, (334697/1000000)⟩⟩, ⟨.polynomial 110, [23, 14, 100], ⟨258, true, (205239/500000)⟩⟩, ⟨.polynomial 56, [26, 30, 40], ⟨135, true, (19147/40000)⟩⟩]
def state22 : List Endpoint := [⟨135, true, (19147/40000)⟩, ⟨258, true, (205239/500000)⟩, ⟨247, true, (334697/1000000)⟩, ⟨245, true, (173561/500000)⟩, ⟨239, true, (384089/1000000)⟩, ⟨56, true, (91473/250000)⟩, ⟨49, true, (402307/1000000)⟩, ⟨45, true, (208481/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 111, [77, 87, 104], ⟨138, false, (69619/125000)⟩⟩, ⟨.polynomial 57, [32, 112, 75], ⟨139, true, (194217/500000)⟩⟩, ⟨.polynomial 58, [13, 109, 43], ⟨145, true, (390253/1000000)⟩⟩, ⟨.polynomial 60, [108, 47, 103], ⟨489, true, (81869/250000)⟩⟩, ⟨.polynomial 61, [45, 14, 79], ⟨156, true, (90439/250000)⟩⟩, ⟨.polynomial 62, [107, 42, 105], ⟨589, true, (342743/1000000)⟩⟩, ⟨.polynomial 63, [36, 80, 19], ⟨189, true, (472323/1000000)⟩⟩, ⟨.polynomial 64, [11, 93], ⟨123, true, (62513/500000)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (62513/500000)⟩, ⟨189, true, (472323/1000000)⟩, ⟨589, true, (342743/1000000)⟩, ⟨156, true, (90439/250000)⟩, ⟨489, true, (81869/250000)⟩, ⟨145, true, (390253/1000000)⟩, ⟨139, true, (194217/500000)⟩, ⟨138, false, (69619/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 112, [12, 84], ⟨236, true, (37531/250000)⟩⟩, ⟨.polynomial 65, [47], ⟨13, true, (110119/1000000)⟩⟩, ⟨.polynomial 66, [7], ⟨134, false, (609747/1000000)⟩⟩, ⟨.polynomial 67, [11], ⟨345, false, (20853/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [111, 133, 139, 24, 19, 15], ⟨456, true, (20597/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [112, 134, 140, 25, 19, 133], ⟨469, true, (147763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [112, 125, 43, 81, 139, 65, 8], ⟨578, true, (89349/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [111, 120, 77, 142, 87, 122, 45], ⟨167, true, (26379/250000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (26379/250000)⟩, ⟨578, true, (89349/250000)⟩, ⟨469, true, (147763/1000000)⟩, ⟨456, true, (20597/200000)⟩, ⟨345, false, (20853/40000)⟩, ⟨134, false, (609747/1000000)⟩, ⟨13, true, (110119/1000000)⟩, ⟨236, true, (37531/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨167, true, (26379/250000)⟩, ⟨578, true, (89349/250000)⟩, ⟨469, true, (147763/1000000)⟩, ⟨456, true, (20597/200000)⟩, ⟨345, false, (20853/40000)⟩, ⟨134, false, (609747/1000000)⟩, ⟨13, true, (110119/1000000)⟩, ⟨236, true, (37531/250000)⟩, ⟨123, true, (62513/500000)⟩, ⟨189, true, (472323/1000000)⟩, ⟨589, true, (342743/1000000)⟩, ⟨156, true, (90439/250000)⟩, ⟨489, true, (81869/250000)⟩, ⟨145, true, (390253/1000000)⟩, ⟨139, true, (194217/500000)⟩, ⟨138, false, (69619/125000)⟩, ⟨135, true, (19147/40000)⟩, ⟨258, true, (205239/500000)⟩, ⟨247, true, (334697/1000000)⟩, ⟨239, true, (384089/1000000)⟩, ⟨56, true, (91473/250000)⟩, ⟨35, true, (61773/125000)⟩, ⟨24, true, (14411/40000)⟩, ⟨567, true, (142709/1000000)⟩, ⟨457, true, (90813/500000)⟩, ⟨789, true, (80047/500000)⟩, ⟨235, true, (210449/1000000)⟩, ⟨369, true, (6111/31250)⟩, ⟨47, true, (2224/15625)⟩, ⟨146, true, (49877/500000)⟩, ⟨28, true, (25437/200000)⟩, ⟨479, true, (2347/15625)⟩, ⟨237, true, (198089/1000000)⟩, ⟨256, true, (80561/500000)⟩, ⟨78, true, (12521/50000)⟩, ⟨357, true, (95823/500000)⟩, ⟨278, true, (32747/125000)⟩, ⟨79, true, (109763/1000000)⟩, ⟨178, true, (188197/1000000)⟩, ⟨137, true, (85701/500000)⟩, ⟨127, true, (159217/1000000)⟩, ⟨168, true, (171941/1000000)⟩, ⟨138, true, (141633/1000000)⟩, ⟨38, true, (121133/1000000)⟩, ⟨569, true, (156743/1000000)⟩, ⟨15, true, (110119/1000000)⟩, ⟨18, true, (123019/1000000)⟩, ⟨14, true, (134479/1000000)⟩, ⟨35, false, (53873/62500)⟩, ⟨248, true, (25581/200000)⟩, ⟨358, true, (304069/1000000)⟩, ⟨347, true, (9769/31250)⟩, ⟨48, true, (14749/40000)⟩, ⟨34, true, (385727/1000000)⟩, ⟨25, true, (363163/1000000)⟩, ⟨136, true, (40113/200000)⟩, ⟨56, false, (29761/50000)⟩, ⟨67, true, (130183/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 27, 29, 30, 31, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 67, 70, 73, 74, 75, 77, 79, 82, 89, 93, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [56, 23, 57, 104, 43, 50, 58], ⟨378, true, (39871/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,4, true⟩, [75, 2, 35, 105, 77, 53], ⟨47, false, (295753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,1, false⟩, [76, 3, 36, 106, 8, 61, 17], ⟨137, false, (364193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [77, 4, 37, 107, 48, 86], ⟨157, true, (118707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [78, 5, 38, 108, 106, 86, 13], ⟨179, true, (26661/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [77, 8, 38, 104, 106, 96, 55], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [77, 37, 101, 24, 112, 53, 108], ⟨17, true, (4871/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [75, 32, 102, 43, 105, 19], ⟨479, true, (81109/500000)⟩⟩]
def state25 : List Endpoint := [⟨479, true, (81109/500000)⟩, ⟨17, true, (4871/50000)⟩, ⟨368, true, (15181/125000)⟩, ⟨179, true, (26661/200000)⟩, ⟨157, true, (118707/1000000)⟩, ⟨137, false, (364193/1000000)⟩, ⟨47, false, (295753/1000000)⟩, ⟨378, true, (39871/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [12, 11, 98, 100, 14, 55, 53], ⟨16, true, (3577/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [13, 12, 99, 101, 41, 27, 106], ⟨267, true, (39219/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [14, 13, 100, 102, 29, 108, 106], ⟨269, true, (11681/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [15, 14, 101, 103, 100, 3, 91], ⟨679, true, (105347/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [17, 41, 67, 104, 106, 25], ⟨456, true, (52583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [18, 42, 68, 105, 72, 78], ⟨156, false, (112517/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [80, 9, 103, 53, 104, 25, 58], ⟨567, true, (145057/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [81, 10, 104, 54, 65, 98, 25], ⟨578, true, (366231/1000000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (366231/1000000)⟩, ⟨567, true, (145057/1000000)⟩, ⟨156, false, (112517/200000)⟩, ⟨456, true, (52583/500000)⟩, ⟨679, true, (105347/1000000)⟩, ⟨269, true, (11681/31250)⟩, ⟨267, true, (39219/250000)⟩, ⟨16, true, (3577/31250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [82, 11, 105, 55, 10, 57, 95], ⟨678, true, (21827/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [82, 13, 103, 41, 39, 71, 123], ⟨27, true, (38419/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [83, 14, 104, 42, 71, 39, 24], ⟨37, true, (114701/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [84, 15, 105, 43, 124, 39, 10], ⟨67, true, (144031/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [85, 16, 106, 44, 72, 123, 66], ⟨78, true, (53283/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [86, 17, 107, 45, 25, 26], ⟨347, false, (469251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [87, 18, 108, 46, 87], ⟨457, false, (181003/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [88, 19, 109, 47, 111, 85], ⟨578, false, (254399/500000)⟩⟩]
def state27 : List Endpoint := [⟨578, false, (254399/500000)⟩, ⟨457, false, (181003/500000)⟩, ⟨347, false, (469251/1000000)⟩, ⟨78, true, (53283/200000)⟩, ⟨67, true, (144031/1000000)⟩, ⟨37, true, (114701/500000)⟩, ⟨27, true, (38419/200000)⟩, ⟨678, true, (21827/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [89, 20, 110, 48, 36, 34, 84], ⟨789, false, (62413/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [88, 104, 27, 109, 76, 24, 114], ⟨367, true, (13737/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [12, 26, 11, 22, 76, 68, 20], ⟨378, true, (20113/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, false⟩, [89, 68, 108, 38, 109, 37], ⟨569, true, (158497/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,5, false⟩, [90, 66, 12, 24, 73, 102], ⟨57, false, (247187/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [91, 67, 13, 25, 42, 117], ⟨457, true, (183979/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [92, 68, 14, 26, 92], ⟨178, false, (351909/1000000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,2, false⟩, [7, 14, 112, 16, 85, 13, 61], ⟨26, true, (37933/200000)⟩⟩]
def state28 : List Endpoint := [⟨26, true, (37933/200000)⟩, ⟨178, false, (351909/1000000)⟩, ⟨457, true, (183979/1000000)⟩, ⟨57, false, (247187/1000000)⟩, ⟨569, true, (158497/1000000)⟩, ⟨378, true, (20113/125000)⟩, ⟨367, true, (13737/100000)⟩, ⟨789, false, (62413/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨26, true, (37933/200000)⟩, ⟨178, false, (351909/1000000)⟩, ⟨457, true, (183979/1000000)⟩, ⟨57, false, (247187/1000000)⟩, ⟨569, true, (158497/1000000)⟩, ⟨378, true, (20113/125000)⟩, ⟨367, true, (13737/100000)⟩, ⟨789, false, (62413/200000)⟩, ⟨578, false, (254399/500000)⟩, ⟨457, false, (181003/500000)⟩, ⟨347, false, (469251/1000000)⟩, ⟨78, true, (53283/200000)⟩, ⟨67, true, (144031/1000000)⟩, ⟨37, true, (114701/500000)⟩, ⟨27, true, (38419/200000)⟩, ⟨678, true, (21827/200000)⟩, ⟨578, true, (366231/1000000)⟩, ⟨567, true, (145057/1000000)⟩, ⟨456, true, (52583/500000)⟩, ⟨679, true, (105347/1000000)⟩, ⟨269, true, (11681/31250)⟩, ⟨267, true, (39219/250000)⟩, ⟨479, true, (81109/500000)⟩, ⟨17, true, (4871/50000)⟩, ⟨368, true, (15181/125000)⟩, ⟨179, true, (26661/200000)⟩, ⟨157, true, (118707/1000000)⟩, ⟨137, false, (364193/1000000)⟩, ⟨47, false, (295753/1000000)⟩, ⟨167, true, (26379/250000)⟩, ⟨469, true, (147763/1000000)⟩, ⟨345, false, (20853/40000)⟩, ⟨134, false, (609747/1000000)⟩, ⟨13, true, (110119/1000000)⟩, ⟨236, true, (37531/250000)⟩, ⟨123, true, (62513/500000)⟩, ⟨139, true, (194217/500000)⟩, ⟨135, true, (19147/40000)⟩, ⟨258, true, (205239/500000)⟩, ⟨239, true, (384089/1000000)⟩, ⟨35, true, (61773/125000)⟩, ⟨789, true, (80047/500000)⟩, ⟨235, true, (210449/1000000)⟩, ⟨369, true, (6111/31250)⟩, ⟨47, true, (2224/15625)⟩, ⟨146, true, (49877/500000)⟩, ⟨237, true, (198089/1000000)⟩, ⟨357, true, (95823/500000)⟩, ⟨79, true, (109763/1000000)⟩, ⟨178, true, (188197/1000000)⟩, ⟨137, true, (85701/500000)⟩, ⟨127, true, (159217/1000000)⟩, ⟨138, true, (141633/1000000)⟩, ⟨38, true, (121133/1000000)⟩, ⟨15, true, (110119/1000000)⟩, ⟨35, false, (53873/62500)⟩, ⟨248, true, (25581/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 46, 48, 49, 51, 53, 57, 58, 59, 60, 61, 64, 67, 69, 70, 71, 72, 74, 75, 77, 80, 81, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [8, 15, 79, 17, 40, 13, 53], ⟨36, true, (11047/50000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,5, false⟩, [9, 16, 80, 18, 4, 73], ⟨56, false, (71589/125000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [10, 17, 81, 19, 83, 51], ⟨168, true, (183259/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 3,1, true⟩, [62, 80, 7, 82, 40, 55, 39], ⟨136, true, (110913/500000)⟩⟩, ⟨.polynomial 68, [4, 105, 100], ⟨24, true, (75133/200000)⟩⟩, ⟨.polynomial 69, [19, 105, 99], ⟨25, true, (75619/200000)⟩⟩, ⟨.polynomial 70, [5, 107, 96], ⟨34, true, (20347/50000)⟩⟩, ⟨.polynomial 71, [20, 107, 54], ⟨35, true, (8032/15625)⟩⟩]
def state29 : List Endpoint := [⟨35, true, (8032/15625)⟩, ⟨34, true, (20347/50000)⟩, ⟨25, true, (75619/200000)⟩, ⟨24, true, (75133/200000)⟩, ⟨136, true, (110913/500000)⟩, ⟨168, true, (183259/1000000)⟩, ⟨56, false, (71589/125000)⟩, ⟨36, true, (11047/50000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 73, [52, 56, 30], ⟨49, true, (414317/1000000)⟩⟩, ⟨.polynomial 113, [109, 20, 25], ⟨58, true, (362823/500000)⟩⟩, ⟨.polynomial 113, [82, 110, 26], ⟨78, false, (208009/500000)⟩⟩, ⟨.polynomial 75, [107, 32, 94], ⟨247, true, (85719/250000)⟩⟩, ⟨.polynomial 76, [106, 63, 38], ⟨125, true, (92731/250000)⟩⟩, ⟨.polynomial 114, [103, 101, 31], ⟨345, true, (145583/500000)⟩⟩, ⟨.polynomial 77, [104, 20, 97], ⟨347, true, (32337/100000)⟩⟩, ⟨.polynomial 78, [105, 58, 45], ⟨349, true, (87263/200000)⟩⟩]
def state30 : List Endpoint := [⟨349, true, (87263/200000)⟩, ⟨347, true, (32337/100000)⟩, ⟨345, true, (145583/500000)⟩, ⟨125, true, (92731/250000)⟩, ⟨247, true, (85719/250000)⟩, ⟨78, false, (208009/500000)⟩, ⟨58, true, (362823/500000)⟩, ⟨49, true, (414317/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 79, [63, 66, 42], ⟨135, true, (96351/200000)⟩⟩, ⟨.polynomial 80, [105, 41, 96], ⟨358, true, (38431/125000)⟩⟩, ⟨.polynomial 81, [20, 102, 44], ⟨145, true, (197843/500000)⟩⟩, ⟨.polynomial 82, [64, 101, 16], ⟨148, true, (376013/1000000)⟩⟩, ⟨.polynomial 0, [104, 42, 45], ⟨149, true, (388523/1000000)⟩⟩, ⟨.polynomial 83, [104, 103, 36], ⟨478, true, (59027/200000)⟩⟩, ⟨.polynomial 85, [48, 39, 51], ⟨156, true, (1154/3125)⟩⟩, ⟨.polynomial 1, [83, 0, 102], ⟨168, false, (374567/1000000)⟩⟩]
def state31 : List Endpoint := [⟨168, false, (374567/1000000)⟩, ⟨156, true, (1154/3125)⟩, ⟨478, true, (59027/200000)⟩, ⟨149, true, (388523/1000000)⟩, ⟨148, true, (376013/1000000)⟩, ⟨145, true, (197843/500000)⟩, ⟨358, true, (38431/125000)⟩, ⟨135, true, (96351/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 86, [103, 28, 101], ⟨589, true, (344497/1000000)⟩⟩, ⟨.polynomial 87, [54, 50, 44], ⟨169, true, (43021/125000)⟩⟩, ⟨.polynomial 88, [75, 51, 67], ⟨189, true, (120399/250000)⟩⟩, ⟨.polynomial 3, [130, 17, 21, 80, 82], ⟨28, true, (5257/40000)⟩⟩, ⟨.polynomial 6, [126, 123, 67, 84, 94], ⟨234, true, (130257/1000000)⟩⟩, ⟨.polynomial 8, [130, 124, 20, 125, 105], ⟨469, true, (149381/1000000)⟩⟩, ⟨.polynomial 115, [58, 62, 23, 114, 15], ⟨14, false, (220319/500000)⟩⟩, ⟨.polynomial 116, [2, 9, 19, 120, 41], ⟨248, true, (74939/500000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (74939/500000)⟩, ⟨14, false, (220319/500000)⟩, ⟨469, true, (149381/1000000)⟩, ⟨234, true, (130257/1000000)⟩, ⟨28, true, (5257/40000)⟩, ⟨189, true, (120399/250000)⟩, ⟨169, true, (43021/125000)⟩, ⟨589, true, (344497/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 117, [18, 77, 122, 13, 64], ⟨456, true, (21597/200000)⟩⟩, ⟨.polynomial 90, [105, 90, 87, 15, 114], ⟨35, false, (215129/250000)⟩⟩, ⟨.polynomial 12, [88, 50, 134, 115, 106], ⟨157, true, (59909/500000)⟩⟩, ⟨.polynomial 13, [137, 14, 134, 132, 4], ⟨129, true, (171971/1000000)⟩⟩, ⟨.polynomial 118, [69, 120, 59, 127, 63], ⟨14, true, (142149/1000000)⟩⟩, ⟨.polynomial 91, [70, 118, 91, 89, 94], ⟨18, true, (127627/1000000)⟩⟩, ⟨.polynomial 14, [0, 118, 137, 119, 96], ⟨15, true, (110741/1000000)⟩⟩, ⟨.polynomial 92, [74, 120, 26, 91, 96], ⟨128, true, (24151/125000)⟩⟩]
def state33 : List Endpoint := [⟨128, true, (24151/125000)⟩, ⟨15, true, (110741/1000000)⟩, ⟨18, true, (127627/1000000)⟩, ⟨14, true, (142149/1000000)⟩, ⟨129, true, (171971/1000000)⟩, ⟨157, true, (59909/500000)⟩, ⟨35, false, (215129/250000)⟩, ⟨456, true, (21597/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨128, true, (24151/125000)⟩, ⟨15, true, (110741/1000000)⟩, ⟨18, true, (127627/1000000)⟩, ⟨14, true, (142149/1000000)⟩, ⟨129, true, (171971/1000000)⟩, ⟨157, true, (59909/500000)⟩, ⟨35, false, (215129/250000)⟩, ⟨456, true, (21597/200000)⟩, ⟨248, true, (74939/500000)⟩, ⟨469, true, (149381/1000000)⟩, ⟨234, true, (130257/1000000)⟩, ⟨28, true, (5257/40000)⟩, ⟨189, true, (120399/250000)⟩, ⟨169, true, (43021/125000)⟩, ⟨589, true, (344497/1000000)⟩, ⟨168, false, (374567/1000000)⟩, ⟨156, true, (1154/3125)⟩, ⟨478, true, (59027/200000)⟩, ⟨148, true, (376013/1000000)⟩, ⟨145, true, (197843/500000)⟩, ⟨358, true, (38431/125000)⟩, ⟨135, true, (96351/200000)⟩, ⟨349, true, (87263/200000)⟩, ⟨347, true, (32337/100000)⟩, ⟨345, true, (145583/500000)⟩, ⟨247, true, (85719/250000)⟩, ⟨78, false, (208009/500000)⟩, ⟨58, true, (362823/500000)⟩, ⟨35, true, (8032/15625)⟩, ⟨34, true, (20347/50000)⟩, ⟨25, true, (75619/200000)⟩, ⟨24, true, (75133/200000)⟩, ⟨136, true, (110913/500000)⟩, ⟨56, false, (71589/125000)⟩, ⟨178, false, (351909/1000000)⟩, ⟨378, true, (20113/125000)⟩, ⟨789, false, (62413/200000)⟩, ⟨578, false, (254399/500000)⟩, ⟨457, false, (181003/500000)⟩, ⟨78, true, (53283/200000)⟩, ⟨67, true, (144031/1000000)⟩, ⟨37, true, (114701/500000)⟩, ⟨27, true, (38419/200000)⟩, ⟨678, true, (21827/200000)⟩, ⟨578, true, (366231/1000000)⟩, ⟨269, true, (11681/31250)⟩, ⟨17, true, (4871/50000)⟩, ⟨368, true, (15181/125000)⟩, ⟨179, true, (26661/200000)⟩, ⟨47, false, (295753/1000000)⟩, ⟨167, true, (26379/250000)⟩, ⟨345, false, (20853/40000)⟩, ⟨134, false, (609747/1000000)⟩, ⟨236, true, (37531/250000)⟩, ⟨258, true, (205239/500000)⟩, ⟨239, true, (384089/1000000)⟩, ⟨235, true, (210449/1000000)⟩, ⟨146, true, (49877/500000)⟩, ⟨237, true, (198089/1000000)⟩, ⟨135, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 38, 41, 45, 47, 48, 49, 51, 52, 53, 54, 55, 56, 60, 63, 64, 65, 68, 69, 71, 72, 74, 78, 79, 82, 85, 86, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 15, [86, 83, 18, 5, 65], ⟨178, true, (191027/1000000)⟩⟩, ⟨.polynomial 16, [17, 80, 82, 14, 16], ⟨569, true, (177139/1000000)⟩⟩, ⟨.polynomial 119, [44, 88, 48, 27, 51], ⟨127, true, (86673/500000)⟩⟩, ⟨.polynomial 120, [44, 89, 49, 26, 52], ⟨137, true, (44663/250000)⟩⟩, ⟨.polynomial 121, [106, 3, 50, 48, 30], ⟨157, true, (8029/62500)⟩⟩, ⟨.polynomial 17, [91, 49, 22, 0, 39], ⟨457, true, (204523/1000000)⟩⟩, ⟨.polynomial 17, [92, 50, 23, 1, 44], ⟨178, true, (198819/1000000)⟩⟩, ⟨.polynomial 18, [18, 27, 34, 107, 77], ⟨38, true, (25831/200000)⟩⟩]
def state34 : List Endpoint := [⟨38, true, (25831/200000)⟩, ⟨178, true, (198819/1000000)⟩, ⟨457, true, (204523/1000000)⟩, ⟨157, true, (8029/62500)⟩, ⟨137, true, (44663/250000)⟩, ⟨127, true, (86673/500000)⟩, ⟨569, true, (177139/1000000)⟩, ⟨178, true, (191027/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 122, [35, 51, 47, 89, 45], ⟨68, true, (25543/125000)⟩⟩, ⟨.polynomial 20, [109, 92, 9, 29, 79], ⟨138, true, (14837/100000)⟩⟩, ⟨.polynomial 94, [93, 53, 91, 3, 47], ⟨168, true, (463/2500)⟩⟩, ⟨.polynomial 95, [23, 113, 25, 57, 93, 50, 73], ⟨79, true, (123231/1000000)⟩⟩, ⟨.polynomial 96, [95, 70, 2, 108, 32, 9, 71], ⟨278, true, (141863/500000)⟩⟩, ⟨.polynomial 123, [65, 81, 31, 68, 104, 17, 110], ⟨138, false, (535563/1000000)⟩⟩, ⟨.polynomial 28, [45, 104, 112, 42, 117, 70, 65], ⟨26, true, (196259/1000000)⟩⟩, ⟨.polynomial 29, [98, 104, 29, 11, 97, 50, 75], ⟨357, true, (204421/1000000)⟩⟩]
def state35 : List Endpoint := [⟨357, true, (204421/1000000)⟩, ⟨26, true, (196259/1000000)⟩, ⟨138, false, (535563/1000000)⟩, ⟨278, true, (141863/500000)⟩, ⟨79, true, (123231/1000000)⟩, ⟨168, true, (463/2500)⟩, ⟨138, true, (14837/100000)⟩, ⟨68, true, (25543/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 32, [118, 34, 60, 19, 43, 102, 81], ⟨78, true, (134661/500000)⟩⟩, ⟨.polynomial 97, [73, 74, 107, 116, 70, 36, 69], ⟨256, true, (49217/250000)⟩⟩, ⟨.polynomial 33, [107, 117, 112, 111, 73, 104, 82], ⟨237, true, (40093/200000)⟩⟩, ⟨.polynomial 35, [20, 103, 102, 122, 21, 26, 93], ⟨146, true, (50627/500000)⟩⟩, ⟨.polynomial 99, [43, 102, 109, 39, 42, 15, 79], ⟨479, true, (170489/1000000)⟩⟩, ⟨.polynomial 102, [24, 65, 107, 48, 67, 109, 83], ⟨47, true, (153677/1000000)⟩⟩, ⟨.polynomial 124, [51, 17, 46, 68, 50, 108, 98], ⟨137, true, (186157/1000000)⟩⟩, ⟨.polynomial 40, [44, 102, 13, 21, 43, 36, 85], ⟨369, true, (211387/1000000)⟩⟩]
def state36 : List Endpoint := [⟨369, true, (211387/1000000)⟩, ⟨137, true, (186157/1000000)⟩, ⟨47, true, (153677/1000000)⟩, ⟨479, true, (170489/1000000)⟩, ⟨146, true, (50627/500000)⟩, ⟨237, true, (40093/200000)⟩, ⟨256, true, (49217/250000)⟩, ⟨78, true, (134661/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨369, true, (211387/1000000)⟩, ⟨137, true, (186157/1000000)⟩, ⟨47, true, (153677/1000000)⟩, ⟨479, true, (170489/1000000)⟩, ⟨146, true, (50627/500000)⟩, ⟨237, true, (40093/200000)⟩, ⟨256, true, (49217/250000)⟩, ⟨78, true, (134661/500000)⟩, ⟨357, true, (204421/1000000)⟩, ⟨26, true, (196259/1000000)⟩, ⟨138, false, (535563/1000000)⟩, ⟨278, true, (141863/500000)⟩, ⟨79, true, (123231/1000000)⟩, ⟨168, true, (463/2500)⟩, ⟨138, true, (14837/100000)⟩, ⟨68, true, (25543/125000)⟩, ⟨38, true, (25831/200000)⟩, ⟨178, true, (198819/1000000)⟩, ⟨457, true, (204523/1000000)⟩, ⟨157, true, (8029/62500)⟩, ⟨127, true, (86673/500000)⟩, ⟨569, true, (177139/1000000)⟩, ⟨15, true, (110741/1000000)⟩, ⟨18, true, (127627/1000000)⟩, ⟨14, true, (142149/1000000)⟩, ⟨35, false, (215129/250000)⟩, ⟨456, true, (21597/200000)⟩, ⟨248, true, (74939/500000)⟩, ⟨469, true, (149381/1000000)⟩, ⟨234, true, (130257/1000000)⟩, ⟨589, true, (344497/1000000)⟩, ⟨156, true, (1154/3125)⟩, ⟨358, true, (38431/125000)⟩, ⟨347, true, (32337/100000)⟩, ⟨247, true, (85719/250000)⟩, ⟨34, true, (20347/50000)⟩, ⟨25, true, (75619/200000)⟩, ⟨136, true, (110913/500000)⟩, ⟨56, false, (71589/125000)⟩, ⟨789, false, (62413/200000)⟩, ⟨67, true, (144031/1000000)⟩, ⟨37, true, (114701/500000)⟩, ⟨578, true, (366231/1000000)⟩, ⟨269, true, (11681/31250)⟩, ⟨17, true, (4871/50000)⟩, ⟨368, true, (15181/125000)⟩, ⟨179, true, (26661/200000)⟩, ⟨167, true, (26379/250000)⟩, ⟨258, true, (205239/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 30, 31, 32, 33, 34, 38, 40, 44, 47, 49, 53, 54, 56, 57, 60, 64, 65, 68, 69, 70, 71, 72, 74, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 105, [32, 83, 48, 79, 89, 70, 39], ⟨235, true, (241667/1000000)⟩⟩, ⟨.polynomial 42, [74, 80, 15, 71, 33, 47, 50], ⟨789, true, (82749/500000)⟩⟩, ⟨.polynomial 44, [33, 0, 49, 32, 21, 71, 52], ⟨567, true, (19821/125000)⟩⟩, ⟨.polynomial 45, [12, 95, 90], ⟨24, true, (382259/1000000)⟩⟩, ⟨.polynomial 107, [45, 95, 12], ⟨35, true, (526823/1000000)⟩⟩, ⟨.polynomial 108, [7, 96, 23], ⟨45, true, (282/625)⟩⟩, ⟨.polynomial 48, [98, 21, 80], ⟨48, true, (48793/125000)⟩⟩, ⟨.polynomial 49, [9, 19, 10], ⟨49, true, (447397/1000000)⟩⟩]
def state37 : List Endpoint := [⟨49, true, (447397/1000000)⟩, ⟨48, true, (48793/125000)⟩, ⟨45, true, (282/625)⟩, ⟨35, true, (526823/1000000)⟩, ⟨24, true, (382259/1000000)⟩, ⟨567, true, (19821/125000)⟩, ⟨789, true, (82749/500000)⟩, ⟨235, true, (241667/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [99, 48, 5], ⟨56, true, (395599/1000000)⟩⟩, ⟨.polynomial 125, [100, 16, 51], ⟨58, true, (728553/1000000)⟩⟩, ⟨.polynomial 51, [15, 93, 89], ⟨239, true, (77293/200000)⟩⟩, ⟨.polynomial 109, [98, 17, 37], ⟨245, true, (397853/1000000)⟩⟩, ⟨.polynomial 53, [97, 32, 31], ⟨125, true, (39481/100000)⟩⟩, ⟨.polynomial 126, [24, 96, 11], ⟨289, true, (33889/62500)⟩⟩, ⟨.polynomial 127, [96, 94, 40], ⟨345, true, (58797/200000)⟩⟩, ⟨.polynomial 56, [23, 16, 34], ⟨135, true, (259521/500000)⟩⟩]
def state38 : List Endpoint := [⟨135, true, (259521/500000)⟩, ⟨345, true, (58797/200000)⟩, ⟨289, true, (33889/62500)⟩, ⟨125, true, (39481/100000)⟩, ⟨245, true, (397853/1000000)⟩, ⟨239, true, (77293/200000)⟩, ⟨58, true, (728553/1000000)⟩, ⟨56, true, (395599/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 58, [34, 92, 35], ⟨145, true, (425987/1000000)⟩⟩, ⟨.polynomial 58, [72, 93, 36], ⟨457, false, (352249/1000000)⟩⟩, ⟨.polynomial 60, [92, 46, 87], ⟨489, true, (335381/1000000)⟩⟩, ⟨.polynomial 61, [38, 16, 66], ⟨156, true, (98137/250000)⟩⟩, ⟨.polynomial 62, [91, 41, 89], ⟨589, true, (363139/1000000)⟩⟩, ⟨.polynomial 63, [38, 67, 19], ⟨189, true, (248811/500000)⟩⟩, ⟨.polynomial 128, [51], ⟨123, true, (130257/1000000)⟩⟩, ⟨.polynomial 65, [45], ⟨13, true, (110741/1000000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (110741/1000000)⟩, ⟨123, true, (130257/1000000)⟩, ⟨189, true, (248811/500000)⟩, ⟨589, true, (363139/1000000)⟩, ⟨156, true, (98137/250000)⟩, ⟨489, true, (335381/1000000)⟩, ⟨457, false, (352249/1000000)⟩, ⟨145, true, (425987/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 66, [7], ⟨134, false, (574013/1000000)⟩⟩, ⟨.polynomial 67, [10], ⟨135, false, (141203/200000)⟩⟩, ⟨.polynomial 67, [10], ⟨345, false, (240479/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [95, 114, 119, 36, 21, 15], ⟨456, true, (114437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [96, 115, 120, 37, 20, 114], ⟨469, true, (1923/12500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [96, 108, 41, 70, 19, 61, 8], ⟨578, true, (2959/8000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [95, 104, 45, 122, 74, 106, 47], ⟨167, true, (53519/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [69, 28, 71, 122, 47, 63, 76], ⟨378, true, (85179/500000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (85179/500000)⟩, ⟨167, true, (53519/500000)⟩, ⟨578, true, (2959/8000)⟩, ⟨469, true, (1923/12500)⟩, ⟨456, true, (114437/1000000)⟩, ⟨345, false, (240479/500000)⟩, ⟨135, false, (141203/200000)⟩, ⟨134, false, (574013/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,4, true⟩, [96, 2, 39, 123, 98, 25], ⟨47, false, (141809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,1, false⟩, [97, 3, 40, 124, 9, 7, 43], ⟨137, false, (342747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [98, 4, 41, 125, 124, 106, 12], ⟨179, true, (135993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [97, 7, 41, 122, 124, 116, 67], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [97, 7, 79, 123, 95, 90], ⟨169, false, (126561/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [98, 40, 120, 71, 130, 61, 127], ⟨17, true, (98237/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [11, 10, 118, 120, 14, 62, 60], ⟨16, true, (58407/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [12, 11, 119, 121, 16, 127, 26], ⟨126, true, (238653/1000000)⟩⟩]
def state41 : List Endpoint := [⟨126, true, (238653/1000000)⟩, ⟨16, true, (58407/500000)⟩, ⟨17, true, (98237/1000000)⟩, ⟨169, false, (126561/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨179, true, (135993/1000000)⟩, ⟨137, false, (342747/1000000)⟩, ⟨47, false, (141809/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨126, true, (238653/1000000)⟩, ⟨16, true, (58407/500000)⟩, ⟨17, true, (98237/1000000)⟩, ⟨169, false, (126561/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨179, true, (135993/1000000)⟩, ⟨137, false, (342747/1000000)⟩, ⟨47, false, (141809/500000)⟩, ⟨378, true, (85179/500000)⟩, ⟨167, true, (53519/500000)⟩, ⟨469, true, (1923/12500)⟩, ⟨456, true, (114437/1000000)⟩, ⟨345, false, (240479/500000)⟩, ⟨135, false, (141203/200000)⟩, ⟨134, false, (574013/1000000)⟩, ⟨13, true, (110741/1000000)⟩, ⟨123, true, (130257/1000000)⟩, ⟨589, true, (363139/1000000)⟩, ⟨156, true, (98137/250000)⟩, ⟨489, true, (335381/1000000)⟩, ⟨457, false, (352249/1000000)⟩, ⟨145, true, (425987/1000000)⟩, ⟨135, true, (259521/500000)⟩, ⟨345, true, (58797/200000)⟩, ⟨289, true, (33889/62500)⟩, ⟨125, true, (39481/100000)⟩, ⟨239, true, (77293/200000)⟩, ⟨58, true, (728553/1000000)⟩, ⟨56, true, (395599/1000000)⟩, ⟨48, true, (48793/125000)⟩, ⟨35, true, (526823/1000000)⟩, ⟨24, true, (382259/1000000)⟩, ⟨567, true, (19821/125000)⟩, ⟨789, true, (82749/500000)⟩, ⟨235, true, (241667/1000000)⟩, ⟨369, true, (211387/1000000)⟩, ⟨137, true, (186157/1000000)⟩, ⟨479, true, (170489/1000000)⟩, ⟨146, true, (50627/500000)⟩, ⟨237, true, (40093/200000)⟩, ⟨357, true, (204421/1000000)⟩, ⟨138, false, (535563/1000000)⟩, ⟨168, true, (463/2500)⟩, ⟨138, true, (14837/100000)⟩, ⟨38, true, (25831/200000)⟩, ⟨178, true, (198819/1000000)⟩, ⟨457, true, (204523/1000000)⟩, ⟨157, true, (8029/62500)⟩, ⟨15, true, (110741/1000000)⟩, ⟨18, true, (127627/1000000)⟩, ⟨35, false, (215129/250000)⟩, ⟨248, true, (74939/500000)⟩, ⟨358, true, (38431/125000)⟩, ⟨347, true, (32337/100000)⟩, ⟨247, true, (85719/250000)⟩, ⟨34, true, (20347/50000)⟩, ⟨25, true, (75619/200000)⟩, ⟨136, true, (110913/500000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (677081214597/1000000000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (105990202103/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 48, 50, 53, 54, 56, 57, 58, 59, 62, 63, 65, 67, 72, 73, 74, 75, 76, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [12, 11, 86, 88, 39, 54, 91], ⟨267, true, (83443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [13, 12, 87, 89, 27, 93, 91], ⟨269, true, (76963/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [14, 13, 88, 90, 87, 39, 78], ⟨679, true, (107983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [17, 41, 60, 91, 102, 34, 101], ⟨26, true, (204783/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [18, 42, 61, 92, 18], ⟨136, false, (379759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [19, 43, 62, 93, 28, 26], ⟨456, true, (967/8000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [70, 11, 91, 42, 58, 85, 23], ⟨578, true, (374573/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [71, 12, 92, 43, 11, 49, 82], ⟨678, true, (111123/1000000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (111123/1000000)⟩, ⟨578, true, (374573/1000000)⟩, ⟨456, true, (967/8000)⟩, ⟨136, false, (379759/1000000)⟩, ⟨26, true, (204783/1000000)⟩, ⟨679, true, (107983/1000000)⟩, ⟨269, true, (76963/200000)⟩, ⟨267, true, (83443/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [71, 55, 90, 54, 39, 64, 106], ⟨27, true, (12749/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 56, 91, 55, 64, 39, 24], ⟨37, true, (7641/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 57, 92, 56, 107, 38, 11], ⟨67, true, (150541/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [74, 58, 93, 57, 40, 38, 60], ⟨78, true, (56773/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [75, 59, 94, 58, 24, 26], ⟨347, false, (215199/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,5, true⟩, [76, 60, 95, 59, 36, 26], ⟨357, false, (91913/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [77, 61, 96, 60, 97, 76], ⟨479, false, (168587/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [78, 62, 97, 61, 99, 75], ⟨578, false, (61623/125000)⟩⟩]
def state43 : List Endpoint := [⟨578, false, (61623/125000)⟩, ⟨479, false, (168587/500000)⟩, ⟨357, false, (91913/250000)⟩, ⟨347, false, (215199/500000)⟩, ⟨78, true, (56773/200000)⟩, ⟨67, true, (150541/1000000)⟩, ⟨37, true, (7641/31250)⟩, ⟨27, true, (12749/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [79, 63, 98, 62, 35, 33, 74], ⟨789, false, (57937/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [78, 92, 27, 97, 70, 25, 102], ⟨367, true, (35471/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,8, true⟩, [78, 60, 95, 36, 83, 59], ⟨368, false, (2831/10000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, false⟩, [79, 61, 96, 37, 97, 36], ⟨569, true, (45169/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 4,5, false⟩, [80, 65, 13, 67, 41, 104], ⟨457, true, (51237/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [81, 66, 14, 68, 81], ⟨178, false, (33381/100000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [6, 14, 99, 54, 52, 12, 66], ⟨36, true, (120277/500000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [7, 15, 100, 55, 45, 59, 66], ⟨136, true, (239051/1000000)⟩⟩]
def state44 : List Endpoint := [⟨136, true, (239051/1000000)⟩, ⟨36, true, (120277/500000)⟩, ⟨178, false, (33381/100000)⟩, ⟨457, true, (51237/250000)⟩, ⟨569, true, (45169/250000)⟩, ⟨368, false, (2831/10000)⟩, ⟨367, true, (35471/250000)⟩, ⟨789, false, (57937/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [8, 16, 101, 56, 103, 69], ⟨168, true, (9697/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [84, 100, 5, 102, 59, 119, 51], ⟨236, true, (2402/15625)⟩⟩, ⟨.polynomial 68, [22, 123, 119], ⟨24, true, (390783/1000000)⟩⟩, ⟨.polynomial 69, [18, 123, 118], ⟨25, true, (12187/31250)⟩⟩, ⟨.polynomial 70, [5, 125, 116], ⟨34, true, (213277/500000)⟩⟩, ⟨.polynomial 71, [19, 125, 69], ⟨35, true, (541933/1000000)⟩⟩, ⟨.polynomial 113, [126, 18, 23], ⟨58, true, (375719/500000)⟩⟩, ⟨.polynomial 113, [103, 127, 24], ⟨78, false, (101919/250000)⟩⟩]
def state45 : List Endpoint := [⟨78, false, (101919/250000)⟩, ⟨58, true, (375719/500000)⟩, ⟨35, true, (541933/1000000)⟩, ⟨34, true, (213277/500000)⟩, ⟨25, true, (12187/31250)⟩, ⟨24, true, (390783/1000000)⟩, ⟨236, true, (2402/15625)⟩, ⟨168, true, (9697/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨78, false, (101919/250000)⟩, ⟨58, true, (375719/500000)⟩, ⟨35, true, (541933/1000000)⟩, ⟨34, true, (213277/500000)⟩, ⟨25, true, (12187/31250)⟩, ⟨24, true, (390783/1000000)⟩, ⟨236, true, (2402/15625)⟩, ⟨168, true, (9697/50000)⟩, ⟨136, true, (239051/1000000)⟩, ⟨36, true, (120277/500000)⟩, ⟨178, false, (33381/100000)⟩, ⟨457, true, (51237/250000)⟩, ⟨569, true, (45169/250000)⟩, ⟨368, false, (2831/10000)⟩, ⟨367, true, (35471/250000)⟩, ⟨789, false, (57937/200000)⟩, ⟨578, false, (61623/125000)⟩, ⟨479, false, (168587/500000)⟩, ⟨357, false, (91913/250000)⟩, ⟨347, false, (215199/500000)⟩, ⟨78, true, (56773/200000)⟩, ⟨67, true, (150541/1000000)⟩, ⟨37, true, (7641/31250)⟩, ⟨27, true, (12749/62500)⟩, ⟨678, true, (111123/1000000)⟩, ⟨578, true, (374573/1000000)⟩, ⟨456, true, (967/8000)⟩, ⟨136, false, (379759/1000000)⟩, ⟨679, true, (107983/1000000)⟩, ⟨269, true, (76963/200000)⟩, ⟨267, true, (83443/500000)⟩, ⟨126, true, (238653/1000000)⟩, ⟨17, true, (98237/1000000)⟩, ⟨169, false, (126561/250000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨179, true, (135993/1000000)⟩, ⟨137, false, (342747/1000000)⟩, ⟨47, false, (141809/500000)⟩, ⟨378, true, (85179/500000)⟩, ⟨167, true, (53519/500000)⟩, ⟨469, true, (1923/12500)⟩, ⟨345, false, (240479/500000)⟩, ⟨135, false, (141203/200000)⟩, ⟨134, false, (574013/1000000)⟩, ⟨13, true, (110741/1000000)⟩, ⟨123, true, (130257/1000000)⟩, ⟨457, false, (352249/1000000)⟩, ⟨135, true, (259521/500000)⟩, ⟨289, true, (33889/62500)⟩, ⟨125, true, (39481/100000)⟩, ⟨239, true, (77293/200000)⟩, ⟨567, true, (19821/125000)⟩, ⟨789, true, (82749/500000)⟩, ⟨369, true, (211387/1000000)⟩, ⟨146, true, (50627/500000)⟩, ⟨138, true, (14837/100000)⟩, ⟨38, true, (25831/200000)⟩, ⟨178, true, (198819/1000000)⟩, ⟨157, true, (8029/62500)⟩, ⟨15, true, (110741/1000000)⟩, ⟨35, false, (215129/250000)⟩, ⟨248, true, (74939/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 52, 54, 56, 57, 58, 64, 65, 67, 70, 75, 76, 77, 79, 80, 82, 83, 90, 92, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 129, [89, 31, 54], ⟨124, true, (432907/1000000)⟩⟩, ⟨.polynomial 75, [90, 31, 80], ⟨247, true, (176443/500000)⟩⟩, ⟨.polynomial 114, [87, 85, 28], ⟨345, true, (491/1600)⟩⟩, ⟨.polynomial 130, [88, 11, 57], ⟨134, true, (86661/200000)⟩⟩, ⟨.polynomial 77, [89, 18, 83], ⟨347, true, (81971/250000)⟩⟩, ⟨.polynomial 78, [90, 58, 45], ⟨349, true, (458227/1000000)⟩⟩, ⟨.polynomial 80, [89, 40, 82], ⟨358, true, (307903/1000000)⟩⟩, ⟨.polynomial 81, [18, 87, 65], ⟨145, true, (106603/250000)⟩⟩]
def state46 : List Endpoint := [⟨145, true, (106603/250000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨349, true, (458227/1000000)⟩, ⟨347, true, (81971/250000)⟩, ⟨134, true, (86661/200000)⟩, ⟨345, true, (491/1600)⟩, ⟨247, true, (176443/500000)⟩, ⟨124, true, (432907/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 82, [62, 86, 15], ⟨148, true, (194097/500000)⟩⟩, ⟨.polynomial 83, [88, 87, 33], ⟨478, true, (297123/1000000)⟩⟩, ⟨.polynomial 85, [68, 61, 49], ⟨156, true, (39407/100000)⟩⟩, ⟨.polynomial 1, [74, 0, 87], ⟨168, false, (349777/1000000)⟩⟩, ⟨.polynomial 2, [70, 37, 69], ⟨158, true, (21933/31250)⟩⟩, ⟨.polynomial 86, [89, 25, 88], ⟨589, true, (91669/250000)⟩⟩, ⟨.polynomial 87, [53, 49, 42], ⟨169, true, (175507/500000)⟩⟩, ⟨.polynomial 88, [72, 50, 67], ⟨189, true, (50031/100000)⟩⟩]
def state47 : List Endpoint := [⟨189, true, (50031/100000)⟩, ⟨169, true, (175507/500000)⟩, ⟨589, true, (91669/250000)⟩, ⟨158, true, (21933/31250)⟩, ⟨168, false, (349777/1000000)⟩, ⟨156, true, (39407/100000)⟩, ⟨478, true, (297123/1000000)⟩, ⟨148, true, (194097/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 3, [111, 17, 20, 72, 76], ⟨28, true, (4367/31250)⟩⟩, ⟨.polynomial 6, [107, 105, 67, 78, 83], ⟨234, true, (8771/62500)⟩⟩, ⟨.polynomial 131, [63, 101, 24, 65, 45], ⟨235, true, (242009/1000000)⟩⟩, ⟨.polynomial 116, [1, 9, 17, 103, 38], ⟨248, true, (173131/1000000)⟩⟩, ⟨.polynomial 117, [17, 74, 105, 12, 63], ⟨456, true, (123217/1000000)⟩⟩, ⟨.polynomial 90, [93, 63, 80, 14, 8], ⟨35, false, (831853/1000000)⟩⟩, ⟨.polynomial 132, [81, 8, 23, 99, 85], ⟨59, true, (132031/1000000)⟩⟩, ⟨.polynomial 118, [67, 103, 55, 19, 59], ⟨14, true, (482/3125)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (482/3125)⟩, ⟨59, true, (132031/1000000)⟩, ⟨35, false, (831853/1000000)⟩, ⟨456, true, (123217/1000000)⟩, ⟨248, true, (173131/1000000)⟩, ⟨235, true, (242009/1000000)⟩, ⟨234, true, (8771/62500)⟩, ⟨28, true, (4367/31250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 91, [68, 11, 83, 79, 66], ⟨18, true, (133361/1000000)⟩⟩, ⟨.polynomial 14, [0, 102, 116, 12, 87], ⟨15, true, (28143/250000)⟩⟩, ⟨.polynomial 92, [71, 13, 75, 81, 68], ⟨128, true, (212459/1000000)⟩⟩, ⟨.polynomial 15, [107, 14, 18, 85, 92], ⟨178, true, (40139/200000)⟩⟩, ⟨.polynomial 16, [17, 103, 104, 13, 16], ⟨569, true, (39621/200000)⟩⟩, ⟨.polynomial 119, [52, 109, 61, 27, 66], ⟨127, true, (47279/250000)⟩⟩, ⟨.polynomial 120, [52, 110, 62, 25, 66], ⟨47, true, (80161/500000)⟩⟩, ⟨.polynomial 120, [53, 111, 63, 26, 68], ⟨137, true, (96873/500000)⟩⟩]
def state49 : List Endpoint := [⟨137, true, (96873/500000)⟩, ⟨47, true, (80161/500000)⟩, ⟨127, true, (47279/250000)⟩, ⟨569, true, (39621/200000)⟩, ⟨178, true, (40139/200000)⟩, ⟨128, true, (212459/1000000)⟩, ⟨15, true, (28143/250000)⟩, ⟨18, true, (133361/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 133, [1, 57, 124, 22, 32], ⟨457, true, (53771/250000)⟩⟩, ⟨.polynomial 134, [65, 23, 53, 113, 43], ⟨47, true, (6661/40000)⟩⟩, ⟨.polynomial 121, [126, 6, 66, 59, 34], ⟨157, true, (136043/1000000)⟩⟩, ⟨.polynomial 135, [53, 52, 117, 2, 30], ⟨579, false, (317063/1000000)⟩⟩, ⟨.polynomial 17, [116, 61, 26, 1, 46], ⟨457, true, (225447/1000000)⟩⟩, ⟨.polynomial 17, [117, 62, 27, 2, 83], ⟨178, true, (106823/500000)⟩⟩, ⟨.polynomial 136, [3, 62, 63, 77, 48], ⟨567, true, (41349/250000)⟩⟩, ⟨.polynomial 18, [22, 32, 40, 129, 107], ⟨38, true, (33791/250000)⟩⟩]
def state50 : List Endpoint := [⟨38, true, (33791/250000)⟩, ⟨567, true, (41349/250000)⟩, ⟨178, true, (106823/500000)⟩, ⟨457, true, (225447/1000000)⟩, ⟨579, false, (317063/1000000)⟩, ⟨157, true, (136043/1000000)⟩, ⟨47, true, (6661/40000)⟩, ⟨457, true, (53771/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨38, true, (33791/250000)⟩, ⟨567, true, (41349/250000)⟩, ⟨178, true, (106823/500000)⟩, ⟨457, true, (225447/1000000)⟩, ⟨579, false, (317063/1000000)⟩, ⟨157, true, (136043/1000000)⟩, ⟨47, true, (6661/40000)⟩, ⟨137, true, (96873/500000)⟩, ⟨127, true, (47279/250000)⟩, ⟨569, true, (39621/200000)⟩, ⟨128, true, (212459/1000000)⟩, ⟨15, true, (28143/250000)⟩, ⟨18, true, (133361/1000000)⟩, ⟨14, true, (482/3125)⟩, ⟨59, true, (132031/1000000)⟩, ⟨35, false, (831853/1000000)⟩, ⟨456, true, (123217/1000000)⟩, ⟨248, true, (173131/1000000)⟩, ⟨235, true, (242009/1000000)⟩, ⟨189, true, (50031/100000)⟩, ⟨169, true, (175507/500000)⟩, ⟨589, true, (91669/250000)⟩, ⟨158, true, (21933/31250)⟩, ⟨168, false, (349777/1000000)⟩, ⟨156, true, (39407/100000)⟩, ⟨478, true, (297123/1000000)⟩, ⟨148, true, (194097/500000)⟩, ⟨145, true, (106603/250000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨349, true, (458227/1000000)⟩, ⟨347, true, (81971/250000)⟩, ⟨134, true, (86661/200000)⟩, ⟨345, true, (491/1600)⟩, ⟨247, true, (176443/500000)⟩, ⟨124, true, (432907/1000000)⟩, ⟨58, true, (375719/500000)⟩, ⟨35, true, (541933/1000000)⟩, ⟨34, true, (213277/500000)⟩, ⟨25, true, (12187/31250)⟩, ⟨24, true, (390783/1000000)⟩, ⟨236, true, (2402/15625)⟩, ⟨136, true, (239051/1000000)⟩, ⟨36, true, (120277/500000)⟩, ⟨368, false, (2831/10000)⟩, ⟨789, false, (57937/200000)⟩, ⟨578, false, (61623/125000)⟩, ⟨347, false, (215199/500000)⟩, ⟨78, true, (56773/200000)⟩, ⟨67, true, (150541/1000000)⟩, ⟨37, true, (7641/31250)⟩, ⟨678, true, (111123/1000000)⟩, ⟨578, true, (374573/1000000)⟩, ⟨269, true, (76963/200000)⟩, ⟨126, true, (238653/1000000)⟩, ⟨17, true, (98237/1000000)⟩, ⟨169, false, (126561/250000)⟩, ⟨179, true, (135993/1000000)⟩, ⟨378, true, (85179/500000)⟩, ⟨167, true, (53519/500000)⟩, ⟨345, false, (240479/500000)⟩, ⟨135, false, (141203/200000)⟩, ⟨134, false, (574013/1000000)⟩, ⟨13, true, (110741/1000000)⟩, ⟨135, true, (259521/500000)⟩, ⟨289, true, (33889/62500)⟩, ⟨239, true, (77293/200000)⟩, ⟨146, true, (50627/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 53, 55, 56, 59, 60, 61, 62, 64, 65, 69, 71, 72, 73, 75, 78, 79, 81, 82, 83, 84, 87, 88, 90, 94, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 122, [35, 50, 47, 81, 45], ⟨68, true, (222931/1000000)⟩⟩, ⟨.polynomial 20, [96, 23, 11, 29, 74], ⟨138, true, (78223/500000)⟩⟩, ⟨.polynomial 94, [24, 52, 83, 4, 47], ⟨168, true, (49627/250000)⟩⟩, ⟨.polynomial 95, [22, 100, 24, 57, 85, 50, 71], ⟨79, true, (13019/100000)⟩⟩, ⟨.polynomial 137, [64, 80, 2, 18, 32, 100, 26], ⟨39, false, (810207/1000000)⟩⟩, ⟨.polynomial 28, [44, 93, 99, 41, 103, 23, 64], ⟨26, true, (227149/1000000)⟩⟩, ⟨.polynomial 29, [28, 93, 27, 13, 88, 63, 73], ⟨357, true, (110259/500000)⟩⟩, ⟨.polynomial 32, [104, 33, 58, 20, 42, 92, 77], ⟨78, true, (142719/500000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (142719/500000)⟩, ⟨357, true, (110259/500000)⟩, ⟨26, true, (227149/1000000)⟩, ⟨39, false, (810207/1000000)⟩, ⟨79, true, (13019/100000)⟩, ⟨168, true, (49627/250000)⟩, ⟨138, true, (78223/500000)⟩, ⟨68, true, (222931/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 97, [26, 74, 96, 42, 48, 35, 69], ⟨256, true, (113513/500000)⟩⟩, ⟨.polynomial 33, [96, 43, 100, 40, 74, 94, 78], ⟨237, true, (203061/1000000)⟩⟩, ⟨.polynomial 35, [21, 93, 32, 108, 22, 26, 87], ⟨146, true, (3291/31250)⟩⟩, ⟨.polynomial 138, [29, 36, 39, 44, 106, 14, 57], ⟨258, true, (93647/200000)⟩⟩, ⟨.polynomial 99, [42, 94, 99, 39, 41, 17, 72], ⟨479, true, (23457/125000)⟩⟩, ⟨.polynomial 139, [74, 90, 26, 41, 75, 99, 35], ⟨34, false, (158371/250000)⟩⟩, ⟨.polynomial 124, [51, 19, 46, 68, 50, 99, 92], ⟨137, true, (100417/500000)⟩⟩, ⟨.polynomial 140, [51, 65, 43, 63, 15, 16, 92], ⟨367, true, (29461/200000)⟩⟩]
def state52 : List Endpoint := [⟨367, true, (29461/200000)⟩, ⟨137, true, (100417/500000)⟩, ⟨34, false, (158371/250000)⟩, ⟨479, true, (23457/125000)⟩, ⟨258, true, (93647/200000)⟩, ⟨146, true, (3291/31250)⟩, ⟨237, true, (203061/1000000)⟩, ⟨256, true, (113513/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 141, [21, 96, 72, 97, 98, 66, 39], ⟨579, true, (163/1600)⟩⟩, ⟨.polynomial 40, [80, 97, 15, 26, 45, 37, 85], ⟨369, true, (111933/500000)⟩⟩, ⟨.polynomial 142, [107, 109, 35, 105, 113, 5, 62], ⟨234, true, (145683/1000000)⟩⟩, ⟨.polynomial 105, [47, 110, 7, 106, 114, 2, 63], ⟨235, true, (451/1600)⟩⟩, ⟨.polynomial 42, [42, 107, 18, 3, 48, 76, 80], ⟨789, true, (34867/200000)⟩⟩, ⟨.polynomial 143, [74, 0, 79, 85, 29, 101, 88], ⟨267, true, (169901/1000000)⟩⟩, ⟨.polynomial 44, [46, 1, 80, 43, 27, 102, 89], ⟨567, true, (174783/1000000)⟩⟩, ⟨.polynomial 45, [17, 121, 117], ⟨24, true, (413149/1000000)⟩⟩]
def state53 : List Endpoint := [⟨24, true, (413149/1000000)⟩, ⟨567, true, (174783/1000000)⟩, ⟨267, true, (169901/1000000)⟩, ⟨789, true, (34867/200000)⟩, ⟨235, true, (451/1600)⟩, ⟨234, true, (145683/1000000)⟩, ⟨369, true, (111933/500000)⟩, ⟨579, true, (163/1600)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨24, true, (413149/1000000)⟩, ⟨567, true, (174783/1000000)⟩, ⟨267, true, (169901/1000000)⟩, ⟨789, true, (34867/200000)⟩, ⟨235, true, (451/1600)⟩, ⟨234, true, (145683/1000000)⟩, ⟨369, true, (111933/500000)⟩, ⟨579, true, (163/1600)⟩, ⟨367, true, (29461/200000)⟩, ⟨137, true, (100417/500000)⟩, ⟨34, false, (158371/250000)⟩, ⟨479, true, (23457/125000)⟩, ⟨146, true, (3291/31250)⟩, ⟨237, true, (203061/1000000)⟩, ⟨256, true, (113513/500000)⟩, ⟨78, true, (142719/500000)⟩, ⟨357, true, (110259/500000)⟩, ⟨26, true, (227149/1000000)⟩, ⟨39, false, (810207/1000000)⟩, ⟨79, true, (13019/100000)⟩, ⟨168, true, (49627/250000)⟩, ⟨138, true, (78223/500000)⟩, ⟨68, true, (222931/1000000)⟩, ⟨38, true, (33791/250000)⟩, ⟨178, true, (106823/500000)⟩, ⟨457, true, (225447/1000000)⟩, ⟨579, false, (317063/1000000)⟩, ⟨157, true, (136043/1000000)⟩, ⟨47, true, (6661/40000)⟩, ⟨127, true, (47279/250000)⟩, ⟨569, true, (39621/200000)⟩, ⟨15, true, (28143/250000)⟩, ⟨18, true, (133361/1000000)⟩, ⟨14, true, (482/3125)⟩, ⟨35, false, (831853/1000000)⟩, ⟨456, true, (123217/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨34, true, (213277/500000)⟩, ⟨25, true, (12187/31250)⟩, ⟨136, true, (239051/1000000)⟩, ⟨36, true, (120277/500000)⟩, ⟨368, false, (2831/10000)⟩, ⟨347, false, (215199/500000)⟩, ⟨67, true, (150541/1000000)⟩, ⟨37, true, (7641/31250)⟩, ⟨578, true, (374573/1000000)⟩, ⟨269, true, (76963/200000)⟩, ⟨17, true, (98237/1000000)⟩, ⟨169, false, (126561/250000)⟩, ⟨179, true, (135993/1000000)⟩, ⟨167, true, (53519/500000)⟩, ⟨134, false, (574013/1000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 39, 40, 52, 61, 62, 65, 66, 67, 70, 72, 73, 75, 76, 78, 79, 80, 82, 85, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 107, [44, 79, 16], ⟨35, true, (55803/100000)⟩⟩, ⟨.polynomial 108, [29, 80, 26], ⟨45, true, (121243/250000)⟩⟩, ⟨.polynomial 48, [82, 24, 67], ⟨48, true, (408931/1000000)⟩⟩, ⟨.polynomial 49, [31, 22, 14], ⟨49, true, (484371/1000000)⟩⟩, ⟨.polynomial 50, [83, 47, 5], ⟨56, true, (104581/250000)⟩⟩, ⟨.polynomial 125, [84, 20, 50], ⟨58, true, (753011/1000000)⟩⟩, ⟨.polynomial 51, [19, 79, 75], ⟨239, true, (389061/1000000)⟩⟩, ⟨.polynomial 109, [83, 21, 42], ⟨245, true, (443243/1000000)⟩⟩]
def state54 : List Endpoint := [⟨245, true, (443243/1000000)⟩, ⟨239, true, (389061/1000000)⟩, ⟨58, true, (753011/1000000)⟩, ⟨56, true, (104581/250000)⟩, ⟨49, true, (484371/1000000)⟩, ⟨48, true, (408931/1000000)⟩, ⟨45, true, (121243/250000)⟩, ⟨35, true, (55803/100000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [84, 10, 74], ⟨247, true, (355901/1000000)⟩⟩, ⟨.polynomial 53, [83, 38, 36], ⟨125, true, (418159/1000000)⟩⟩, ⟨.polynomial 127, [82, 80, 45], ⟨345, true, (309217/1000000)⟩⟩, ⟨.polynomial 144, [83, 50, 23], ⟨134, true, (437363/1000000)⟩⟩, ⟨.polynomial 144, [63, 84, 24], ⟨136, false, (375701/1000000)⟩⟩, ⟨.polynomial 56, [29, 22, 40], ⟨135, true, (111479/200000)⟩⟩, ⟨.polynomial 145, [1, 55, 34], ⟨138, false, (460293/1000000)⟩⟩, ⟨.polynomial 146, [2, 21, 63], ⟨139, false, (658079/1000000)⟩⟩]
def state55 : List Endpoint := [⟨139, false, (658079/1000000)⟩, ⟨138, false, (460293/1000000)⟩, ⟨135, true, (111479/200000)⟩, ⟨136, false, (375701/1000000)⟩, ⟨134, true, (437363/1000000)⟩, ⟨345, true, (309217/1000000)⟩, ⟨125, true, (418159/1000000)⟩, ⟨247, true, (355901/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [41, 83, 43], ⟨145, true, (45449/100000)⟩⟩, ⟨.polynomial 59, [29, 82, 37], ⟨148, true, (19841/50000)⟩⟩, ⟨.polynomial 61, [45, 19, 68], ⟨156, true, (52233/125000)⟩⟩, ⟨.polynomial 147, [46, 71, 43], ⟨578, false, (243579/500000)⟩⟩, ⟨.polynomial 147, [47, 65, 44], ⟨158, true, (362131/500000)⟩⟩, ⟨.polynomial 62, [84, 51, 83], ⟨589, true, (76821/200000)⟩⟩, ⟨.polynomial 148, [2, 48, 25], ⟨589, false, (314943/500000)⟩⟩, ⟨.polynomial 63, [47, 72, 26], ⟨189, true, (261987/500000)⟩⟩]
def state56 : List Endpoint := [⟨189, true, (261987/500000)⟩, ⟨589, false, (314943/500000)⟩, ⟨589, true, (76821/200000)⟩, ⟨158, true, (362131/500000)⟩, ⟨578, false, (243579/500000)⟩, ⟨156, true, (52233/125000)⟩, ⟨148, true, (19841/50000)⟩, ⟨145, true, (45449/100000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 149, [61, 66], ⟨37, true, (247093/1000000)⟩⟩, ⟨.polynomial 128, [30], ⟨123, true, (145683/1000000)⟩⟩, ⟨.polynomial 65, [57], ⟨13, true, (28143/250000)⟩⟩, ⟨.polynomial 66, [10], ⟨134, false, (54551/100000)⟩⟩, ⟨.polynomial 66, [16], ⟨145, false, (562637/1000000)⟩⟩, ⟨.polynomial 67, [18], ⟨135, false, (690783/1000000)⟩⟩, ⟨.polynomial 67, [16], ⟨345, false, (88521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,5, false⟩, [92, 107, 111, 48, 69, 89], ⟨256, false, (451437/1000000)⟩⟩]
def state57 : List Endpoint := [⟨256, false, (451437/1000000)⟩, ⟨345, false, (88521/200000)⟩, ⟨135, false, (690783/1000000)⟩, ⟨145, false, (562637/1000000)⟩, ⟨134, false, (54551/100000)⟩, ⟨13, true, (28143/250000)⟩, ⟨123, true, (145683/1000000)⟩, ⟨37, true, (247093/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [93, 108, 112, 49, 30, 24], ⟨456, true, (125107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [94, 109, 113, 50, 29, 108], ⟨469, true, (158823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [44, 106, 114, 74, 81, 43, 101], ⟨167, true, (109599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [53, 104, 54, 10, 29, 71, 13], ⟨578, true, (191117/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [96, 0, 51, 115, 96], ⟨78, false, (80003/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,1, false⟩, [97, 1, 52, 116, 10, 7, 22], ⟨137, false, (63091/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [98, 2, 53, 117, 116, 102, 14], ⟨179, true, (138793/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [97, 6, 53, 115, 116, 110, 75], ⟨368, true, (24393/200000)⟩⟩]
def state58 : List Endpoint := [⟨368, true, (24393/200000)⟩, ⟨179, true, (138793/1000000)⟩, ⟨137, false, (63091/200000)⟩, ⟨78, false, (80003/200000)⟩, ⟨578, true, (191117/500000)⟩, ⟨167, true, (109599/1000000)⟩, ⟨469, true, (158823/1000000)⟩, ⟨456, true, (125107/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨368, true, (24393/200000)⟩, ⟨179, true, (138793/1000000)⟩, ⟨137, false, (63091/200000)⟩, ⟨78, false, (80003/200000)⟩, ⟨167, true, (109599/1000000)⟩, ⟨469, true, (158823/1000000)⟩, ⟨456, true, (125107/1000000)⟩, ⟨256, false, (451437/1000000)⟩, ⟨345, false, (88521/200000)⟩, ⟨135, false, (690783/1000000)⟩, ⟨145, false, (562637/1000000)⟩, ⟨134, false, (54551/100000)⟩, ⟨13, true, (28143/250000)⟩, ⟨123, true, (145683/1000000)⟩, ⟨589, false, (314943/500000)⟩, ⟨589, true, (76821/200000)⟩, ⟨158, true, (362131/500000)⟩, ⟨156, true, (52233/125000)⟩, ⟨148, true, (19841/50000)⟩, ⟨139, false, (658079/1000000)⟩, ⟨135, true, (111479/200000)⟩, ⟨125, true, (418159/1000000)⟩, ⟨247, true, (355901/1000000)⟩, ⟨239, true, (389061/1000000)⟩, ⟨58, true, (753011/1000000)⟩, ⟨56, true, (104581/250000)⟩, ⟨48, true, (408931/1000000)⟩, ⟨35, true, (55803/100000)⟩, ⟨24, true, (413149/1000000)⟩, ⟨567, true, (174783/1000000)⟩, ⟨789, true, (34867/200000)⟩, ⟨235, true, (451/1600)⟩, ⟨369, true, (111933/500000)⟩, ⟨579, true, (163/1600)⟩, ⟨367, true, (29461/200000)⟩, ⟨137, true, (100417/500000)⟩, ⟨479, true, (23457/125000)⟩, ⟨146, true, (3291/31250)⟩, ⟨357, true, (110259/500000)⟩, ⟨79, true, (13019/100000)⟩, ⟨168, true, (49627/250000)⟩, ⟨138, true, (78223/500000)⟩, ⟨38, true, (33791/250000)⟩, ⟨457, true, (225447/1000000)⟩, ⟨157, true, (136043/1000000)⟩, ⟨15, true, (28143/250000)⟩, ⟨18, true, (133361/1000000)⟩, ⟨14, true, (482/3125)⟩, ⟨35, false, (831853/1000000)⟩, ⟨358, true, (307903/1000000)⟩, ⟨34, true, (213277/500000)⟩, ⟨25, true, (12187/31250)⟩, ⟨136, true, (239051/1000000)⟩, ⟨269, true, (76963/200000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 24, 26, 30, 31, 33, 34, 35, 37, 39, 40, 41, 43, 44, 46, 47, 48, 49, 51, 52, 56, 59, 60, 61, 63, 65, 67, 71, 72, 73, 74, 76, 77, 78, 79, 86, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [59, 5, 53, 74, 57, 55], ⟨169, false, (506039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [60, 37, 73, 23, 80, 48, 77], ⟨17, true, (49763/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [10, 8, 72, 73, 14, 49, 47], ⟨16, true, (121327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [11, 9, 73, 74, 72, 39, 36], ⟨679, true, (114753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [15, 41, 56, 75, 15], ⟨136, false, (173599/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [24, 6, 74, 40, 54, 21, 20], ⟨578, true, (194999/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [25, 7, 75, 41, 6, 46, 68], ⟨678, true, (114019/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [17, 51, 74, 50, 35, 58, 86], ⟨27, true, (219499/1000000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (219499/1000000)⟩, ⟨678, true, (114019/1000000)⟩, ⟨578, true, (194999/500000)⟩, ⟨136, false, (173599/500000)⟩, ⟨679, true, (114753/1000000)⟩, ⟨16, true, (121327/1000000)⟩, ⟨17, true, (49763/500000)⟩, ⟨169, false, (506039/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 52, 75, 51, 58, 35, 20], ⟨37, true, (131061/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [19, 53, 76, 52, 87, 34, 6], ⟨67, true, (39531/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 54, 77, 53, 36, 34, 56], ⟨78, true, (18901/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 55, 78, 54, 19, 22], ⟨347, false, (396599/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [22, 56, 79, 55, 22], ⟨457, false, (166797/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [23, 57, 80, 56, 81, 67], ⟨578, false, (47369/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [24, 58, 81, 57, 32, 30], ⟨178, true, (13479/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, false⟩, [69, 55, 78, 32, 79, 30], ⟨569, true, (202131/1000000)⟩⟩]
def state60 : List Endpoint := [⟨569, true, (202131/1000000)⟩, ⟨178, true, (13479/62500)⟩, ⟨578, false, (47369/100000)⟩, ⟨457, false, (166797/500000)⟩, ⟨347, false, (396599/1000000)⟩, ⟨78, true, (18901/62500)⟩, ⟨67, true, (39531/250000)⟩, ⟨37, true, (131061/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(5,7,8), 6, 0,3, false⟩, [2, 9, 79, 45, 43, 7, 58], ⟨36, true, (419/1600)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 0,7, false⟩, [3, 10, 80, 46, 94, 20], ⟨67, false, (20281/100000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 3,1, true⟩, [4, 11, 81, 47, 38, 53, 59], ⟨136, true, (26167/100000)⟩⟩, ⟨.barycentric ⟨(5,7,8), 6, 1,8, false⟩, [5, 12, 82, 48, 35, 4], ⟨168, true, (108337/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 6, 2,3, false⟩, [34, 82, 4, 83, 51, 95, 43], ⟨236, true, (82299/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [20, 17, 22, 25, 34, 0, 44], ⟨237, true, (101791/500000)⟩⟩, ⟨.polynomial 69, [14, 99, 95], ⟨25, true, (405499/1000000)⟩⟩, ⟨.polynomial 71, [14, 100, 61], ⟨35, true, (14391/25000)⟩⟩]
def state61 : List Endpoint := [⟨35, true, (14391/25000)⟩, ⟨25, true, (405499/1000000)⟩, ⟨237, true, (101791/500000)⟩, ⟨236, true, (82299/500000)⟩, ⟨168, true, (108337/500000)⟩, ⟨136, true, (26167/100000)⟩, ⟨67, false, (20281/100000)⟩, ⟨36, true, (419/1600)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨35, true, (14391/25000)⟩, ⟨25, true, (405499/1000000)⟩, ⟨237, true, (101791/500000)⟩, ⟨168, true, (108337/500000)⟩, ⟨136, true, (26167/100000)⟩, ⟨67, false, (20281/100000)⟩, ⟨36, true, (419/1600)⟩, ⟨569, true, (202131/1000000)⟩, ⟨178, true, (13479/62500)⟩, ⟨578, false, (47369/100000)⟩, ⟨457, false, (166797/500000)⟩, ⟨347, false, (396599/1000000)⟩, ⟨78, true, (18901/62500)⟩, ⟨67, true, (39531/250000)⟩, ⟨678, true, (114019/1000000)⟩, ⟨578, true, (194999/500000)⟩, ⟨136, false, (173599/500000)⟩, ⟨679, true, (114753/1000000)⟩, ⟨17, true, (49763/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨179, true, (138793/1000000)⟩, ⟨137, false, (63091/200000)⟩, ⟨167, true, (109599/1000000)⟩, ⟨256, false, (451437/1000000)⟩, ⟨135, false, (690783/1000000)⟩, ⟨145, false, (562637/1000000)⟩, ⟨13, true, (28143/250000)⟩, ⟨123, true, (145683/1000000)⟩, ⟨125, true, (418159/1000000)⟩, ⟨567, true, (174783/1000000)⟩, ⟨789, true, (34867/200000)⟩, ⟨369, true, (111933/500000)⟩, ⟨367, true, (29461/200000)⟩, ⟨146, true, (3291/31250)⟩, ⟨79, true, (13019/100000)⟩, ⟨138, true, (78223/500000)⟩, ⟨38, true, (33791/250000)⟩, ⟨157, true, (136043/1000000)⟩, ⟨15, true, (28143/250000)⟩, ⟨35, false, (831853/1000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 25, 26, 28, 31, 33, 34, 36, 37, 45, 53, 54, 56, 58, 61, 63, 65, 66, 68, 69, 72, 78, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 150, [58, 13, 29], ⟨56, true, (425907/1000000)⟩⟩, ⟨.polynomial 113, [59, 13, 16], ⟨58, true, (392707/500000)⟩⟩, ⟨.polynomial 113, [46, 60, 17], ⟨78, false, (392251/1000000)⟩⟩, ⟨.polynomial 74, [15, 37, 33], ⟨89, true, (606941/1000000)⟩⟩, ⟨.polynomial 151, [6, 58, 55], ⟨239, true, (194791/500000)⟩⟩, ⟨.polynomial 130, [58, 9, 38], ⟨134, true, (229991/500000)⟩⟩, ⟨.polynomial 77, [17, 38, 55], ⟨346, false, (78147/500000)⟩⟩, ⟨.polynomial 77, [18, 60, 56], ⟨367, false, (210599/1000000)⟩⟩]
def state62 : List Endpoint := [⟨367, false, (210599/1000000)⟩, ⟨346, false, (78147/500000)⟩, ⟨134, true, (229991/500000)⟩, ⟨239, true, (194791/500000)⟩, ⟨89, true, (606941/1000000)⟩, ⟨78, false, (392251/1000000)⟩, ⟨58, true, (392707/500000)⟩, ⟨56, true, (425907/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 80, [60, 27, 54], ⟨358, true, (61593/200000)⟩⟩, ⟨.polynomial 82, [42, 57, 12], ⟨148, true, (207493/500000)⟩⟩, ⟨.polynomial 83, [59, 58, 24], ⟨478, true, (300019/1000000)⟩⟩, ⟨.polynomial 85, [48, 40, 33], ⟨156, true, (16817/40000)⟩⟩, ⟨.polynomial 1, [52, 0, 58], ⟨168, false, (161711/500000)⟩⟩, ⟨.polynomial 2, [50, 28, 21], ⟨158, true, (148341/200000)⟩⟩, ⟨.polynomial 86, [60, 21, 59], ⟨589, true, (388131/1000000)⟩⟩, ⟨.polynomial 87, [37, 35, 32], ⟨169, true, (72629/200000)⟩⟩]
def state63 : List Endpoint := [⟨169, true, (72629/200000)⟩, ⟨589, true, (388131/1000000)⟩, ⟨158, true, (148341/200000)⟩, ⟨168, false, (161711/500000)⟩, ⟨156, true, (16817/40000)⟩, ⟨478, true, (300019/1000000)⟩, ⟨148, true, (207493/500000)⟩, ⟨358, true, (61593/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 88, [24, 36, 46], ⟨189, true, (66099/125000)⟩⟩, ⟨.polynomial 3, [77, 15, 18, 53, 56], ⟨28, true, (30739/200000)⟩⟩, ⟨.polynomial 132, [56, 3, 16, 65, 58], ⟨59, true, (27899/200000)⟩⟩, ⟨.polynomial 118, [45, 69, 37, 13, 40], ⟨14, true, (178311/1000000)⟩⟩, ⟨.polynomial 91, [46, 6, 58, 55, 44], ⟨18, true, (29273/200000)⟩⟩, ⟨.polynomial 152, [47, 43, 39, 25, 42], ⟨16, true, (121667/1000000)⟩⟩, ⟨.polynomial 92, [49, 8, 50, 57, 46], ⟨128, true, (2009/8000)⟩⟩, ⟨.polynomial 15, [73, 9, 13, 60, 48], ⟨178, true, (11147/50000)⟩⟩]
def state64 : List Endpoint := [⟨178, true, (11147/50000)⟩, ⟨128, true, (2009/8000)⟩, ⟨16, true, (121667/1000000)⟩, ⟨18, true, (29273/200000)⟩, ⟨14, true, (178311/1000000)⟩, ⟨59, true, (27899/200000)⟩, ⟨28, true, (30739/200000)⟩, ⟨189, true, (66099/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 153, [83, 46, 2, 73, 29], ⟨146, true, (1657/15625)⟩⟩, ⟨.polynomial 154, [78, 9, 56, 0, 41], ⟨469, true, (165649/1000000)⟩⟩, ⟨.polynomial 155, [79, 40, 45, 75, 18], ⟨468, true, (104209/1000000)⟩⟩, ⟨.polynomial 16, [15, 72, 73, 11, 14], ⟨569, true, (45063/200000)⟩⟩, ⟨.polynomial 121, [86, 4, 46, 43, 25], ⟨157, true, (151811/1000000)⟩⟩, ⟨.polynomial 17, [79, 44, 18, 0, 39], ⟨178, true, (30657/125000)⟩⟩, ⟨.polynomial 18, [12, 21, 28, 86, 72], ⟨38, true, (1441/10000)⟩⟩, ⟨.polynomial 156, [0, 16, 27, 22, 75], ⟨389, true, (277459/1000000)⟩⟩]
def state65 : List Endpoint := [⟨389, true, (277459/1000000)⟩, ⟨38, true, (1441/10000)⟩, ⟨178, true, (30657/125000)⟩, ⟨157, true, (151811/1000000)⟩, ⟨569, true, (45063/200000)⟩, ⟨468, true, (104209/1000000)⟩, ⟨469, true, (165649/1000000)⟩, ⟨146, true, (1657/15625)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨389, true, (277459/1000000)⟩, ⟨38, true, (1441/10000)⟩, ⟨178, true, (30657/125000)⟩, ⟨157, true, (151811/1000000)⟩, ⟨569, true, (45063/200000)⟩, ⟨468, true, (104209/1000000)⟩, ⟨469, true, (165649/1000000)⟩, ⟨128, true, (2009/8000)⟩, ⟨16, true, (121667/1000000)⟩, ⟨18, true, (29273/200000)⟩, ⟨14, true, (178311/1000000)⟩, ⟨59, true, (27899/200000)⟩, ⟨189, true, (66099/125000)⟩, ⟨589, true, (388131/1000000)⟩, ⟨158, true, (148341/200000)⟩, ⟨156, true, (16817/40000)⟩, ⟨148, true, (207493/500000)⟩, ⟨358, true, (61593/200000)⟩, ⟨346, false, (78147/500000)⟩, ⟨239, true, (194791/500000)⟩, ⟨78, false, (392251/1000000)⟩, ⟨58, true, (392707/500000)⟩, ⟨56, true, (425907/1000000)⟩, ⟨35, true, (14391/25000)⟩, ⟨36, true, (419/1600)⟩, ⟨578, false, (47369/100000)⟩, ⟨457, false, (166797/500000)⟩, ⟨347, false, (396599/1000000)⟩, ⟨78, true, (18901/62500)⟩, ⟨678, true, (114019/1000000)⟩, ⟨578, true, (194999/500000)⟩, ⟨17, true, (49763/500000)⟩, ⟨256, false, (451437/1000000)⟩, ⟨135, false, (690783/1000000)⟩, ⟨145, false, (562637/1000000)⟩, ⟨158, false, (8368466451/10000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨258, false, (835363201571/1000000000000)⟩, ⟨89, false, (437624372651/500000000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 17, 18, 20, 22, 23, 25, 27, 29, 30, 31, 32, 38, 41, 42, 43, 44, 46, 47, 50, 55, 56, 57, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 87, 88, 89, 90, 91, 92] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 20, [48, 14, 7, 17, 37], ⟨138, true, (10947/62500)⟩⟩, ⟨.polynomial 94, [15, 30, 42, 3, 26], ⟨168, true, (113341/500000)⟩⟩, ⟨.polynomial 95, [14, 52, 15, 33, 44, 30, 37], ⟨79, true, (138533/1000000)⟩⟩, ⟨.polynomial 137, [36, 41, 2, 14, 20, 52, 17], ⟨39, false, (743603/1000000)⟩⟩, ⟨.polynomial 32, [54, 20, 34, 14, 25, 48, 38], ⟨78, true, (10063/31250)⟩⟩, ⟨.polynomial 32, [55, 21, 35, 15, 26, 49, 25], ⟨145, true, (461893/1000000)⟩⟩, ⟨.polynomial 157, [58, 11, 54, 57, 7, 53, 24], ⟨28, true, (203089/1000000)⟩⟩, ⟨.polynomial 158, [38, 12, 9, 58, 16, 50, 27], ⟨146, true, (119291/1000000)⟩⟩]
def state66 : List Endpoint := [⟨146, true, (119291/1000000)⟩, ⟨28, true, (203089/1000000)⟩, ⟨145, true, (461893/1000000)⟩, ⟨78, true, (10063/31250)⟩, ⟨39, false, (743603/1000000)⟩, ⟨79, true, (138533/1000000)⟩, ⟨168, true, (113341/500000)⟩, ⟨138, true, (10947/62500)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 159, [56, 14, 8, 55, 27, 13, 44], ⟨346, true, (18749/200000)⟩⟩, ⟨.polynomial 160, [61, 50, 57, 31, 2, 55, 41], ⟨38, true, (148737/1000000)⟩⟩, ⟨.polynomial 161, [33, 8, 27, 18, 0, 25, 49], ⟨136, true, (263341/1000000)⟩⟩, ⟨.polynomial 162, [5, 40, 14, 16, 55, 52, 37], ⟨168, true, (11561/50000)⟩⟩, ⟨.polynomial 47, [36, 63, 3], ⟨34, true, (22431/50000)⟩⟩, ⟨.polynomial 125, [63, 8, 43], ⟨58, true, (402507/500000)⟩⟩, ⟨.polynomial 144, [5, 3, 6], ⟨134, true, (476377/1000000)⟩⟩, ⟨.polynomial 59, [7, 20, 3], ⟨148, true, (1421/3125)⟩⟩]
def state67 : List Endpoint := [⟨148, true, (1421/3125)⟩, ⟨134, true, (476377/1000000)⟩, ⟨58, true, (402507/500000)⟩, ⟨34, true, (22431/50000)⟩, ⟨168, true, (11561/50000)⟩, ⟨136, true, (263341/1000000)⟩, ⟨38, true, (148737/1000000)⟩, ⟨346, true, (18749/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨148, true, (1421/3125)⟩, ⟨134, true, (476377/1000000)⟩, ⟨58, true, (402507/500000)⟩, ⟨34, true, (22431/50000)⟩, ⟨78, true, (10063/31250)⟩, ⟨39, false, (743603/1000000)⟩, ⟨79, true, (138533/1000000)⟩, ⟨569, true, (45063/200000)⟩, ⟨14, true, (178311/1000000)⟩, ⟨358, true, (61593/200000)⟩, ⟨347, false, (396599/1000000)⟩, ⟨58, false, (218812036879/250000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 11, 12, 13, 20, 26, 33, 43, 55, 56, 57, 60, 61, 66] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 62, [13, 7, 12], ⟨589, true, (82263/200000)⟩⟩, ⟨.polynomial 149, [4, 11], ⟨37, true, (274697/1000000)⟩⟩, ⟨.polynomial 66, [3], ⟨145, false, (523623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [8, 18, 9, 1, 5, 12, 2], ⟨578, true, (102077/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,1, false⟩, [15, 0, 8, 20, 12, 1, 4], ⟨147, false, (92213/1000000)⟩⟩]
def state68 : List Endpoint := [⟨147, false, (92213/1000000)⟩, ⟨578, true, (102077/250000)⟩, ⟨145, false, (523623/1000000)⟩, ⟨37, true, (274697/1000000)⟩, ⟨589, true, (82263/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : BoundsRmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS hFPR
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
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact false_of_endpoints (index := areaIndex (4,1,7))
    (l := 19) (u := 0) (low := (93/1000)) (high := (92213/1000000))
    hstate68 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9)))
    (hFPR : OrientHolds true (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpmmp
