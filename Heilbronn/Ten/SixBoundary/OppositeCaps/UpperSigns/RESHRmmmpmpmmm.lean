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

/-! The scalar contradiction of the RE/SH route Rmmmpmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpmmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (5,7,8) true, Bracket.fact (5,7,3) true, Bracket.fact (6,9,8) true, Bracket.fact (6,9,3) true, Bracket.fact (7,8,9) true, Bracket.fact (6,2,8) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false, Bracket.fact (3,7,9) false, Bracket.fact (5,6,8) false] ++ base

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: Bracket.fact (3,7,9) false :: Bracket.fact (5,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,6,8) false hFPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (5,7,3) true) :: (Bracket.fact (6,9,8) true) :: (Bracket.fact (6,9,3) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 5, .central false, .hull 2, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .hull 6, .central false, .hull 2, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 3, .central false, .hull 2, false, true⟩, ⟨2, .central true, .hull 3, .hull 4, false, true⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 2, .hull 3, false, true⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨148, false, (73027/100000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨124, false, (855023/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745301/1000000)⟩, ⟨234, false, (637249496923/1000000000000)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨34, false, (1638396343/2000000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨34, true, (8741014411/31250000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,3,4) true (637249496923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((637249496923/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (26151521623/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((26151521623/31250000000))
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
    cap_seed hs (0,3,4) true (1638396343/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1638396343/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (260401654833/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((260401654833/500000000000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (92722489971/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-92722489971/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (8741014411/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8741014411/31250000000))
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
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,5,9⟩
def clause : Clause := [[(-1,[234, 259]), (1,[235, 249]), (-1,[239, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,8,9⟩
def clause : Clause := [[(-1,[245, 289]), (-1,[248, 259]), (1,[249, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,6,9⟩
def clause : Clause := [[(1,[24, 469]), (-1,[46, 249]), (-1,[49, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,5,9⟩
def clause : Clause := [[(-1,[234, 459]), (1,[245, 349]), (-1,[249, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(1,[237, 479]), (-1,[247, 379]), (-1,[279, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 4 5 6 8
def clause : Clause := [[(-1,[456, 38]), (-1,[568, 34]), (-1,[468, 35]), (1,[458, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 4 1 7 9
def clause : Clause := [[(-1,[147, 89]), (-1,[179, 48]), (-1,[479, 18]), (1,[149, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(-1,[568, 249]), (1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 7 2 4 5 9
def clause : Clause := [[(-1,[245, 379]), (-1,[459, 237]), (-1,[259, 347]), (1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (-1,[568, 347]), (-1,[468, 357]), (1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 5 3 1 7 9
def clause : Clause := [[(-1,[137, 459]), (-1,[179, 345]), (-1,[379, 145]), (1,[139, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(1,[237, 149]), (-1,[379, 124]), (-1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 5 6 8
def clause : Clause := [[(1,[356, 148]), (-1,[568, 134]), (-1,[368, 145]), (-1,[358, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 6 2 4 8 9
def clause : Clause := [[(-1,[248, 569]), (1,[489, 256]), (-1,[289, 456]), (-1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(-1,[34, 568]), (1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(-1,[234, 689]), (1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 2 4 5 9
def clause : Clause := [[(1,[245, 689]), (-1,[459, 268]), (-1,[259, 468]), (-1,[249, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (-1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (-1,[17, 489]), (1,[47, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (4,8,3,2,9) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 4 3 5 6 8
def clause : Clause := [[(1,[356, 48]), (-1,[568, 34]), (-1,[368, 45]), (-1,[358, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 8 3 5 1 6
def clause : Clause := [[(-1,[135, 268]), (-1,[156, 238]), (1,[136, 258]), (-1,[356, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (-1,[46, 258]), (1,[26, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 2 3 5 1 9
def clause : Clause := [[(1,[135, 29]), (1,[159, 23]), (-1,[139, 25]), (-1,[359, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [[(-1,[237, 148]), (-1,[378, 124]), (1,[278, 134]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(1,[134, 789]), (-1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (4,5,8) 6
def clause : Clause := [[(1,[458]), (-1,[456]), (-1,[568]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 8 2 3 4 9
def clause : Clause := [[(-1,[234, 589]), (1,[349, 258]), (-1,[249, 358]), (-1,[239, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(-1,[234, 689]), (-1,[348, 269]), (1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 9 2 3 4 5
def clause : Clause := [[(-1,[234, 579]), (-1,[345, 279]), (-1,[245, 379]), (1,[235, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(1,[367]), (-1,[379]), (-1,[369]), (1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (-1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hO := p.occupied_ear 3 0 (by decide) (triangleTests_sound (a := 8) (b := 4) (c := 5) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 3) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 9 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    signed_clause hs C106.terms (by simpa [C106.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 85, 68], ⟨26, false, (63/125)⟩⟩, ⟨.polynomial 1, [3, 40, 27], ⟨479, false, (387713/1000000)⟩⟩, ⟨.polynomial 2, [95, 63, 93, 67, 14], ⟨29, true, (13229/125000)⟩⟩, ⟨.polynomial 3, [77, 66, 74, 73, 14], ⟨235, true, (59467/500000)⟩⟩, ⟨.polynomial 4, [76, 69, 75, 70, 13], ⟨234, true, (51847/500000)⟩⟩, ⟨.polynomial 5, [75, 63, 71, 68, 16], ⟨258, true, (59467/500000)⟩⟩, ⟨.polynomial 6, [91, 71, 89, 74, 29], ⟨469, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [2, 48, 72, 64, 20], ⟨349, true, (294593/1000000)⟩⟩]
def state0 : List Endpoint := [⟨349, true, (294593/1000000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨258, true, (59467/500000)⟩, ⟨234, true, (51847/500000)⟩, ⟨235, true, (59467/500000)⟩, ⟨29, true, (13229/125000)⟩, ⟨479, false, (387713/1000000)⟩, ⟨26, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 41, 73, 61, 15], ⟨248, true, (3577/31250)⟩⟩, ⟨.polynomial 9, [0, 50, 74, 51, 10], ⟨245, true, (299647/1000000)⟩⟩, ⟨.polynomial 9, [1, 51, 75, 52, 23], ⟨489, true, (59209/200000)⟩⟩, ⟨.polynomial 10, [7, 52, 74, 68, 24], ⟨359, true, (128843/1000000)⟩⟩, ⟨.polynomial 11, [6, 53, 75, 54, 25], ⟨589, true, (128843/1000000)⟩⟩, ⟨.polynomial 12, [104, 50, 90, 82, 23], ⟨14, true, (121959/1000000)⟩⟩, ⟨.polynomial 13, [81, 60, 73, 68, 12], ⟨237, true, (66923/500000)⟩⟩, ⟨.polynomial 14, [12, 52, 92, 80, 31], ⟨129, true, (14051/125000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (14051/125000)⟩, ⟨237, true, (66923/500000)⟩, ⟨14, true, (121959/1000000)⟩, ⟨589, true, (128843/1000000)⟩, ⟨359, true, (128843/1000000)⟩, ⟨489, true, (59209/200000)⟩, ⟨245, true, (299647/1000000)⟩, ⟨248, true, (3577/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 62, 75, 8, 30], ⟨479, true, (61679/500000)⟩⟩, ⟨.polynomial 16, [60, 104, 46, 107, 52, 106, 21], ⟨36, true, (16783/100000)⟩⟩, ⟨.polynomial 17, [74, 98, 57, 107, 72, 100, 36], ⟨137, true, (157547/1000000)⟩⟩, ⟨.polynomial 18, [58, 94, 45, 103, 2, 97, 21], ⟨78, true, (110449/1000000)⟩⟩, ⟨.polynomial 19, [49, 85, 7, 88, 48, 11, 33], ⟨689, true, (31583/250000)⟩⟩, ⟨.polynomial 20, [114, 72, 89, 110, 106, 17, 29], ⟨26, true, (14281/100000)⟩⟩, ⟨.polynomial 21, [63, 95, 85, 77, 87, 73, 35], ⟨369, true, (71839/500000)⟩⟩, ⟨.polynomial 22, [13, 69, 64, 8, 86, 77, 34], ⟨357, true, (67699/500000)⟩⟩]
def state2 : List Endpoint := [⟨357, true, (67699/500000)⟩, ⟨369, true, (71839/500000)⟩, ⟨26, true, (14281/100000)⟩, ⟨689, true, (31583/250000)⟩, ⟨78, true, (110449/1000000)⟩, ⟨137, true, (157547/1000000)⟩, ⟨36, true, (16783/100000)⟩, ⟨479, true, (61679/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [67, 71, 53, 78, 59, 0, 28], ⟨367, true, (50911/500000)⟩⟩, ⟨.polynomial 24, [6, 66, 51, 82, 71, 69, 31], ⟨457, true, (96443/1000000)⟩⟩, ⟨.polynomial 25, [118, 65, 90, 12, 106, 95, 31], ⟨27, true, (67049/500000)⟩⟩, ⟨.polynomial 26, [116, 66, 3, 13, 107, 83, 32], ⟨37, true, (173037/1000000)⟩⟩, ⟨.polynomial 27, [74, 97, 87, 84, 99, 67, 30], ⟨237, true, (18343/100000)⟩⟩, ⟨.polynomial 28, [54, 98, 88, 69, 89, 68, 31], ⟨267, true, (129403/1000000)⟩⟩, ⟨.polynomial 29, [54, 99, 88, 69, 89, 68, 32], ⟨278, true, (79777/500000)⟩⟩, ⟨.polynomial 30, [60, 87, 79, 75, 81, 71, 34], ⟨356, true, (101661/1000000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (101661/1000000)⟩, ⟨278, true, (79777/500000)⟩, ⟨267, true, (129403/1000000)⟩, ⟨237, true, (18343/100000)⟩, ⟨37, true, (173037/1000000)⟩, ⟨27, true, (67049/500000)⟩, ⟨457, true, (96443/1000000)⟩, ⟨367, true, (50911/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [23, 60, 90, 75, 97, 61, 33], ⟨256, true, (74177/500000)⟩⟩, ⟨.polynomial 32, [123, 62, 119, 81, 122, 68, 41], ⟨68, true, (169461/1000000)⟩⟩, ⟨.polynomial 33, [29, 13, 99, 82, 105, 69, 41], ⟨268, true, (31713/250000)⟩⟩, ⟨.polynomial 34, [76, 0, 98, 70, 100, 64, 48], ⟨689, true, (1853/12500)⟩⟩, ⟨.polynomial 35, [80, 84, 88, 71, 92, 65, 44], ⟨168, true, (18967/100000)⟩⟩, ⟨.polynomial 36, [23, 61, 76, 112, 116, 26, 37], ⟨47, true, (11743/125000)⟩⟩, ⟨.polynomial 37, [16, 123, 106], ⟨24, true, (32881/100000)⟩⟩, ⟨.polynomial 38, [12, 119, 103], ⟨25, true, (160049/500000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (160049/500000)⟩, ⟨24, true, (32881/100000)⟩, ⟨47, true, (11743/125000)⟩, ⟨168, true, (18967/100000)⟩, ⟨689, true, (1853/12500)⟩, ⟨268, true, (31713/250000)⟩, ⟨68, true, (169461/1000000)⟩, ⟨256, true, (74177/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨25, true, (160049/500000)⟩, ⟨24, true, (32881/100000)⟩, ⟨47, true, (11743/125000)⟩, ⟨168, true, (18967/100000)⟩, ⟨689, true, (1853/12500)⟩, ⟨268, true, (31713/250000)⟩, ⟨68, true, (169461/1000000)⟩, ⟨256, true, (74177/500000)⟩, ⟨356, true, (101661/1000000)⟩, ⟨278, true, (79777/500000)⟩, ⟨267, true, (129403/1000000)⟩, ⟨237, true, (18343/100000)⟩, ⟨37, true, (173037/1000000)⟩, ⟨27, true, (67049/500000)⟩, ⟨457, true, (96443/1000000)⟩, ⟨367, true, (50911/500000)⟩, ⟨357, true, (67699/500000)⟩, ⟨369, true, (71839/500000)⟩, ⟨26, true, (14281/100000)⟩, ⟨78, true, (110449/1000000)⟩, ⟨137, true, (157547/1000000)⟩, ⟨36, true, (16783/100000)⟩, ⟨479, true, (61679/500000)⟩, ⟨129, true, (14051/125000)⟩, ⟨14, true, (121959/1000000)⟩, ⟨359, true, (128843/1000000)⟩, ⟨469, true, (131143/1000000)⟩, ⟨29, true, (13229/125000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨148, false, (73027/100000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨124, false, (855023/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745301/1000000)⟩, ⟨234, false, (637249496923/1000000000000)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨34, false, (1638396343/2000000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 28, 33, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 79, 80, 81, 83, 85, 86, 87, 88, 89, 92, 93, 95, 96, 99, 102, 103, 104, 105, 108, 109, 112, 116, 117, 118, 119, 120, 121, 122, 125, 127, 128, 129, 131, 134] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [21, 91, 74], ⟨34, true, (35383/100000)⟩⟩, ⟨.polynomial 40, [3, 89, 15], ⟨45, true, (283387/1000000)⟩⟩, ⟨.polynomial 41, [93, 8, 63], ⟨48, true, (355461/1000000)⟩⟩, ⟨.polynomial 42, [5, 87, 25], ⟨49, true, (155151/500000)⟩⟩, ⟨.polynomial 43, [23, 88, 56], ⟨89, true, (296449/1000000)⟩⟩, ⟨.polynomial 44, [16, 81, 73], ⟨239, true, (36943/100000)⟩⟩, ⟨.polynomial 45, [87, 13, 72], ⟨245, true, (167177/500000)⟩⟩, ⟨.polynomial 46, [88, 17, 69], ⟨247, true, (315403/1000000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (315403/1000000)⟩, ⟨245, true, (167177/500000)⟩, ⟨239, true, (36943/100000)⟩, ⟨89, true, (296449/1000000)⟩, ⟨49, true, (155151/500000)⟩, ⟨48, true, (355461/1000000)⟩, ⟨45, true, (283387/1000000)⟩, ⟨34, true, (35383/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [89, 47, 34], ⟨269, false, (162127/250000)⟩⟩, ⟨.polynomial 48, [19, 85, 62], ⟨269, true, (315403/1000000)⟩⟩, ⟨.polynomial 49, [19, 86, 62], ⟨289, true, (172777/500000)⟩⟩, ⟨.polynomial 50, [85, 19, 77], ⟨345, true, (287661/1000000)⟩⟩, ⟨.polynomial 51, [86, 27, 74], ⟨347, true, (143911/500000)⟩⟩, ⟨.polynomial 52, [87, 30, 39], ⟨349, true, (367821/1000000)⟩⟩, ⟨.polynomial 53, [28, 77, 72], ⟨145, true, (282443/1000000)⟩⟩, ⟨.polynomial 54, [79, 76, 18], ⟨148, true, (37567/100000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (37567/100000)⟩, ⟨145, true, (282443/1000000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨347, true, (143911/500000)⟩, ⟨345, true, (287661/1000000)⟩, ⟨289, true, (172777/500000)⟩, ⟨269, true, (315403/1000000)⟩, ⟨269, false, (162127/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [79, 38, 70], ⟨149, true, (154679/500000)⟩⟩, ⟨.polynomial 56, [78, 43, 21], ⟨489, true, (372383/1000000)⟩⟩, ⟨.polynomial 57, [19, 63], ⟨28, true, (11761/125000)⟩⟩, ⟨.polynomial 58, [13, 53], ⟨123, true, (60127/500000)⟩⟩, ⟨.polynomial 59, [12, 71], ⟨47, true, (102667/1000000)⟩⟩, ⟨.polynomial 60, [15, 12], ⟨236, true, (67619/500000)⟩⟩, ⟨.polynomial 61, [82, 54], ⟨578, true, (152609/1000000)⟩⟩, ⟨.polynomial 62, [8], ⟨134, false, (717557/1000000)⟩⟩]
def state7 : List Endpoint := [⟨134, false, (717557/1000000)⟩, ⟨578, true, (152609/1000000)⟩, ⟨236, true, (67619/500000)⟩, ⟨47, true, (102667/1000000)⟩, ⟨123, true, (60127/500000)⟩, ⟨28, true, (11761/125000)⟩, ⟨489, true, (372383/1000000)⟩, ⟨149, true, (154679/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [12], ⟨135, false, (712339/1000000)⟩⟩, ⟨.polynomial 64, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 65, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [78, 108, 118, 45, 54, 66], ⟨269, false, (623151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [79, 109, 119, 46, 121, 8, 4], ⟨136, false, (247693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [80, 110, 120, 47, 25, 109], ⟨469, true, (67681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [80, 109, 118, 43, 81, 71], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [79, 105, 122, 52, 118, 51, 94], ⟨167, true, (100327/1000000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (100327/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (67681/500000)⟩, ⟨136, false, (247693/500000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (712339/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [79, 100, 116, 44, 30, 20, 97], ⟨457, true, (136041/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 0, 121, 12, 118, 16, 90], ⟨179, true, (122161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [76, 102, 110, 45, 114, 20], ⟨479, true, (26499/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 5,9, false⟩, [4, 97, 45, 116, 113, 100, 90], ⟨569, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [75, 6, 26, 117, 131, 60, 121], ⟨16, true, (51733/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [76, 7, 27, 118, 75, 67], ⟨169, false, (126751/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [77, 3, 114, 30, 133, 62, 123], ⟨17, true, (48043/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [73, 5, 107, 59, 27, 24, 104], ⟨457, true, (152997/1000000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (152997/1000000)⟩, ⟨17, true, (48043/500000)⟩, ⟨169, false, (126751/250000)⟩, ⟨16, true, (51733/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨479, true, (26499/200000)⟩, ⟨179, true, (122161/1000000)⟩, ⟨457, true, (136041/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [74, 6, 108, 60, 48, 99, 4], ⟨567, true, (130201/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [75, 7, 109, 61, 111, 44, 45], ⟨678, true, (59321/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [75, 100, 105, 2, 43, 42, 137], ⟨27, true, (84019/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [76, 101, 106, 3, 42, 137, 136], ⟨37, true, (97679/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [77, 102, 107, 4, 135, 133, 7], ⟨67, true, (62971/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [77, 101, 106, 111, 46, 45, 26], ⟨26, true, (37309/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [78, 102, 107, 112, 45, 140, 138], ⟨36, true, (43943/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [79, 103, 108, 113, 39, 126, 56], ⟨267, true, (75493/500000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (75493/500000)⟩, ⟨36, true, (43943/200000)⟩, ⟨26, true, (37309/200000)⟩, ⟨67, true, (62971/500000)⟩, ⟨37, true, (97679/500000)⟩, ⟨27, true, (84019/500000)⟩, ⟨678, true, (59321/500000)⟩, ⟨567, true, (130201/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨267, true, (75493/500000)⟩, ⟨36, true, (43943/200000)⟩, ⟨26, true, (37309/200000)⟩, ⟨67, true, (62971/500000)⟩, ⟨37, true, (97679/500000)⟩, ⟨27, true, (84019/500000)⟩, ⟨678, true, (59321/500000)⟩, ⟨567, true, (130201/1000000)⟩, ⟨457, true, (152997/1000000)⟩, ⟨17, true, (48043/500000)⟩, ⟨169, false, (126751/250000)⟩, ⟨569, true, (60987/500000)⟩, ⟨479, true, (26499/200000)⟩, ⟨179, true, (122161/1000000)⟩, ⟨167, true, (100327/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨469, true, (67681/500000)⟩, ⟨136, false, (247693/500000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (712339/1000000)⟩, ⟨578, true, (152609/1000000)⟩, ⟨236, true, (67619/500000)⟩, ⟨47, true, (102667/1000000)⟩, ⟨489, true, (372383/1000000)⟩, ⟨148, true, (37567/100000)⟩, ⟨349, true, (367821/1000000)⟩, ⟨347, true, (143911/500000)⟩, ⟨345, true, (287661/1000000)⟩, ⟨289, true, (172777/500000)⟩, ⟨245, true, (167177/500000)⟩, ⟨239, true, (36943/100000)⟩, ⟨89, true, (296449/1000000)⟩, ⟨48, true, (355461/1000000)⟩, ⟨689, true, (1853/12500)⟩, ⟨268, true, (31713/250000)⟩, ⟨356, true, (101661/1000000)⟩, ⟨237, true, (18343/100000)⟩, ⟨357, true, (67699/500000)⟩, ⟨137, true, (157547/1000000)⟩, ⟨129, true, (14051/125000)⟩, ⟨359, true, (128843/1000000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨148, false, (73027/100000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨124, false, (855023/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (637249496923/1000000000000)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨34, false, (1638396343/2000000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 32, 34, 35, 36, 37, 41, 42, 43, 45, 52, 53, 56, 59, 64, 68, 71, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 144] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [47, 67, 70, 75, 89, 87, 30], ⟨269, true, (93909/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [48, 68, 71, 76, 29, 40, 79], ⟨367, true, (35151/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [49, 69, 72, 77, 29, 44, 78], ⟨369, true, (77671/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 7,9, true⟩, [50, 70, 73, 78, 15, 69, 68], ⟨679, true, (4037/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [49, 17, 16, 76, 38, 99, 37], ⟨78, true, (36373/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,8, false⟩, [15, 1, 18, 19, 91, 41, 35], ⟨278, true, (43637/250000)⟩⟩, ⟨.polynomial 66, [31, 60], ⟨248, true, (30143/250000)⟩⟩, ⟨.polynomial 0, [9, 105, 97], ⟨24, true, (74509/200000)⟩⟩]
def state11 : List Endpoint := [⟨24, true, (74509/200000)⟩, ⟨248, true, (30143/250000)⟩, ⟨278, true, (43637/250000)⟩, ⟨78, true, (36373/200000)⟩, ⟨679, true, (4037/40000)⟩, ⟨369, true, (77671/500000)⟩, ⟨367, true, (35151/250000)⟩, ⟨269, true, (93909/250000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 67, [13, 104, 96], ⟨25, true, (177019/500000)⟩⟩, ⟨.polynomial 68, [10, 107, 92], ⟨34, true, (81143/200000)⟩⟩, ⟨.polynomial 69, [34, 106, 18], ⟨45, true, (43583/125000)⟩⟩, ⟨.polynomial 70, [35, 104, 23], ⟨49, true, (164081/500000)⟩⟩, ⟨.polynomial 71, [108, 15, 19], ⟨56, true, (349143/1000000)⟩⟩, ⟨.polynomial 72, [109, 8, 35], ⟨58, true, (213737/500000)⟩⟩, ⟨.polynomial 73, [104, 14, 85], ⟨247, true, (168493/500000)⟩⟩, ⟨.polynomial 74, [9, 100, 80], ⟨289, true, (90137/250000)⟩⟩]
def state12 : List Endpoint := [⟨289, true, (90137/250000)⟩, ⟨247, true, (168493/500000)⟩, ⟨58, true, (213737/500000)⟩, ⟨56, true, (349143/1000000)⟩, ⟨49, true, (164081/500000)⟩, ⟨45, true, (43583/125000)⟩, ⟨34, true, (81143/200000)⟩, ⟨25, true, (177019/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 75, [99, 14, 87], ⟨347, true, (81651/250000)⟩⟩, ⟨.polynomial 76, [100, 14, 33], ⟨349, true, (47963/125000)⟩⟩, ⟨.polynomial 77, [58, 95, 31], ⟨139, true, (93177/250000)⟩⟩, ⟨.polynomial 78, [27, 91, 88], ⟨145, true, (338997/1000000)⟩⟩, ⟨.polynomial 1, [92, 32, 33], ⟨149, true, (43457/125000)⟩⟩, ⟨.polynomial 79, [92, 91, 27], ⟨478, true, (152321/500000)⟩⟩, ⟨.polynomial 80, [92, 38, 57], ⟨489, true, (188301/500000)⟩⟩, ⟨.polynomial 81, [92, 30, 37], ⟨156, true, (40441/125000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (40441/125000)⟩, ⟨489, true, (188301/500000)⟩, ⟨478, true, (152321/500000)⟩, ⟨149, true, (43457/125000)⟩, ⟨145, true, (338997/1000000)⟩, ⟨139, true, (93177/250000)⟩, ⟨349, true, (47963/125000)⟩, ⟨347, true, (81651/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 2, [16, 65, 126, 113, 79], ⟨29, true, (124463/1000000)⟩⟩, ⟨.polynomial 4, [117, 114, 57, 18, 77], ⟨234, true, (31251/250000)⟩⟩, ⟨.polynomial 82, [118, 8, 58, 108, 83], ⟨389, true, (13739/125000)⟩⟩, ⟨.polynomial 83, [108, 106, 64, 107, 44], ⟨358, true, (10149/100000)⟩⟩, ⟨.polynomial 6, [126, 117, 16, 118, 92], ⟨469, true, (137769/1000000)⟩⟩, ⟨.polynomial 8, [3, 6, 118, 111, 79], ⟨248, true, (27337/200000)⟩⟩, ⟨.polynomial 12, [132, 9, 124, 121, 83], ⟨14, true, (133831/1000000)⟩⟩, ⟨.polynomial 84, [63, 105, 118, 13, 85], ⟨359, true, (81023/500000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (81023/500000)⟩, ⟨14, true, (133831/1000000)⟩, ⟨248, true, (27337/200000)⟩, ⟨469, true, (137769/1000000)⟩, ⟨358, true, (10149/100000)⟩, ⟨389, true, (13739/125000)⟩, ⟨234, true, (31251/250000)⟩, ⟨29, true, (124463/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨359, true, (81023/500000)⟩, ⟨14, true, (133831/1000000)⟩, ⟨248, true, (27337/200000)⟩, ⟨469, true, (137769/1000000)⟩, ⟨358, true, (10149/100000)⟩, ⟨389, true, (13739/125000)⟩, ⟨234, true, (31251/250000)⟩, ⟨29, true, (124463/1000000)⟩, ⟨156, true, (40441/125000)⟩, ⟨478, true, (152321/500000)⟩, ⟨145, true, (338997/1000000)⟩, ⟨139, true, (93177/250000)⟩, ⟨347, true, (81651/250000)⟩, ⟨289, true, (90137/250000)⟩, ⟨247, true, (168493/500000)⟩, ⟨58, true, (213737/500000)⟩, ⟨56, true, (349143/1000000)⟩, ⟨45, true, (43583/125000)⟩, ⟨34, true, (81143/200000)⟩, ⟨25, true, (177019/500000)⟩, ⟨24, true, (74509/200000)⟩, ⟨78, true, (36373/200000)⟩, ⟨269, true, (93909/250000)⟩, ⟨36, true, (43943/200000)⟩, ⟨37, true, (97679/500000)⟩, ⟨457, true, (152997/1000000)⟩, ⟨17, true, (48043/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨179, true, (122161/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨136, false, (247693/500000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (712339/1000000)⟩, ⟨236, true, (67619/500000)⟩, ⟨148, true, (37567/100000)⟩, ⟨345, true, (287661/1000000)⟩, ⟨245, true, (167177/500000)⟩, ⟨239, true, (36943/100000)⟩, ⟨689, true, (1853/12500)⟩, ⟨268, true, (31713/250000)⟩, ⟨237, true, (18343/100000)⟩, ⟨357, true, (67699/500000)⟩, ⟨26, false, (63/125)⟩, ⟨489, false, (340852858181/500000000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨148, false, (73027/100000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨34, false, (1638396343/2000000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 31, 33, 36, 40, 41, 43, 45, 47, 49, 50, 51, 52, 53, 55, 58, 61, 63, 64, 67, 68, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [66, 18, 76, 17, 4, 94, 58], ⟨356, true, (21799/200000)⟩⟩, ⟨.polynomial 86, [89, 93, 72, 20, 15, 94, 60], ⟨127, true, (75297/500000)⟩⟩, ⟨.polynomial 17, [83, 94, 73, 99, 14, 95, 61], ⟨137, true, (163963/1000000)⟩⟩, ⟨.polynomial 87, [70, 27, 14, 95, 3, 29, 37], ⟨79, true, (48011/500000)⟩⟩, ⟨.polynomial 88, [82, 45, 12, 93, 3, 87, 34], ⟨258, true, (51483/250000)⟩⟩, ⟨.polynomial 89, [6, 48, 76, 102, 31, 42, 39], ⟨47, true, (124767/1000000)⟩⟩, ⟨.polynomial 21, [79, 41, 90, 86, 92, 5, 62], ⟨369, true, (82729/500000)⟩⟩, ⟨.polynomial 22, [45, 82, 80, 49, 91, 19, 62], ⟨357, true, (159601/1000000)⟩⟩]
def state15 : List Endpoint := [⟨357, true, (159601/1000000)⟩, ⟨369, true, (82729/500000)⟩, ⟨47, true, (124767/1000000)⟩, ⟨258, true, (51483/250000)⟩, ⟨79, true, (48011/500000)⟩, ⟨137, true, (163963/1000000)⟩, ⟨127, true, (75297/500000)⟩, ⟨356, true, (21799/200000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [83, 96, 90, 89, 47, 79, 54], ⟨237, true, (198089/1000000)⟩⟩, ⟨.polynomial 29, [73, 97, 22, 80, 91, 45, 55], ⟨278, true, (47111/250000)⟩⟩, ⟨.polynomial 30, [76, 91, 86, 20, 14, 82, 57], ⟨356, true, (110383/1000000)⟩⟩, ⟨.polynomial 31, [13, 38, 24, 85, 97, 77, 56], ⟨256, true, (526/3125)⟩⟩, ⟨.polynomial 90, [32, 78, 99, 27, 106, 7, 60], ⟨26, true, (20187/100000)⟩⟩, ⟨.polynomial 32, [31, 79, 30, 89, 110, 82, 65], ⟨68, true, (40379/200000)⟩⟩, ⟨.polynomial 33, [20, 54, 100, 90, 53, 83, 65], ⟨268, true, (143801/1000000)⟩⟩, ⟨.polynomial 34, [88, 0, 99, 84, 101, 81, 71], ⟨689, true, (6021/40000)⟩⟩]
def state16 : List Endpoint := [⟨689, true, (6021/40000)⟩, ⟨268, true, (143801/1000000)⟩, ⟨68, true, (40379/200000)⟩, ⟨26, true, (20187/100000)⟩, ⟨256, true, (526/3125)⟩, ⟨356, true, (110383/1000000)⟩, ⟨278, true, (47111/250000)⟩, ⟨237, true, (198089/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [26, 92, 94, 85, 97, 82, 68], ⟨168, true, (39923/200000)⟩⟩, ⟨.polynomial 91, [54, 45, 27, 92, 98, 82, 51], ⟨479, true, (37311/250000)⟩⟩, ⟨.polynomial 37, [5, 112, 105], ⟨24, true, (38787/100000)⟩⟩, ⟨.polynomial 92, [43, 15, 94], ⟨39, true, (19219/50000)⟩⟩, ⟨.polynomial 40, [14, 112, 45], ⟨45, true, (92691/250000)⟩⟩, ⟨.polynomial 41, [115, 7, 90], ⟨48, true, (77579/200000)⟩⟩, ⟨.polynomial 42, [16, 18, 4], ⟨49, true, (370033/1000000)⟩⟩, ⟨.polynomial 43, [44, 19, 87], ⟨89, true, (370887/1000000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (370887/1000000)⟩, ⟨49, true, (370033/1000000)⟩, ⟨48, true, (77579/200000)⟩, ⟨45, true, (92691/250000)⟩, ⟨39, true, (19219/50000)⟩, ⟨24, true, (38787/100000)⟩, ⟨479, true, (37311/250000)⟩, ⟨168, true, (39923/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [15, 106, 99], ⟨239, true, (384089/1000000)⟩⟩, ⟨.polynomial 45, [112, 13, 99], ⟨245, true, (4429/12500)⟩⟩, ⟨.polynomial 93, [111, 24, 94], ⟨125, true, (168297/500000)⟩⟩, ⟨.polynomial 49, [17, 109, 91], ⟨289, true, (93611/250000)⟩⟩, ⟨.polynomial 50, [108, 17, 102], ⟨345, true, (296383/1000000)⟩⟩, ⟨.polynomial 52, [109, 22, 32], ⟨349, true, (396227/1000000)⟩⟩, ⟨.polynomial 54, [102, 99, 13], ⟨148, true, (77123/200000)⟩⟩, ⟨.polynomial 55, [102, 13, 59], ⟨149, true, (72881/200000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (72881/200000)⟩, ⟨148, true, (77123/200000)⟩, ⟨349, true, (396227/1000000)⟩, ⟨345, true, (296383/1000000)⟩, ⟨289, true, (93611/250000)⟩, ⟨125, true, (168297/500000)⟩, ⟨245, true, (4429/12500)⟩, ⟨239, true, (384089/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨149, true, (72881/200000)⟩, ⟨148, true, (77123/200000)⟩, ⟨349, true, (396227/1000000)⟩, ⟨345, true, (296383/1000000)⟩, ⟨289, true, (93611/250000)⟩, ⟨125, true, (168297/500000)⟩, ⟨245, true, (4429/12500)⟩, ⟨239, true, (384089/1000000)⟩, ⟨89, true, (370887/1000000)⟩, ⟨49, true, (370033/1000000)⟩, ⟨48, true, (77579/200000)⟩, ⟨45, true, (92691/250000)⟩, ⟨39, true, (19219/50000)⟩, ⟨24, true, (38787/100000)⟩, ⟨479, true, (37311/250000)⟩, ⟨168, true, (39923/200000)⟩, ⟨689, true, (6021/40000)⟩, ⟨268, true, (143801/1000000)⟩, ⟨26, true, (20187/100000)⟩, ⟨256, true, (526/3125)⟩, ⟨356, true, (110383/1000000)⟩, ⟨278, true, (47111/250000)⟩, ⟨237, true, (198089/1000000)⟩, ⟨357, true, (159601/1000000)⟩, ⟨47, true, (124767/1000000)⟩, ⟨137, true, (163963/1000000)⟩, ⟨359, true, (81023/500000)⟩, ⟨14, true, (133831/1000000)⟩, ⟨248, true, (27337/200000)⟩, ⟨389, true, (13739/125000)⟩, ⟨234, true, (31251/250000)⟩, ⟨29, true, (124463/1000000)⟩, ⟨156, true, (40441/125000)⟩, ⟨478, true, (152321/500000)⟩, ⟨145, true, (338997/1000000)⟩, ⟨347, true, (81651/250000)⟩, ⟨247, true, (168493/500000)⟩, ⟨56, true, (349143/1000000)⟩, ⟨34, true, (81143/200000)⟩, ⟨25, true, (177019/500000)⟩, ⟨269, true, (93909/250000)⟩, ⟨36, true, (43943/200000)⟩, ⟨457, true, (152997/1000000)⟩, ⟨17, true, (48043/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨269, false, (623151/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨34, false, (1638396343/2000000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (426287/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 29, 32, 33, 34, 37, 38, 39, 40, 41, 42, 44, 46, 48, 50, 51, 54, 55, 57, 58, 59, 61, 63, 64, 65, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [13, 61], ⟨28, true, (27747/250000)⟩⟩, ⟨.polynomial 58, [8, 54], ⟨123, true, (62513/500000)⟩⟩, ⟨.polynomial 60, [9, 48], ⟨236, true, (37531/250000)⟩⟩, ⟨.polynomial 61, [36, 54], ⟨578, true, (83317/500000)⟩⟩, ⟨.polynomial 62, [38], ⟨134, false, (661003/1000000)⟩⟩, ⟨.polynomial 63, [8], ⟨135, false, (703617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [72, 93, 100, 24, 37, 64], ⟨269, false, (3879/6250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [73, 94, 101, 25, 103, 5, 2], ⟨136, false, (226717/500000)⟩⟩]
def state19 : List Endpoint := [⟨136, false, (226717/500000)⟩, ⟨269, false, (3879/6250)⟩, ⟨135, false, (703617/1000000)⟩, ⟨134, false, (661003/1000000)⟩, ⟨578, true, (83317/500000)⟩, ⟨236, true, (37531/250000)⟩, ⟨123, true, (62513/500000)⟩, ⟨28, true, (27747/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [74, 95, 102, 26, 19, 14], ⟨456, true, (1527/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [75, 96, 103, 27, 18, 95], ⟨469, true, (143413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [74, 90, 104, 51, 53, 35, 83], ⟨167, true, (50703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 53, 103, 35, 101, 11, 80], ⟨179, true, (6479/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 2, 52, 99, 110, 39, 102], ⟨16, true, (4423/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 3, 53, 100, 102, 92, 42], ⟨368, true, (47401/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [72, 28, 96, 50, 112, 41, 104], ⟨17, true, (97351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 29, 97, 51, 104, 94, 44], ⟨378, true, (9953/100000)⟩⟩]
def state20 : List Endpoint := [⟨378, true, (9953/100000)⟩, ⟨17, true, (97351/1000000)⟩, ⟨368, true, (47401/500000)⟩, ⟨16, true, (4423/40000)⟩, ⟨179, true, (6479/50000)⟩, ⟨167, true, (50703/500000)⟩, ⟨469, true, (143413/1000000)⟩, ⟨456, true, (1527/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [69, 4, 92, 41, 19, 50, 91], ⟨457, true, (3287/20000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [70, 5, 93, 42, 37, 49, 61], ⟨567, true, (28373/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 6,8, true⟩, [71, 6, 94, 43, 4, 33, 34], ⟨678, true, (12217/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [71, 89, 92, 2, 32, 58, 117], ⟨27, true, (183113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 90, 93, 3, 114, 57, 7], ⟨67, true, (27911/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [73, 91, 94, 4, 76, 16], ⟨347, false, (537651/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [73, 90, 93, 13, 35, 61, 21], ⟨26, true, (8613/40000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [74, 91, 94, 14, 61, 120, 118], ⟨36, true, (230127/1000000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (230127/1000000)⟩, ⟨26, true, (8613/40000)⟩, ⟨347, false, (537651/1000000)⟩, ⟨67, true, (27911/200000)⟩, ⟨27, true, (183113/1000000)⟩, ⟨678, true, (12217/100000)⟩, ⟨567, true, (28373/200000)⟩, ⟨457, true, (3287/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [75, 92, 95, 15, 112, 29, 107], ⟨126, true, (242323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [76, 93, 96, 16, 61, 110, 46], ⟨267, true, (162089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,9, true⟩, [77, 94, 97, 17, 112, 110, 30], ⟨269, true, (382407/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [78, 95, 98, 18, 62, 50, 11], ⟨367, true, (157153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [79, 96, 99, 19, 30, 54, 57], ⟨369, true, (17783/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [79, 17, 43, 102, 67, 125, 41], ⟨37, true, (210863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [80, 18, 44, 103, 40, 121, 38], ⟨78, true, (204651/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [81, 19, 45, 104, 81], ⟨479, false, (351133/1000000)⟩⟩]
def state22 : List Endpoint := [⟨479, false, (351133/1000000)⟩, ⟨78, true, (204651/1000000)⟩, ⟨37, true, (210863/1000000)⟩, ⟨369, true, (17783/100000)⟩, ⟨367, true, (157153/1000000)⟩, ⟨269, true, (382407/1000000)⟩, ⟨267, true, (162089/1000000)⟩, ⟨126, true, (242323/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, false, (351133/1000000)⟩, ⟨78, true, (204651/1000000)⟩, ⟨37, true, (210863/1000000)⟩, ⟨369, true, (17783/100000)⟩, ⟨367, true, (157153/1000000)⟩, ⟨269, true, (382407/1000000)⟩, ⟨267, true, (162089/1000000)⟩, ⟨126, true, (242323/1000000)⟩, ⟨36, true, (230127/1000000)⟩, ⟨26, true, (8613/40000)⟩, ⟨347, false, (537651/1000000)⟩, ⟨67, true, (27911/200000)⟩, ⟨27, true, (183113/1000000)⟩, ⟨678, true, (12217/100000)⟩, ⟨567, true, (28373/200000)⟩, ⟨457, true, (3287/20000)⟩, ⟨378, true, (9953/100000)⟩, ⟨17, true, (97351/1000000)⟩, ⟨368, true, (47401/500000)⟩, ⟨179, true, (6479/50000)⟩, ⟨167, true, (50703/500000)⟩, ⟨469, true, (143413/1000000)⟩, ⟨456, true, (1527/15625)⟩, ⟨136, false, (226717/500000)⟩, ⟨269, false, (3879/6250)⟩, ⟨135, false, (703617/1000000)⟩, ⟨134, false, (661003/1000000)⟩, ⟨578, true, (83317/500000)⟩, ⟨236, true, (37531/250000)⟩, ⟨148, true, (77123/200000)⟩, ⟨239, true, (384089/1000000)⟩, ⟨479, true, (37311/250000)⟩, ⟨689, true, (6021/40000)⟩, ⟨268, true, (143801/1000000)⟩, ⟨256, true, (526/3125)⟩, ⟨356, true, (110383/1000000)⟩, ⟨237, true, (198089/1000000)⟩, ⟨357, true, (159601/1000000)⟩, ⟨47, true, (124767/1000000)⟩, ⟨137, true, (163963/1000000)⟩, ⟨248, true, (27337/200000)⟩, ⟨234, true, (31251/250000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (408304490417/500000000000)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (92722489971/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 39, 46, 48, 49, 51, 52, 54, 55, 56, 57, 60, 62, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [9, 89, 83], ⟨24, true, (16053/40000)⟩⟩, ⟨.polynomial 67, [13, 88, 82], ⟨25, true, (369113/1000000)⟩⟩, ⟨.polynomial 68, [10, 91, 78], ⟨34, true, (416127/1000000)⟩⟩, ⟨.polynomial 69, [41, 90, 18], ⟨45, true, (382117/1000000)⟩⟩, ⟨.polynomial 71, [91, 15, 18], ⟨56, true, (18721/50000)⟩⟩, ⟨.polynomial 72, [92, 6, 32], ⟨58, true, (92857/200000)⟩⟩, ⟨.polynomial 94, [89, 40, 28], ⟨245, true, (44881/125000)⟩⟩, ⟨.polynomial 95, [90, 14, 77], ⟨124, true, (428323/1000000)⟩⟩]
def state23 : List Endpoint := [⟨124, true, (428323/1000000)⟩, ⟨245, true, (44881/125000)⟩, ⟨58, true, (92857/200000)⟩, ⟨56, true, (18721/50000)⟩, ⟨45, true, (382117/1000000)⟩, ⟨34, true, (416127/1000000)⟩, ⟨25, true, (369113/1000000)⟩, ⟨24, true, (16053/40000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [91, 14, 76], ⟨247, true, (348089/1000000)⟩⟩, ⟨.polynomial 96, [85, 44, 31], ⟨345, true, (301111/1000000)⟩⟩, ⟨.polynomial 75, [86, 14, 78], ⟨347, true, (343153/1000000)⟩⟩, ⟨.polynomial 76, [87, 14, 32], ⟨349, true, (414243/1000000)⟩⟩, ⟨.polynomial 77, [51, 84, 31], ⟨139, true, (386543/1000000)⟩⟩, ⟨.polynomial 78, [28, 82, 79], ⟨145, true, (7007/20000)⟩⟩, ⟨.polynomial 1, [83, 45, 33], ⟨149, true, (23239/62500)⟩⟩, ⟨.polynomial 79, [83, 82, 28], ⟨478, true, (30817/100000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (30817/100000)⟩, ⟨149, true, (23239/62500)⟩, ⟨145, true, (7007/20000)⟩, ⟨139, true, (386543/1000000)⟩, ⟨349, true, (414243/1000000)⟩, ⟨347, true, (343153/1000000)⟩, ⟨345, true, (301111/1000000)⟩, ⟨247, true, (348089/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 80, [83, 37, 48], ⟨489, true, (193469/500000)⟩⟩, ⟨.polynomial 81, [83, 31, 37], ⟨156, true, (336271/1000000)⟩⟩, ⟨.polynomial 3, [59, 98, 48, 11, 73], ⟨235, true, (197997/1000000)⟩⟩, ⟨.polynomial 4, [103, 101, 49, 59, 72], ⟨234, true, (134121/1000000)⟩⟩, ⟨.polynomial 83, [94, 38, 55, 93, 43], ⟨358, true, (114413/1000000)⟩⟩, ⟨.polynomial 97, [94, 24, 8, 39, 44], ⟨389, true, (117289/1000000)⟩⟩, ⟨.polynomial 8, [2, 5, 104, 97, 73], ⟨248, true, (142587/1000000)⟩⟩, ⟨.polynomial 12, [116, 8, 108, 15, 77], ⟨14, true, (69181/500000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (69181/500000)⟩, ⟨248, true, (142587/1000000)⟩, ⟨389, true, (117289/1000000)⟩, ⟨358, true, (114413/1000000)⟩, ⟨234, true, (134121/1000000)⟩, ⟨235, true, (197997/1000000)⟩, ⟨156, true, (336271/1000000)⟩, ⟨489, true, (193469/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 98, [113, 58, 19, 107, 70], ⟨456, true, (25037/250000)⟩⟩, ⟨.polynomial 84, [55, 96, 105, 13, 80], ⟨359, true, (43343/250000)⟩⟩, ⟨.polynomial 99, [13, 24, 0, 119, 70, 71, 51], ⟨29, true, (5503/40000)⟩⟩, ⟨.polynomial 85, [91, 24, 45, 23, 6, 116, 85], ⟨356, true, (117169/1000000)⟩⟩, ⟨.polynomial 17, [105, 115, 97, 120, 17, 116, 87], ⟨137, true, (83097/500000)⟩⟩, ⟨.polynomial 87, [94, 31, 16, 116, 3, 46, 54], ⟨79, true, (102949/1000000)⟩⟩, ⟨.polynomial 88, [104, 63, 12, 114, 2, 109, 53], ⟨258, true, (123347/500000)⟩⟩, ⟨.polynomial 89, [7, 68, 100, 123, 48, 21, 56], ⟨47, true, (134323/1000000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (134323/1000000)⟩, ⟨258, true, (123347/500000)⟩, ⟨79, true, (102949/1000000)⟩, ⟨137, true, (83097/500000)⟩, ⟨356, true, (117169/1000000)⟩, ⟨29, true, (5503/40000)⟩, ⟨359, true, (43343/250000)⟩, ⟨456, true, (25037/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 22, [25, 104, 103, 68, 112, 21, 87], ⟨357, true, (84543/500000)⟩⟩, ⟨.polynomial 100, [14, 103, 5, 25, 61, 19, 59], ⟨256, true, (183351/1000000)⟩⟩, ⟨.polynomial 101, [70, 63, 50, 26, 118, 103, 60], ⟨278, true, (193139/1000000)⟩⟩, ⟨.polynomial 27, [107, 27, 113, 112, 65, 104, 82], ⟨237, true, (40159/200000)⟩⟩, ⟨.polynomial 90, [35, 100, 119, 30, 125, 5, 84], ⟨26, true, (55803/250000)⟩⟩, ⟨.polynomial 102, [36, 56, 119, 54, 10, 106, 94], ⟨127, true, (39541/250000)⟩⟩, ⟨.polynomial 32, [35, 102, 34, 56, 130, 105, 90], ⟨68, true, (210393/1000000)⟩⟩, ⟨.polynomial 33, [19, 71, 121, 57, 69, 106, 90], ⟨268, true, (18629/125000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (18629/125000)⟩, ⟨68, true, (210393/1000000)⟩, ⟨127, true, (39541/250000)⟩, ⟨26, true, (55803/250000)⟩, ⟨237, true, (40159/200000)⟩, ⟨278, true, (193139/1000000)⟩, ⟨256, true, (183351/1000000)⟩, ⟨357, true, (84543/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨268, true, (18629/125000)⟩, ⟨68, true, (210393/1000000)⟩, ⟨127, true, (39541/250000)⟩, ⟨26, true, (55803/250000)⟩, ⟨237, true, (40159/200000)⟩, ⟨278, true, (193139/1000000)⟩, ⟨256, true, (183351/1000000)⟩, ⟨357, true, (84543/500000)⟩, ⟨47, true, (134323/1000000)⟩, ⟨79, true, (102949/1000000)⟩, ⟨137, true, (83097/500000)⟩, ⟨356, true, (117169/1000000)⟩, ⟨29, true, (5503/40000)⟩, ⟨359, true, (43343/250000)⟩, ⟨456, true, (25037/250000)⟩, ⟨14, true, (69181/500000)⟩, ⟨248, true, (142587/1000000)⟩, ⟨389, true, (117289/1000000)⟩, ⟨358, true, (114413/1000000)⟩, ⟨234, true, (134121/1000000)⟩, ⟨156, true, (336271/1000000)⟩, ⟨478, true, (30817/100000)⟩, ⟨145, true, (7007/20000)⟩, ⟨349, true, (414243/1000000)⟩, ⟨347, true, (343153/1000000)⟩, ⟨345, true, (301111/1000000)⟩, ⟨247, true, (348089/1000000)⟩, ⟨124, true, (428323/1000000)⟩, ⟨56, true, (18721/50000)⟩, ⟨34, true, (416127/1000000)⟩, ⟨25, true, (369113/1000000)⟩, ⟨479, false, (351133/1000000)⟩, ⟨78, true, (204651/1000000)⟩, ⟨37, true, (210863/1000000)⟩, ⟨269, true, (382407/1000000)⟩, ⟨267, true, (162089/1000000)⟩, ⟨347, false, (537651/1000000)⟩, ⟨457, true, (3287/20000)⟩, ⟨17, true, (97351/1000000)⟩, ⟨368, true, (47401/500000)⟩, ⟨179, true, (6479/50000)⟩, ⟨269, false, (3879/6250)⟩, ⟨135, false, (703617/1000000)⟩, ⟨134, false, (661003/1000000)⟩, ⟨148, true, (77123/200000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 28, 29, 30, 31, 32, 35, 37, 38, 40, 41, 42, 45, 46, 50, 55, 57, 58, 59, 64, 65, 66, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [73, 0, 82, 69, 84, 66, 58], ⟨689, true, (15123/100000)⟩⟩, ⟨.polynomial 35, [23, 40, 77, 70, 80, 67, 55], ⟨168, true, (101311/500000)⟩⟩, ⟨.polynomial 91, [27, 42, 24, 76, 81, 67, 44], ⟨479, true, (19763/125000)⟩⟩, ⟨.polynomial 103, [47, 77, 78, 0, 80, 43, 46], ⟨789, true, (94729/1000000)⟩⟩, ⟨.polynomial 37, [7, 95, 89], ⟨24, true, (102303/250000)⟩⟩, ⟨.polynomial 104, [38, 94, 12], ⟨35, true, (472949/1000000)⟩⟩, ⟨.polynomial 92, [39, 15, 80], ⟨39, true, (101703/250000)⟩⟩, ⟨.polynomial 40, [15, 96, 44], ⟨45, true, (391673/1000000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (391673/1000000)⟩, ⟨39, true, (101703/250000)⟩, ⟨35, true, (472949/1000000)⟩, ⟨24, true, (102303/250000)⟩, ⟨789, true, (94729/1000000)⟩, ⟨479, true, (19763/125000)⟩, ⟨168, true, (101311/500000)⟩, ⟨689, true, (15123/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 41, [99, 9, 77], ⟨48, true, (396393/1000000)⟩⟩, ⟨.polynomial 42, [17, 18, 6], ⟨49, true, (24711/62500)⟩⟩, ⟨.polynomial 43, [42, 19, 6], ⟨89, true, (402329/1000000)⟩⟩, ⟨.polynomial 44, [15, 91, 85], ⟨239, true, (77359/200000)⟩⟩, ⟨.polynomial 45, [97, 18, 26], ⟨245, true, (376499/1000000)⟩⟩, ⟨.polynomial 93, [96, 15, 81], ⟨125, true, (86041/250000)⟩⟩, ⟨.polynomial 49, [19, 94, 10], ⟨289, true, (95217/250000)⟩⟩, ⟨.polynomial 50, [93, 26, 29], ⟨345, true, (310317/1000000)⟩⟩]
def state29 : List Endpoint := [⟨345, true, (310317/1000000)⟩, ⟨289, true, (95217/250000)⟩, ⟨125, true, (86041/250000)⟩, ⟨245, true, (376499/1000000)⟩, ⟨239, true, (77359/200000)⟩, ⟨89, true, (402329/1000000)⟩, ⟨49, true, (24711/62500)⟩, ⟨48, true, (396393/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 105, [52, 90, 47], ⟨349, false, (99473/125000)⟩⟩, ⟨.polynomial 54, [89, 86, 15], ⟨148, true, (194311/500000)⟩⟩, ⟨.polynomial 55, [89, 15, 58], ⟨149, true, (95171/250000)⟩⟩, ⟨.polynomial 57, [14, 79], ⟨28, true, (23419/200000)⟩⟩, ⟨.polynomial 60, [8, 61], ⟨236, true, (152131/1000000)⟩⟩, ⟨.polynomial 61, [42, 72], ⟨578, true, (42141/250000)⟩⟩, ⟨.polynomial 106, [41], ⟨123, true, (134121/1000000)⟩⟩, ⟨.polynomial 62, [45], ⟨134, false, (12993/20000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (12993/20000)⟩, ⟨123, true, (134121/1000000)⟩, ⟨578, true, (42141/250000)⟩, ⟨236, true, (152131/1000000)⟩, ⟨28, true, (23419/200000)⟩, ⟨149, true, (95171/250000)⟩, ⟨148, true, (194311/500000)⟩, ⟨349, false, (99473/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [8], ⟨135, false, (689683/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [89, 110, 116, 28, 37, 82], ⟨269, false, (77359/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [90, 111, 117, 29, 119, 3, 2], ⟨136, false, (88783/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [91, 112, 118, 30, 19, 14], ⟨456, true, (6471/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [92, 113, 119, 31, 18, 112], ⟨469, true, (36707/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [93, 114, 120, 32, 67, 31, 100], ⟨167, true, (102369/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [91, 67, 119, 38, 117, 11, 97], ⟨179, true, (65887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [89, 3, 37, 116, 117, 108, 49], ⟨368, true, (47943/500000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (47943/500000)⟩, ⟨179, true, (65887/500000)⟩, ⟨167, true, (102369/1000000)⟩, ⟨469, true, (36707/250000)⟩, ⟨456, true, (6471/62500)⟩, ⟨136, false, (88783/200000)⟩, ⟨269, false, (77359/125000)⟩, ⟨135, false, (689683/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,9, false⟩, [78, 102, 67, 117, 20, 15, 106], ⟨369, false, (47311/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [90, 4, 67, 118, 127, 48, 120], ⟨16, true, (56439/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [91, 5, 68, 119, 90, 84], ⟨169, false, (126633/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [92, 32, 115, 61, 129, 50, 122], ⟨17, true, (48917/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [93, 33, 116, 62, 122, 113, 53], ⟨378, true, (3209/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [91, 9, 48, 115, 25, 121, 119], ⟨269, true, (9639/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [92, 10, 49, 116, 112, 35, 103], ⟨679, true, (26649/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [92, 8, 113, 49, 23, 61, 112], ⟨457, true, (42297/250000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (42297/250000)⟩, ⟨679, true, (26649/250000)⟩, ⟨269, true, (9639/25000)⟩, ⟨378, true, (3209/31250)⟩, ⟨17, true, (48917/500000)⟩, ⟨169, false, (126633/250000)⟩, ⟨16, true, (56439/500000)⟩, ⟨369, false, (47311/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [93, 9, 114, 50, 51, 60, 85], ⟨567, true, (147857/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [93, 109, 112, 1, 36, 71, 135], ⟨27, true, (189017/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [94, 110, 113, 2, 133, 70, 8], ⟨67, true, (903/6250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [95, 111, 114, 3, 97, 19], ⟨347, false, (529979/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,2, false⟩, [95, 110, 113, 16, 39, 74, 24], ⟨26, true, (226289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [96, 111, 114, 17, 74, 39, 137], ⟨36, true, (23409/100000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [97, 112, 115, 18, 73, 32, 127], ⟨126, true, (244251/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [98, 113, 116, 19, 73, 130, 52], ⟨267, true, (83281/500000)⟩⟩]
def state33 : List Endpoint := [⟨267, true, (83281/500000)⟩, ⟨126, true, (244251/1000000)⟩, ⟨36, true, (23409/100000)⟩, ⟨26, true, (226289/1000000)⟩, ⟨347, false, (529979/1000000)⟩, ⟨67, true, (903/6250)⟩, ⟨27, true, (189017/1000000)⟩, ⟨567, true, (147857/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨267, true, (83281/500000)⟩, ⟨126, true, (244251/1000000)⟩, ⟨36, true, (23409/100000)⟩, ⟨26, true, (226289/1000000)⟩, ⟨347, false, (529979/1000000)⟩, ⟨67, true, (903/6250)⟩, ⟨27, true, (189017/1000000)⟩, ⟨567, true, (147857/1000000)⟩, ⟨457, true, (42297/250000)⟩, ⟨679, true, (26649/250000)⟩, ⟨269, true, (9639/25000)⟩, ⟨378, true, (3209/31250)⟩, ⟨17, true, (48917/500000)⟩, ⟨169, false, (126633/250000)⟩, ⟨369, false, (47311/100000)⟩, ⟨368, true, (47943/500000)⟩, ⟨179, true, (65887/500000)⟩, ⟨167, true, (102369/1000000)⟩, ⟨469, true, (36707/250000)⟩, ⟨456, true, (6471/62500)⟩, ⟨136, false, (88783/200000)⟩, ⟨269, false, (77359/125000)⟩, ⟨135, false, (689683/1000000)⟩, ⟨134, false, (12993/20000)⟩, ⟨578, true, (42141/250000)⟩, ⟨236, true, (152131/1000000)⟩, ⟨28, true, (23419/200000)⟩, ⟨148, true, (194311/500000)⟩, ⟨349, false, (99473/125000)⟩, ⟨289, true, (95217/250000)⟩, ⟨239, true, (77359/200000)⟩, ⟨89, true, (402329/1000000)⟩, ⟨49, true, (24711/62500)⟩, ⟨48, true, (396393/1000000)⟩, ⟨39, true, (101703/250000)⟩, ⟨789, true, (94729/1000000)⟩, ⟨479, true, (19763/125000)⟩, ⟨689, true, (15123/100000)⟩, ⟨268, true, (18629/125000)⟩, ⟨237, true, (40159/200000)⟩, ⟨256, true, (183351/1000000)⟩, ⟨357, true, (84543/500000)⟩, ⟨47, true, (134323/1000000)⟩, ⟨79, true, (102949/1000000)⟩, ⟨137, true, (83097/500000)⟩, ⟨356, true, (117169/1000000)⟩, ⟨359, true, (43343/250000)⟩, ⟨248, true, (142587/1000000)⟩, ⟨389, true, (117289/1000000)⟩, ⟨234, true, (134121/1000000)⟩, ⟨349, true, (414243/1000000)⟩, ⟨347, true, (343153/1000000)⟩, ⟨34, true, (416127/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 33, 36, 37, 38, 39, 41, 44, 45, 47, 48, 52, 54, 55, 56, 57, 58, 59, 61, 64, 65, 67, 71, 72, 77, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [59, 74, 77, 19, 51, 41, 11], ⟨367, true, (41067/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [60, 75, 78, 20, 51, 47, 49], ⟨369, true, (37627/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [60, 18, 38, 81, 54, 103, 36], ⟨37, true, (218087/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 19, 39, 82, 36, 99, 34], ⟨78, true, (53207/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [62, 20, 40, 83, 62], ⟨479, false, (348939/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,8, false⟩, [18, 14, 21, 22, 94, 43, 34], ⟨278, true, (19589/100000)⟩⟩, ⟨.polynomial 0, [9, 105, 99], ⟨24, true, (412289/1000000)⟩⟩, ⟨.polynomial 67, [13, 104, 98], ⟨25, true, (375017/1000000)⟩⟩]
def state34 : List Endpoint := [⟨25, true, (375017/1000000)⟩, ⟨24, true, (412289/1000000)⟩, ⟨278, true, (19589/100000)⟩, ⟨479, false, (348939/1000000)⟩, ⟨78, true, (53207/250000)⟩, ⟨37, true, (218087/1000000)⟩, ⟨369, true, (37627/200000)⟩, ⟨367, true, (41067/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 68, [10, 107, 94], ⟨34, true, (42009/100000)⟩⟩, ⟨.polynomial 107, [6, 106, 50], ⟨35, true, (480173/1000000)⟩⟩, ⟨.polynomial 69, [52, 107, 18], ⟨45, true, (396511/1000000)⟩⟩, ⟨.polynomial 71, [108, 16, 18], ⟨56, true, (385337/1000000)⟩⟩, ⟨.polynomial 72, [109, 8, 36], ⟨58, true, (59299/125000)⟩⟩, ⟨.polynomial 108, [9, 56, 48], ⟨89, true, (205253/500000)⟩⟩, ⟨.polynomial 94, [107, 54, 33], ⟨245, true, (379887/1000000)⟩⟩, ⟨.polynomial 95, [108, 16, 95], ⟨124, true, (430251/1000000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (430251/1000000)⟩, ⟨245, true, (379887/1000000)⟩, ⟨89, true, (205253/500000)⟩, ⟨58, true, (59299/125000)⟩, ⟨56, true, (385337/1000000)⟩, ⟨45, true, (396511/1000000)⟩, ⟨35, true, (480173/1000000)⟩, ⟨34, true, (42009/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 73, [109, 16, 94], ⟨247, true, (176281/500000)⟩⟩, ⟨.polynomial 74, [11, 105, 52], ⟨289, true, (383619/1000000)⟩⟩, ⟨.polynomial 96, [104, 63, 37], ⟨345, true, (62741/200000)⟩⟩, ⟨.polynomial 75, [105, 18, 97], ⟨347, true, (87567/250000)⟩⟩, ⟨.polynomial 76, [106, 18, 38], ⟨349, true, (427963/1000000)⟩⟩, ⟨.polynomial 77, [65, 103, 37], ⟨139, true, (48871/125000)⟩⟩, ⟨.polynomial 78, [30, 101, 98], ⟨145, true, (88797/250000)⟩⟩, ⟨.polynomial 109, [42, 100, 97], ⟨458, true, (4524/15625)⟩⟩]
def state36 : List Endpoint := [⟨458, true, (4524/15625)⟩, ⟨145, true, (88797/250000)⟩, ⟨139, true, (48871/125000)⟩, ⟨349, true, (427963/1000000)⟩, ⟨347, true, (87567/250000)⟩, ⟨345, true, (62741/200000)⟩, ⟨289, true, (383619/1000000)⟩, ⟨247, true, (176281/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [101, 42, 61], ⟨489, true, (195529/500000)⟩⟩, ⟨.polynomial 81, [101, 32, 42], ⟨156, true, (171613/500000)⟩⟩, ⟨.polynomial 110, [19, 121, 128, 58, 97], ⟨14, true, (4507/31250)⟩⟩, ⟨.polynomial 111, [129, 13, 53, 122, 98], ⟨18, true, (94213/1000000)⟩⟩, ⟨.polynomial 3, [77, 118, 58, 13, 93], ⟨235, true, (105631/500000)⟩⟩, ⟨.polynomial 4, [123, 121, 59, 76, 92], ⟨234, true, (137161/1000000)⟩⟩, ⟨.polynomial 83, [114, 45, 75, 113, 50], ⟨358, true, (373/3125)⟩⟩, ⟨.polynomial 97, [114, 29, 9, 46, 51], ⟨389, true, (123863/1000000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (123863/1000000)⟩, ⟨358, true, (373/3125)⟩, ⟨234, true, (137161/1000000)⟩, ⟨235, true, (105631/500000)⟩, ⟨18, true, (94213/1000000)⟩, ⟨14, true, (4507/31250)⟩, ⟨156, true, (171613/500000)⟩, ⟨489, true, (195529/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨389, true, (123863/1000000)⟩, ⟨358, true, (373/3125)⟩, ⟨234, true, (137161/1000000)⟩, ⟨235, true, (105631/500000)⟩, ⟨18, true, (94213/1000000)⟩, ⟨14, true, (4507/31250)⟩, ⟨156, true, (171613/500000)⟩, ⟨489, true, (195529/500000)⟩, ⟨458, true, (4524/15625)⟩, ⟨145, true, (88797/250000)⟩, ⟨139, true, (48871/125000)⟩, ⟨349, true, (427963/1000000)⟩, ⟨347, true, (87567/250000)⟩, ⟨345, true, (62741/200000)⟩, ⟨289, true, (383619/1000000)⟩, ⟨247, true, (176281/500000)⟩, ⟨124, true, (430251/1000000)⟩, ⟨245, true, (379887/1000000)⟩, ⟨58, true, (59299/125000)⟩, ⟨56, true, (385337/1000000)⟩, ⟨45, true, (396511/1000000)⟩, ⟨35, true, (480173/1000000)⟩, ⟨34, true, (42009/100000)⟩, ⟨25, true, (375017/1000000)⟩, ⟨24, true, (412289/1000000)⟩, ⟨479, false, (348939/1000000)⟩, ⟨78, true, (53207/250000)⟩, ⟨37, true, (218087/1000000)⟩, ⟨347, false, (529979/1000000)⟩, ⟨457, true, (42297/250000)⟩, ⟨269, true, (9639/25000)⟩, ⟨378, true, (3209/31250)⟩, ⟨17, true, (48917/500000)⟩, ⟨369, false, (47311/100000)⟩, ⟨368, true, (47943/500000)⟩, ⟨179, true, (65887/500000)⟩, ⟨469, true, (36707/250000)⟩, ⟨136, false, (88783/200000)⟩, ⟨269, false, (77359/125000)⟩, ⟨135, false, (689683/1000000)⟩, ⟨134, false, (12993/20000)⟩, ⟨578, true, (42141/250000)⟩, ⟨236, true, (152131/1000000)⟩, ⟨148, true, (194311/500000)⟩, ⟨349, false, (99473/125000)⟩, ⟨239, true, (77359/200000)⟩, ⟨48, true, (396393/1000000)⟩, ⟨689, true, (15123/100000)⟩, ⟨268, true, (18629/125000)⟩, ⟨237, true, (40159/200000)⟩, ⟨256, true, (183351/1000000)⟩, ⟨357, true, (84543/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨26, false, (63/125)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 36, 40, 42, 43, 44, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 59, 60, 62, 65, 69, 70, 71, 72, 73, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 98, [97, 50, 19, 92, 56], ⟨456, true, (13117/125000)⟩⟩, ⟨.polynomial 84, [46, 81, 90, 12, 65], ⟨359, true, (178047/1000000)⟩⟩, ⟨.polynomial 112, [91, 9, 16, 82, 66], ⟨589, true, (16591/100000)⟩⟩, ⟨.polynomial 99, [13, 26, 1, 103, 57, 58, 42], ⟨29, true, (1467/10000)⟩⟩, ⟨.polynomial 85, [77, 26, 38, 24, 5, 101, 71], ⟨356, true, (120761/1000000)⟩⟩, ⟨.polynomial 17, [91, 100, 83, 26, 17, 101, 73], ⟨137, true, (33877/200000)⟩⟩, ⟨.polynomial 87, [80, 33, 16, 101, 4, 38, 45], ⟨79, true, (13423/125000)⟩⟩, ⟨.polynomial 88, [90, 55, 13, 100, 2, 95, 44], ⟨258, true, (259819/1000000)⟩⟩]
def state38 : List Endpoint := [⟨258, true, (259819/1000000)⟩, ⟨79, true, (13423/125000)⟩, ⟨137, true, (33877/200000)⟩, ⟨356, true, (120761/1000000)⟩, ⟨29, true, (1467/10000)⟩, ⟨589, true, (16591/100000)⟩, ⟨359, true, (178047/1000000)⟩, ⟨456, true, (13117/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 89, [13, 59, 86, 29, 40, 21, 47], ⟨47, true, (144607/1000000)⟩⟩, ⟨.polynomial 22, [26, 90, 89, 58, 98, 21, 73], ⟨357, true, (17387/100000)⟩⟩, ⟨.polynomial 100, [13, 89, 5, 26, 52, 19, 50], ⟨256, true, (48349/250000)⟩⟩, ⟨.polynomial 101, [60, 54, 42, 27, 104, 89, 51], ⟨278, true, (201437/1000000)⟩⟩, ⟨.polynomial 27, [93, 28, 99, 98, 57, 90, 69], ⟨237, true, (100773/500000)⟩⟩, ⟨.polynomial 90, [37, 86, 105, 31, 110, 5, 71], ⟨26, true, (9203/40000)⟩⟩, ⟨.polynomial 113, [16, 11, 105, 15, 59, 22, 58], ⟨258, true, (13671/50000)⟩⟩, ⟨.polynomial 102, [39, 50, 106, 47, 11, 93, 81], ⟨127, true, (162357/1000000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (162357/1000000)⟩, ⟨258, true, (13671/50000)⟩, ⟨26, true, (9203/40000)⟩, ⟨237, true, (100773/500000)⟩, ⟨278, true, (201437/1000000)⟩, ⟨256, true, (48349/250000)⟩, ⟨357, true, (17387/100000)⟩, ⟨47, true, (144607/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 114, [24, 48, 34, 94, 62, 91, 84], ⟨178, true, (158419/1000000)⟩⟩, ⟨.polynomial 32, [39, 90, 37, 51, 38, 93, 78], ⟨68, true, (108497/500000)⟩⟩, ⟨.polynomial 33, [20, 65, 109, 52, 63, 94, 62], ⟨268, true, (15489/100000)⟩⟩, ⟨.polynomial 34, [99, 0, 108, 95, 110, 92, 84], ⟨689, true, (152019/1000000)⟩⟩, ⟨.polynomial 35, [29, 54, 103, 96, 106, 93, 81], ⟨168, true, (102063/500000)⟩⟩, ⟨.polynomial 115, [23, 1, 105, 51, 114, 57, 54], ⟨248, true, (37181/250000)⟩⟩, ⟨.polynomial 116, [24, 94, 35, 109, 39, 103, 47], ⟨235, true, (110707/500000)⟩⟩, ⟨.polynomial 91, [36, 58, 32, 104, 109, 95, 62], ⟨479, true, (33063/200000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (33063/200000)⟩, ⟨235, true, (110707/500000)⟩, ⟨248, true, (37181/250000)⟩, ⟨168, true, (102063/500000)⟩, ⟨689, true, (152019/1000000)⟩, ⟨268, true, (15489/100000)⟩, ⟨68, true, (108497/500000)⟩, ⟨178, true, (158419/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 103, [67, 105, 106, 0, 108, 59, 64], ⟨789, true, (49081/500000)⟩⟩, ⟨.polynomial 37, [11, 122, 117], ⟨24, true, (16643/40000)⟩⟩, ⟨.polynomial 104, [53, 121, 16], ⟨35, true, (484957/1000000)⟩⟩, ⟨.polynomial 92, [54, 20, 108], ⟨39, true, (418471/1000000)⟩⟩, ⟨.polynomial 40, [19, 123, 57], ⟨45, true, (81359/200000)⟩⟩, ⟨.polynomial 41, [126, 11, 105], ⟨48, true, (201497/500000)⟩⟩, ⟨.polynomial 42, [21, 23, 6], ⟨49, true, (208653/500000)⟩⟩, ⟨.polynomial 43, [57, 24, 6], ⟨89, true, (209187/500000)⟩⟩]
def state41 : List Endpoint := [⟨89, true, (209187/500000)⟩, ⟨49, true, (208653/500000)⟩, ⟨48, true, (201497/500000)⟩, ⟨45, true, (81359/200000)⟩, ⟨39, true, (418471/1000000)⟩, ⟨35, true, (484957/1000000)⟩, ⟨24, true, (16643/40000)⟩, ⟨789, true, (49081/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨89, true, (209187/500000)⟩, ⟨49, true, (208653/500000)⟩, ⟨48, true, (201497/500000)⟩, ⟨45, true, (81359/200000)⟩, ⟨39, true, (418471/1000000)⟩, ⟨35, true, (484957/1000000)⟩, ⟨24, true, (16643/40000)⟩, ⟨789, true, (49081/500000)⟩, ⟨479, true, (33063/200000)⟩, ⟨235, true, (110707/500000)⟩, ⟨248, true, (37181/250000)⟩, ⟨168, true, (102063/500000)⟩, ⟨689, true, (152019/1000000)⟩, ⟨178, true, (158419/1000000)⟩, ⟨127, true, (162357/1000000)⟩, ⟨258, true, (13671/50000)⟩, ⟨26, true, (9203/40000)⟩, ⟨237, true, (100773/500000)⟩, ⟨278, true, (201437/1000000)⟩, ⟨256, true, (48349/250000)⟩, ⟨357, true, (17387/100000)⟩, ⟨47, true, (144607/1000000)⟩, ⟨79, true, (13423/125000)⟩, ⟨137, true, (33877/200000)⟩, ⟨356, true, (120761/1000000)⟩, ⟨29, true, (1467/10000)⟩, ⟨589, true, (16591/100000)⟩, ⟨359, true, (178047/1000000)⟩, ⟨456, true, (13117/125000)⟩, ⟨389, true, (123863/1000000)⟩, ⟨358, true, (373/3125)⟩, ⟨234, true, (137161/1000000)⟩, ⟨18, true, (94213/1000000)⟩, ⟨14, true, (4507/31250)⟩, ⟨156, true, (171613/500000)⟩, ⟨145, true, (88797/250000)⟩, ⟨349, true, (427963/1000000)⟩, ⟨347, true, (87567/250000)⟩, ⟨247, true, (176281/500000)⟩, ⟨124, true, (430251/1000000)⟩, ⟨34, true, (42009/100000)⟩, ⟨25, true, (375017/1000000)⟩, ⟨479, false, (348939/1000000)⟩, ⟨347, false, (529979/1000000)⟩, ⟨457, true, (42297/250000)⟩, ⟨17, true, (48917/500000)⟩, ⟨179, true, (65887/500000)⟩, ⟨269, false, (77359/125000)⟩, ⟨578, true, (42141/250000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 41, 43, 44, 47, 48, 54, 55, 57, 60, 61, 64, 67, 70, 73, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [17, 83, 77], ⟨239, true, (193773/500000)⟩⟩, ⟨.polynomial 45, [89, 20, 29], ⟨245, true, (97833/250000)⟩⟩, ⟨.polynomial 93, [88, 16, 73], ⟨125, true, (348357/1000000)⟩⟩, ⟨.polynomial 49, [21, 86, 10], ⟨289, true, (392599/1000000)⟩⟩, ⟨.polynomial 50, [85, 28, 32], ⟨345, true, (318697/1000000)⟩⟩, ⟨.polynomial 105, [48, 82, 47], ⟨349, false, (392959/500000)⟩⟩, ⟨.polynomial 54, [81, 78, 17], ⟨148, true, (195063/500000)⟩⟩, ⟨.polynomial 55, [81, 15, 53], ⟨149, true, (390089/1000000)⟩⟩]
def state42 : List Endpoint := [⟨149, true, (390089/1000000)⟩, ⟨148, true, (195063/500000)⟩, ⟨349, false, (392959/500000)⟩, ⟨345, true, (318697/1000000)⟩, ⟨289, true, (392599/1000000)⟩, ⟨125, true, (348357/1000000)⟩, ⟨245, true, (97833/250000)⟩, ⟨239, true, (193773/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 117, [79, 56, 21], ⟨158, true, (419983/1000000)⟩⟩, ⟨.polynomial 57, [15, 72], ⟨28, true, (119059/1000000)⟩⟩, ⟨.polynomial 60, [9, 57], ⟨236, true, (19137/125000)⟩⟩, ⟨.polynomial 106, [42], ⟨123, true, (137161/1000000)⟩⟩, ⟨.polynomial 62, [47], ⟨134, false, (161203/250000)⟩⟩, ⟨.polynomial 63, [8], ⟨135, false, (681303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [81, 102, 107, 30, 39, 74], ⟨269, false, (617643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [82, 103, 108, 31, 110, 3, 2], ⟨136, false, (109993/250000)⟩⟩]
def state43 : List Endpoint := [⟨136, false, (109993/250000)⟩, ⟨269, false, (617643/1000000)⟩, ⟨135, false, (681303/1000000)⟩, ⟨134, false, (161203/250000)⟩, ⟨123, true, (137161/1000000)⟩, ⟨236, true, (19137/125000)⟩, ⟨28, true, (119059/1000000)⟩, ⟨158, true, (419983/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [83, 104, 109, 32, 20, 15, 10], ⟨369, false, (18617/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [84, 105, 110, 33, 20, 15], ⟨456, true, (107573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [85, 106, 111, 34, 19, 105], ⟨469, true, (18723/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [86, 107, 112, 35, 64, 33, 93], ⟨167, true, (102999/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 64, 111, 41, 110, 12, 90], ⟨179, true, (66521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [82, 3, 40, 109, 110, 101, 51], ⟨368, true, (12069/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [82, 30, 105, 60, 118, 55, 112], ⟨17, true, (98459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 31, 106, 61, 112, 103, 52], ⟨378, true, (105469/1000000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (105469/1000000)⟩, ⟨17, true, (98459/1000000)⟩, ⟨368, true, (12069/125000)⟩, ⟨179, true, (66521/500000)⟩, ⟨167, true, (102999/1000000)⟩, ⟨469, true, (18723/125000)⟩, ⟨456, true, (107573/1000000)⟩, ⟨369, false, (18617/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [81, 6, 48, 105, 23, 111, 109], ⟨269, true, (389137/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [81, 4, 102, 48, 20, 60, 101], ⟨457, true, (10741/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [82, 5, 103, 49, 50, 60, 75], ⟨567, true, (151043/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [83, 6, 104, 50, 57, 18, 53], ⟨578, true, (85653/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [83, 99, 102, 2, 34, 69, 124], ⟨27, true, (95543/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [84, 100, 103, 3, 86, 16], ⟨347, false, (526709/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [84, 99, 102, 12, 70, 35, 124], ⟨36, true, (47459/200000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [85, 100, 103, 13, 70, 28, 115], ⟨126, true, (245479/1000000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (245479/1000000)⟩, ⟨36, true, (47459/200000)⟩, ⟨347, false, (526709/1000000)⟩, ⟨27, true, (95543/500000)⟩, ⟨578, true, (85653/500000)⟩, ⟨567, true, (151043/1000000)⟩, ⟨457, true, (10741/62500)⟩, ⟨269, true, (389137/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [86, 101, 104, 14, 70, 118, 50], ⟨267, true, (85129/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [87, 102, 105, 15, 70, 53, 9], ⟨367, true, (526/3125)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [88, 103, 106, 16, 70, 61, 63], ⟨369, true, (97881/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [88, 14, 43, 109, 75, 130, 39], ⟨37, true, (22161/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [89, 15, 44, 110, 38, 68, 36], ⟨78, true, (43673/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [90, 16, 45, 111, 90], ⟨479, false, (347671/1000000)⟩⟩, ⟨.polynomial 67, [9, 129, 124], ⟨25, true, (188543/500000)⟩⟩, ⟨.polynomial 68, [8, 132, 120], ⟨34, true, (84659/200000)⟩⟩]
def state46 : List Endpoint := [⟨34, true, (84659/200000)⟩, ⟨25, true, (188543/500000)⟩, ⟨479, false, (347671/1000000)⟩, ⟨78, true, (43673/200000)⟩, ⟨37, true, (22161/100000)⟩, ⟨369, true, (97881/500000)⟩, ⟨367, true, (526/3125)⟩, ⟨267, true, (85129/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨34, true, (84659/200000)⟩, ⟨25, true, (188543/500000)⟩, ⟨479, false, (347671/1000000)⟩, ⟨78, true, (43673/200000)⟩, ⟨37, true, (22161/100000)⟩, ⟨369, true, (97881/500000)⟩, ⟨367, true, (526/3125)⟩, ⟨267, true, (85129/500000)⟩, ⟨126, true, (245479/1000000)⟩, ⟨347, false, (526709/1000000)⟩, ⟨578, true, (85653/500000)⟩, ⟨567, true, (151043/1000000)⟩, ⟨457, true, (10741/62500)⟩, ⟨269, true, (389137/1000000)⟩, ⟨378, true, (105469/1000000)⟩, ⟨17, true, (98459/1000000)⟩, ⟨368, true, (12069/125000)⟩, ⟨179, true, (66521/500000)⟩, ⟨167, true, (102999/1000000)⟩, ⟨469, true, (18723/125000)⟩, ⟨456, true, (107573/1000000)⟩, ⟨369, false, (18617/40000)⟩, ⟨136, false, (109993/250000)⟩, ⟨269, false, (617643/1000000)⟩, ⟨135, false, (681303/1000000)⟩, ⟨134, false, (161203/250000)⟩, ⟨236, true, (19137/125000)⟩, ⟨28, true, (119059/1000000)⟩, ⟨148, true, (195063/500000)⟩, ⟨349, false, (392959/500000)⟩, ⟨289, true, (392599/1000000)⟩, ⟨239, true, (193773/500000)⟩, ⟨49, true, (208653/500000)⟩, ⟨24, true, (16643/40000)⟩, ⟨789, true, (49081/500000)⟩, ⟨235, true, (110707/500000)⟩, ⟨248, true, (37181/250000)⟩, ⟨689, true, (152019/1000000)⟩, ⟨258, true, (13671/50000)⟩, ⟨237, true, (100773/500000)⟩, ⟨256, true, (48349/250000)⟩, ⟨357, true, (17387/100000)⟩, ⟨47, true, (144607/1000000)⟩, ⟨79, true, (13423/125000)⟩, ⟨137, true, (33877/200000)⟩, ⟨356, true, (120761/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (112209718259/200000000000)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (87790281741/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 34, 36, 39, 41, 46, 47, 49, 50, 52, 55, 57, 59, 60, 61, 62, 63, 64, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 107, [4, 88, 41], ⟨35, true, (3053/6250)⟩⟩, ⟨.polynomial 69, [43, 89, 13], ⟨45, true, (409463/1000000)⟩⟩, ⟨.polynomial 72, [90, 5, 12], ⟨58, true, (482671/1000000)⟩⟩, ⟨.polynomial 108, [6, 46, 37], ⟨89, true, (423911/1000000)⟩⟩, ⟨.polynomial 94, [89, 44, 24], ⟨245, true, (393969/1000000)⟩⟩, ⟨.polynomial 95, [90, 13, 77], ⟨124, true, (431479/1000000)⟩⟩, ⟨.polynomial 73, [91, 13, 76], ⟨247, true, (178129/500000)⟩⟩, ⟨.polynomial 96, [85, 52, 27], ⟨345, true, (160667/500000)⟩⟩]
def state47 : List Endpoint := [⟨345, true, (160667/500000)⟩, ⟨247, true, (178129/500000)⟩, ⟨124, true, (431479/1000000)⟩, ⟨245, true, (393969/1000000)⟩, ⟨89, true, (423911/1000000)⟩, ⟨58, true, (482671/1000000)⟩, ⟨45, true, (409463/1000000)⟩, ⟨35, true, (3053/6250)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 75, [86, 14, 78], ⟨347, true, (4429/12500)⟩⟩, ⟨.polynomial 76, [87, 14, 28], ⟨349, true, (219273/500000)⟩⟩, ⟨.polynomial 77, [54, 84, 27], ⟨139, true, (395427/1000000)⟩⟩, ⟨.polynomial 78, [23, 82, 79], ⟨145, true, (11183/31250)⟩⟩, ⟨.polynomial 109, [32, 81, 78], ⟨458, true, (293573/1000000)⟩⟩, ⟨.polynomial 80, [82, 32, 50], ⟨489, true, (394803/1000000)⟩⟩, ⟨.polynomial 81, [82, 25, 32], ⟨156, true, (173521/500000)⟩⟩, ⟨.polynomial 110, [48, 102, 108, 47, 78], ⟨14, true, (148817/1000000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (148817/1000000)⟩, ⟨156, true, (173521/500000)⟩, ⟨489, true, (394803/1000000)⟩, ⟨458, true, (293573/1000000)⟩, ⟨145, true, (11183/31250)⟩, ⟨139, true, (395427/1000000)⟩, ⟨349, true, (219273/500000)⟩, ⟨347, true, (4429/12500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 111, [109, 12, 43, 103, 79], ⟨18, true, (48479/500000)⟩⟩, ⟨.polynomial 4, [103, 101, 48, 53, 72], ⟨234, true, (140009/1000000)⟩⟩, ⟨.polynomial 83, [94, 34, 63, 93, 40], ⟨358, true, (60927/500000)⟩⟩, ⟨.polynomial 97, [94, 24, 8, 35, 41], ⟨389, true, (32039/250000)⟩⟩, ⟨.polynomial 118, [18, 105, 110, 15, 84], ⟨456, true, (1692/15625)⟩⟩, ⟨.polynomial 84, [52, 94, 103, 11, 78], ⟨359, true, (181511/1000000)⟩⟩, ⟨.polynomial 112, [104, 8, 52, 95, 79], ⟨589, true, (2626/15625)⟩⟩, ⟨.polynomial 99, [12, 24, 1, 116, 71, 72, 47], ⟨29, true, (152633/1000000)⟩⟩]
def state49 : List Endpoint := [⟨29, true, (152633/1000000)⟩, ⟨589, true, (2626/15625)⟩, ⟨359, true, (181511/1000000)⟩, ⟨456, true, (1692/15625)⟩, ⟨389, true, (32039/250000)⟩, ⟨358, true, (60927/500000)⟩, ⟨234, true, (140009/1000000)⟩, ⟨18, true, (48479/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [90, 24, 40, 22, 5, 114, 84], ⟨356, true, (123561/1000000)⟩⟩, ⟨.polynomial 17, [104, 113, 96, 24, 16, 114, 86], ⟨137, true, (3421/20000)⟩⟩, ⟨.polynomial 87, [93, 30, 15, 114, 4, 41, 50], ⟨79, true, (55229/500000)⟩⟩, ⟨.polynomial 89, [11, 68, 98, 26, 42, 19, 51], ⟨47, true, (30219/200000)⟩⟩, ⟨.polynomial 22, [23, 102, 101, 67, 110, 19, 85], ⟨357, true, (88373/500000)⟩⟩, ⟨.polynomial 100, [64, 101, 4, 23, 55, 17, 54], ⟨256, true, (9979/50000)⟩⟩, ⟨.polynomial 101, [69, 58, 44, 24, 116, 101, 55], ⟨278, true, (25741/125000)⟩⟩, ⟨.polynomial 27, [105, 25, 111, 110, 62, 102, 81], ⟨237, true, (201867/1000000)⟩⟩]
def state50 : List Endpoint := [⟨237, true, (201867/1000000)⟩, ⟨278, true, (25741/125000)⟩, ⟨256, true, (9979/50000)⟩, ⟨357, true, (88373/500000)⟩, ⟨47, true, (30219/200000)⟩, ⟨79, true, (55229/500000)⟩, ⟨137, true, (3421/20000)⟩, ⟨356, true, (123561/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 90, [65, 98, 117, 29, 122, 70, 83], ⟨26, true, (9409/40000)⟩⟩, ⟨.polynomial 113, [15, 10, 117, 14, 64, 20, 62], ⟨258, true, (282307/1000000)⟩⟩, ⟨.polynomial 102, [67, 51, 118, 49, 10, 105, 93], ⟨127, true, (82381/500000)⟩⟩, ⟨.polynomial 32, [35, 101, 33, 51, 34, 104, 89], ⟨68, true, (110801/500000)⟩⟩, ⟨.polynomial 33, [18, 73, 120, 52, 67, 105, 65], ⟨268, true, (791/5000)⟩⟩, ⟨.polynomial 34, [110, 0, 119, 106, 121, 103, 95], ⟨689, true, (76233/500000)⟩⟩, ⟨.polynomial 35, [26, 54, 114, 107, 117, 104, 92], ⟨168, true, (102503/500000)⟩⟩, ⟨.polynomial 115, [21, 1, 116, 52, 125, 58, 60], ⟨248, true, (3071/20000)⟩⟩]
def state51 : List Endpoint := [⟨248, true, (3071/20000)⟩, ⟨168, true, (102503/500000)⟩, ⟨689, true, (76233/500000)⟩, ⟨268, true, (791/5000)⟩, ⟨68, true, (110801/500000)⟩, ⟨127, true, (82381/500000)⟩, ⟨258, true, (282307/1000000)⟩, ⟨26, true, (9409/40000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨248, true, (3071/20000)⟩, ⟨168, true, (102503/500000)⟩, ⟨689, true, (76233/500000)⟩, ⟨68, true, (110801/500000)⟩, ⟨127, true, (82381/500000)⟩, ⟨258, true, (282307/1000000)⟩, ⟨26, true, (9409/40000)⟩, ⟨237, true, (201867/1000000)⟩, ⟨278, true, (25741/125000)⟩, ⟨256, true, (9979/50000)⟩, ⟨357, true, (88373/500000)⟩, ⟨47, true, (30219/200000)⟩, ⟨79, true, (55229/500000)⟩, ⟨137, true, (3421/20000)⟩, ⟨356, true, (123561/1000000)⟩, ⟨29, true, (152633/1000000)⟩, ⟨589, true, (2626/15625)⟩, ⟨359, true, (181511/1000000)⟩, ⟨456, true, (1692/15625)⟩, ⟨389, true, (32039/250000)⟩, ⟨358, true, (60927/500000)⟩, ⟨234, true, (140009/1000000)⟩, ⟨18, true, (48479/500000)⟩, ⟨14, true, (148817/1000000)⟩, ⟨156, true, (173521/500000)⟩, ⟨145, true, (11183/31250)⟩, ⟨349, true, (219273/500000)⟩, ⟨347, true, (4429/12500)⟩, ⟨345, true, (160667/500000)⟩, ⟨247, true, (178129/500000)⟩, ⟨124, true, (431479/1000000)⟩, ⟨245, true, (393969/1000000)⟩, ⟨58, true, (482671/1000000)⟩, ⟨34, true, (84659/200000)⟩, ⟨25, true, (188543/500000)⟩, ⟨479, false, (347671/1000000)⟩, ⟨78, true, (43673/200000)⟩, ⟨37, true, (22161/100000)⟩, ⟨267, true, (85129/500000)⟩, ⟨347, false, (526709/1000000)⟩, ⟨457, true, (10741/62500)⟩, ⟨17, true, (98459/1000000)⟩, ⟨179, true, (66521/500000)⟩, ⟨269, false, (617643/1000000)⟩, ⟨135, false, (681303/1000000)⟩, ⟨134, false, (161203/250000)⟩, ⟨148, true, (195063/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 37, 40, 41, 42, 43, 44, 47, 49, 52, 55, 57, 63, 64, 65, 68, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 116, [21, 65, 28, 79, 31, 74, 35], ⟨235, true, (228791/1000000)⟩⟩, ⟨.polynomial 91, [29, 43, 26, 75, 79, 66, 45], ⟨479, true, (84893/500000)⟩⟩, ⟨.polynomial 103, [48, 76, 77, 0, 78, 44, 47], ⟨789, true, (99943/1000000)⟩⟩, ⟨.polynomial 37, [9, 92, 87], ⟨24, true, (16849/40000)⟩⟩, ⟨.polynomial 104, [41, 91, 14], ⟨35, true, (122839/250000)⟩⟩, ⟨.polynomial 92, [42, 17, 79], ⟨39, true, (106267/250000)⟩⟩, ⟨.polynomial 40, [17, 93, 46], ⟨45, true, (415951/1000000)⟩⟩, ⟨.polynomial 41, [96, 10, 76], ⟨48, true, (203801/500000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (203801/500000)⟩, ⟨45, true, (415951/1000000)⟩, ⟨39, true, (106267/250000)⟩, ⟨35, true, (122839/250000)⟩, ⟨24, true, (16849/40000)⟩, ⟨789, true, (99943/1000000)⟩, ⟨479, true, (84893/500000)⟩, ⟨235, true, (228791/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 42, [19, 20, 6], ⟨49, true, (431339/1000000)⟩⟩, ⟨.polynomial 43, [45, 21, 6], ⟨89, true, (214383/500000)⟩⟩, ⟨.polynomial 44, [17, 89, 84], ⟨239, true, (387867/1000000)⟩⟩, ⟨.polynomial 45, [95, 20, 29], ⟨245, true, (100217/250000)⟩⟩, ⟨.polynomial 93, [94, 16, 80], ⟨125, true, (175381/500000)⟩⟩, ⟨.polynomial 49, [21, 92, 10], ⟨289, true, (398871/1000000)⟩⟩, ⟨.polynomial 50, [91, 28, 32], ⟨345, true, (324849/1000000)⟩⟩, ⟨.polynomial 105, [54, 89, 50], ⟨349, false, (39069/50000)⟩⟩]
def state53 : List Endpoint := [⟨349, false, (39069/50000)⟩, ⟨345, true, (324849/1000000)⟩, ⟨289, true, (398871/1000000)⟩, ⟨125, true, (175381/500000)⟩, ⟨245, true, (100217/250000)⟩, ⟨239, true, (387867/1000000)⟩, ⟨89, true, (214383/500000)⟩, ⟨49, true, (431339/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 119, [26, 29, 84], ⟨135, true, (110199/250000)⟩⟩, ⟨.polynomial 54, [89, 86, 18], ⟨148, true, (195503/500000)⟩⟩, ⟨.polynomial 55, [89, 16, 60], ⟨149, true, (98957/250000)⟩⟩, ⟨.polynomial 57, [15, 79], ⟨28, true, (30133/250000)⟩⟩, ⟨.polynomial 60, [9, 63], ⟨236, true, (153689/1000000)⟩⟩, ⟨.polynomial 106, [42], ⟨123, true, (140009/1000000)⟩⟩, ⟨.polynomial 62, [47], ⟨134, false, (20067/31250)⟩⟩, ⟨.polynomial 63, [8], ⟨135, false, (675151/1000000)⟩⟩]
def state54 : List Endpoint := [⟨135, false, (675151/1000000)⟩, ⟨134, false, (20067/31250)⟩, ⟨123, true, (140009/1000000)⟩, ⟨236, true, (153689/1000000)⟩, ⟨28, true, (30133/250000)⟩, ⟨149, true, (98957/250000)⟩, ⟨148, true, (195503/500000)⟩, ⟨135, true, (110199/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 63, [7], ⟨345, false, (139801/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [89, 109, 114, 31, 40, 82], ⟨269, false, (616843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [90, 110, 115, 32, 117, 4, 3], ⟨136, false, (437639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,9, false⟩, [91, 111, 116, 33, 21, 16, 11], ⟨369, false, (230589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [92, 112, 117, 34, 21, 16], ⟨456, true, (27523/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [93, 113, 118, 35, 20, 112], ⟨469, true, (37919/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [94, 114, 119, 36, 71, 34, 101], ⟨167, true, (6463/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [93, 105, 43, 68, 63, 51, 47], ⟨578, true, (34899/200000)⟩⟩]
def state55 : List Endpoint := [⟨578, true, (34899/200000)⟩, ⟨167, true, (6463/62500)⟩, ⟨469, true, (37919/250000)⟩, ⟨456, true, (27523/250000)⟩, ⟨369, false, (230589/500000)⟩, ⟨136, false, (437639/1000000)⟩, ⟨269, false, (616843/1000000)⟩, ⟨345, false, (139801/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [93, 72, 119, 43, 118, 13, 99], ⟨179, true, (26763/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [91, 4, 42, 117, 118, 109, 53], ⟨368, true, (96889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [82, 104, 72, 118, 113, 69], ⟨679, false, (7027/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [92, 33, 114, 64, 127, 58, 121], ⟨17, true, (24737/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [93, 34, 115, 65, 121, 112, 55], ⟨378, true, (13419/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [12, 8, 51, 114, 26, 120, 118], ⟨269, true, (39213/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [92, 5, 112, 51, 23, 63, 111], ⟨457, true, (173661/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [93, 6, 113, 52, 53, 63, 86], ⟨567, true, (152617/1000000)⟩⟩]
def state56 : List Endpoint := [⟨567, true, (152617/1000000)⟩, ⟨457, true, (173661/1000000)⟩, ⟨269, true, (39213/100000)⟩, ⟨378, true, (13419/125000)⟩, ⟨17, true, (24737/250000)⟩, ⟨679, false, (7027/31250)⟩, ⟨368, true, (96889/1000000)⟩, ⟨179, true, (26763/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [93, 108, 111, 1, 36, 74, 132], ⟨27, true, (3004/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [94, 109, 112, 2, 16, 18], ⟨347, false, (524607/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [94, 108, 111, 13, 75, 37, 132], ⟨36, true, (119611/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [95, 109, 112, 14, 73, 30, 123], ⟨126, true, (3847/15625)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,7, true⟩, [96, 110, 113, 15, 73, 126, 52], ⟨267, true, (10791/62500)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [97, 111, 114, 16, 72, 55, 8], ⟨367, true, (85419/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [98, 112, 115, 17, 72, 63, 65], ⟨369, true, (4023/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [98, 14, 45, 118, 80, 138, 41], ⟨37, true, (55967/250000)⟩⟩]
def state57 : List Endpoint := [⟨37, true, (55967/250000)⟩, ⟨369, true, (4023/20000)⟩, ⟨367, true, (85419/500000)⟩, ⟨267, true, (10791/62500)⟩, ⟨126, true, (3847/15625)⟩, ⟨36, true, (119611/500000)⟩, ⟨347, false, (524607/1000000)⟩, ⟨27, true, (3004/15625)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨37, true, (55967/250000)⟩, ⟨369, true, (4023/20000)⟩, ⟨367, true, (85419/500000)⟩, ⟨267, true, (10791/62500)⟩, ⟨126, true, (3847/15625)⟩, ⟨36, true, (119611/500000)⟩, ⟨347, false, (524607/1000000)⟩, ⟨27, true, (3004/15625)⟩, ⟨567, true, (152617/1000000)⟩, ⟨457, true, (173661/1000000)⟩, ⟨269, true, (39213/100000)⟩, ⟨378, true, (13419/125000)⟩, ⟨17, true, (24737/250000)⟩, ⟨679, false, (7027/31250)⟩, ⟨368, true, (96889/1000000)⟩, ⟨179, true, (26763/200000)⟩, ⟨578, true, (34899/200000)⟩, ⟨167, true, (6463/62500)⟩, ⟨469, true, (37919/250000)⟩, ⟨456, true, (27523/250000)⟩, ⟨369, false, (230589/500000)⟩, ⟨136, false, (437639/1000000)⟩, ⟨269, false, (616843/1000000)⟩, ⟨345, false, (139801/250000)⟩, ⟨135, false, (675151/1000000)⟩, ⟨134, false, (20067/31250)⟩, ⟨123, true, (140009/1000000)⟩, ⟨236, true, (153689/1000000)⟩, ⟨28, true, (30133/250000)⟩, ⟨148, true, (195503/500000)⟩, ⟨135, true, (110199/250000)⟩, ⟨349, false, (39069/50000)⟩, ⟨289, true, (398871/1000000)⟩, ⟨239, true, (387867/1000000)⟩, ⟨89, true, (214383/500000)⟩, ⟨49, true, (431339/1000000)⟩, ⟨48, true, (203801/500000)⟩, ⟨24, true, (16849/40000)⟩, ⟨789, true, (99943/1000000)⟩, ⟨479, true, (84893/500000)⟩, ⟨235, true, (228791/1000000)⟩, ⟨248, true, (3071/20000)⟩, ⟨689, true, (76233/500000)⟩, ⟨258, true, (282307/1000000)⟩, ⟨237, true, (201867/1000000)⟩, ⟨256, true, (9979/50000)⟩, ⟨357, true, (88373/500000)⟩, ⟨47, true, (30219/200000)⟩, ⟨79, true, (55229/500000)⟩, ⟨137, true, (3421/20000)⟩, ⟨356, true, (123561/1000000)⟩, ⟨18, true, (48479/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 37, 38, 39, 40, 44, 45, 46, 47, 48, 50, 53, 55, 57, 58, 59, 60, 61, 62, 70, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 15, 39, 76, 36, 51, 34], ⟨78, true, (279/1250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [57, 16, 40, 77, 83, 22, 21], ⟨367, false, (162477/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [58, 17, 41, 78, 58], ⟨479, false, (173449/500000)⟩⟩, ⟨.polynomial 67, [10, 95, 90], ⟨25, true, (23641/62500)⟩⟩, ⟨.polynomial 68, [9, 98, 86], ⟨34, true, (212611/500000)⟩⟩, ⟨.polynomial 107, [5, 97, 51], ⟨35, true, (246807/500000)⟩⟩, ⟨.polynomial 69, [53, 98, 15], ⟨45, true, (104439/250000)⟩⟩, ⟨.polynomial 72, [99, 6, 23], ⟨58, true, (98139/200000)⟩⟩]
def state58 : List Endpoint := [⟨58, true, (98139/200000)⟩, ⟨45, true, (104439/250000)⟩, ⟨35, true, (246807/500000)⟩, ⟨34, true, (212611/500000)⟩, ⟨25, true, (23641/62500)⟩, ⟨479, false, (173449/500000)⟩, ⟨367, false, (162477/500000)⟩, ⟨78, true, (279/1250)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 108, [7, 56, 46], ⟨89, true, (433601/1000000)⟩⟩, ⟨.polynomial 94, [98, 54, 28], ⟨245, true, (25167/62500)⟩⟩, ⟨.polynomial 95, [99, 14, 87], ⟨124, true, (27013/62500)⟩⟩, ⟨.polynomial 73, [100, 14, 86], ⟨247, true, (5604/15625)⟩⟩, ⟨.polynomial 96, [94, 62, 31], ⟨345, true, (326653/1000000)⟩⟩, ⟨.polynomial 75, [95, 15, 88], ⟨347, true, (178419/500000)⟩⟩, ⟨.polynomial 76, [96, 15, 32], ⟨349, true, (222913/500000)⟩⟩, ⟨.polynomial 77, [64, 94, 30], ⟨139, true, (79573/200000)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (79573/200000)⟩, ⟨349, true, (222913/500000)⟩, ⟨347, true, (178419/500000)⟩, ⟨345, true, (326653/1000000)⟩, ⟨247, true, (5604/15625)⟩, ⟨124, true, (27013/62500)⟩, ⟨245, true, (25167/62500)⟩, ⟨89, true, (433601/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 78, [25, 92, 89], ⟨145, true, (359661/1000000)⟩⟩, ⟨.polynomial 109, [36, 91, 88], ⟨458, true, (74023/250000)⟩⟩, ⟨.polynomial 80, [92, 36, 60], ⟨489, true, (198571/500000)⟩⟩, ⟨.polynomial 81, [92, 27, 36], ⟨156, true, (13961/40000)⟩⟩, ⟨.polynomial 110, [57, 111, 116, 55, 88], ⟨14, true, (76121/500000)⟩⟩, ⟨.polynomial 111, [117, 12, 49, 112, 89], ⟨18, true, (98951/1000000)⟩⟩, ⟨.polynomial 4, [112, 110, 55, 63, 82], ⟨234, true, (142209/1000000)⟩⟩, ⟨.polynomial 83, [53, 37, 73, 103, 44], ⟨358, true, (24769/200000)⟩⟩]
def state60 : List Endpoint := [⟨358, true, (24769/200000)⟩, ⟨234, true, (142209/1000000)⟩, ⟨18, true, (98951/1000000)⟩, ⟨14, true, (76121/500000)⟩, ⟨156, true, (13961/40000)⟩, ⟨489, true, (198571/500000)⟩, ⟨458, true, (74023/250000)⟩, ⟨145, true, (359661/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 97, [104, 25, 8, 38, 45], ⟨389, true, (32707/250000)⟩⟩, ⟨.polynomial 118, [18, 114, 119, 15, 94], ⟨456, true, (110579/1000000)⟩⟩, ⟨.polynomial 120, [122, 10, 117, 52, 87], ⟨13, true, (93009/1000000)⟩⟩, ⟨.polynomial 84, [60, 105, 113, 12, 89], ⟨359, true, (183873/1000000)⟩⟩, ⟨.polynomial 112, [114, 9, 60, 106, 90], ⟨589, true, (4237/25000)⟩⟩, ⟨.polynomial 99, [13, 25, 1, 125, 83, 84, 53], ⟨29, true, (391/2500)⟩⟩, ⟨.polynomial 85, [101, 25, 44, 23, 6, 124, 95], ⟨356, true, (125349/1000000)⟩⟩, ⟨.polynomial 17, [114, 123, 107, 25, 17, 124, 97], ⟨137, true, (86041/500000)⟩⟩]
def state61 : List Endpoint := [⟨137, true, (86041/500000)⟩, ⟨356, true, (125349/1000000)⟩, ⟨29, true, (391/2500)⟩, ⟨589, true, (4237/25000)⟩, ⟨359, true, (183873/1000000)⟩, ⟨13, true, (93009/1000000)⟩, ⟨456, true, (110579/1000000)⟩, ⟨389, true, (32707/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 87, [104, 32, 16, 124, 4, 44, 56], ⟨79, true, (112589/1000000)⟩⟩, ⟨.polynomial 89, [12, 79, 109, 27, 45, 20, 57], ⟨47, true, (77861/500000)⟩⟩, ⟨.polynomial 22, [24, 113, 112, 78, 120, 20, 96], ⟨357, true, (178513/1000000)⟩⟩, ⟨.polynomial 100, [75, 112, 4, 24, 62, 18, 60], ⟨256, true, (3181/15625)⟩⟩, ⟨.polynomial 101, [80, 65, 47, 25, 126, 112, 61], ⟨278, true, (104321/500000)⟩⟩, ⟨.polynomial 27, [116, 26, 121, 120, 70, 113, 93], ⟨237, true, (202037/1000000)⟩⟩, ⟨.polynomial 90, [75, 109, 127, 30, 132, 81, 95], ⟨26, true, (59913/250000)⟩⟩, ⟨.polynomial 113, [16, 10, 127, 15, 72, 21, 70], ⟨258, true, (35977/125000)⟩⟩]
def state62 : List Endpoint := [⟨258, true, (35977/125000)⟩, ⟨26, true, (59913/250000)⟩, ⟨237, true, (202037/1000000)⟩, ⟨278, true, (104321/500000)⟩, ⟨256, true, (3181/15625)⟩, ⟨357, true, (178513/1000000)⟩, ⟨47, true, (77861/500000)⟩, ⟨79, true, (112589/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨258, true, (35977/125000)⟩, ⟨26, true, (59913/250000)⟩, ⟨237, true, (202037/1000000)⟩, ⟨278, true, (104321/500000)⟩, ⟨256, true, (3181/15625)⟩, ⟨357, true, (178513/1000000)⟩, ⟨47, true, (77861/500000)⟩, ⟨79, true, (112589/1000000)⟩, ⟨137, true, (86041/500000)⟩, ⟨356, true, (125349/1000000)⟩, ⟨29, true, (391/2500)⟩, ⟨589, true, (4237/25000)⟩, ⟨359, true, (183873/1000000)⟩, ⟨13, true, (93009/1000000)⟩, ⟨456, true, (110579/1000000)⟩, ⟨389, true, (32707/250000)⟩, ⟨358, true, (24769/200000)⟩, ⟨234, true, (142209/1000000)⟩, ⟨18, true, (98951/1000000)⟩, ⟨14, true, (76121/500000)⟩, ⟨156, true, (13961/40000)⟩, ⟨145, true, (359661/1000000)⟩, ⟨349, true, (222913/500000)⟩, ⟨347, true, (178419/500000)⟩, ⟨345, true, (326653/1000000)⟩, ⟨247, true, (5604/15625)⟩, ⟨124, true, (27013/62500)⟩, ⟨245, true, (25167/62500)⟩, ⟨58, true, (98139/200000)⟩, ⟨45, true, (104439/250000)⟩, ⟨35, true, (246807/500000)⟩, ⟨34, true, (212611/500000)⟩, ⟨25, true, (23641/62500)⟩, ⟨479, false, (173449/500000)⟩, ⟨367, false, (162477/500000)⟩, ⟨78, true, (279/1250)⟩, ⟨37, true, (55967/250000)⟩, ⟨267, true, (10791/62500)⟩, ⟨347, false, (524607/1000000)⟩, ⟨457, true, (173661/1000000)⟩, ⟨269, true, (39213/100000)⟩, ⟨17, true, (24737/250000)⟩, ⟨679, false, (7027/31250)⟩, ⟨368, true, (96889/1000000)⟩, ⟨179, true, (26763/200000)⟩, ⟨469, true, (37919/250000)⟩, ⟨369, false, (230589/500000)⟩, ⟨269, false, (616843/1000000)⟩, ⟨345, false, (139801/250000)⟩, ⟨135, false, (675151/1000000)⟩, ⟨134, false, (20067/31250)⟩, ⟨148, true, (195503/500000)⟩, ⟨135, true, (110199/250000)⟩, ⟨349, false, (39069/50000)⟩, ⟨239, true, (387867/1000000)⟩, ⟨24, true, (16849/40000)⟩, ⟨689, true, (76233/500000)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 46, 49, 50, 52, 53, 54, 55, 58, 60, 62, 63, 64, 65, 69, 70, 71, 73, 77, 82, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 102, [55, 44, 93, 41, 10, 81, 69], ⟨127, true, (166793/1000000)⟩⟩, ⟨.polynomial 32, [32, 77, 30, 44, 31, 80, 49], ⟨68, true, (225191/1000000)⟩⟩, ⟨.polynomial 33, [19, 58, 95, 45, 56, 81, 55], ⟨268, true, (79983/500000)⟩⟩, ⟨.polynomial 34, [86, 0, 94, 82, 96, 79, 71], ⟨689, true, (2386/15625)⟩⟩, ⟨.polynomial 35, [25, 47, 56, 83, 92, 80, 52], ⟨168, true, (103259/500000)⟩⟩, ⟨.polynomial 115, [22, 1, 91, 45, 100, 50, 51], ⟨248, true, (627/4000)⟩⟩, ⟨.polynomial 116, [23, 81, 30, 95, 33, 90, 39], ⟨235, true, (233649/1000000)⟩⟩, ⟨.polynomial 91, [31, 51, 28, 91, 95, 82, 56], ⟨479, true, (43251/250000)⟩⟩]
def state63 : List Endpoint := [⟨479, true, (43251/250000)⟩, ⟨235, true, (233649/1000000)⟩, ⟨248, true, (627/4000)⟩, ⟨168, true, (103259/500000)⟩, ⟨689, true, (2386/15625)⟩, ⟨268, true, (79983/500000)⟩, ⟨68, true, (225191/1000000)⟩, ⟨127, true, (166793/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 103, [59, 92, 93, 0, 94, 52, 58], ⟨789, true, (12633/125000)⟩⟩, ⟨.polynomial 37, [10, 108, 103], ⟨24, true, (106413/250000)⟩⟩, ⟨.polynomial 104, [46, 107, 15], ⟨35, true, (495381/1000000)⟩⟩, ⟨.polynomial 92, [47, 18, 95], ⟨39, true, (429457/1000000)⟩⟩, ⟨.polynomial 40, [18, 109, 51], ⟨45, true, (422383/1000000)⟩⟩, ⟨.polynomial 41, [112, 11, 92], ⟨48, true, (411191/1000000)⟩⟩, ⟨.polynomial 42, [20, 21, 6], ⟨49, true, (88263/200000)⟩⟩, ⟨.polynomial 43, [50, 22, 6], ⟨89, true, (436853/1000000)⟩⟩]
def state64 : List Endpoint := [⟨89, true, (436853/1000000)⟩, ⟨49, true, (88263/200000)⟩, ⟨48, true, (411191/1000000)⟩, ⟨45, true, (422383/1000000)⟩, ⟨39, true, (429457/1000000)⟩, ⟨35, true, (495381/1000000)⟩, ⟨24, true, (106413/250000)⟩, ⟨789, true, (12633/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 44, [18, 105, 100], ⟨239, true, (388037/1000000)⟩⟩, ⟨.polynomial 45, [111, 21, 31], ⟨245, true, (407163/1000000)⟩⟩, ⟨.polynomial 93, [110, 17, 96], ⟨125, true, (352793/1000000)⟩⟩, ⟨.polynomial 49, [22, 108, 10], ⟨289, true, (201353/500000)⟩⟩, ⟨.polynomial 50, [107, 29, 34], ⟨345, true, (10279/31250)⟩⟩, ⟨.polynomial 105, [59, 105, 54], ⟨349, false, (155701/200000)⟩⟩, ⟨.polynomial 119, [27, 30, 100], ⟨135, true, (88719/200000)⟩⟩, ⟨.polynomial 121, [57, 107, 65], ⟨369, false, (228409/500000)⟩⟩]
def state65 : List Endpoint := [⟨369, false, (228409/500000)⟩, ⟨135, true, (88719/200000)⟩, ⟨349, false, (155701/200000)⟩, ⟨345, true, (10279/31250)⟩, ⟨289, true, (201353/500000)⟩, ⟨125, true, (352793/1000000)⟩, ⟨245, true, (407163/1000000)⟩, ⟨239, true, (388037/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 54, [106, 103, 19], ⟨148, true, (196259/500000)⟩⟩, ⟨.polynomial 55, [106, 17, 69], ⟨149, true, (399819/1000000)⟩⟩, ⟨.polynomial 57, [16, 96], ⟨28, true, (121799/1000000)⟩⟩, ⟨.polynomial 60, [10, 74], ⟨236, true, (7703/50000)⟩⟩, ⟨.polynomial 106, [45], ⟨123, true, (142209/1000000)⟩⟩, ⟨.polynomial 62, [50], ⟨134, false, (640339/1000000)⟩⟩, ⟨.polynomial 63, [9], ⟨135, false, (20971/31250)⟩⟩, ⟨.polynomial 63, [8], ⟨345, false, (111281/200000)⟩⟩]
def state66 : List Endpoint := [⟨345, false, (111281/200000)⟩, ⟨135, false, (20971/31250)⟩, ⟨134, false, (640339/1000000)⟩, ⟨123, true, (142209/1000000)⟩, ⟨236, true, (7703/50000)⟩, ⟨28, true, (121799/1000000)⟩, ⟨149, true, (399819/1000000)⟩, ⟨148, true, (196259/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [106, 126, 131, 33, 42, 99], ⟨269, false, (123267/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [107, 127, 132, 34, 46, 4, 3], ⟨136, false, (436023/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [108, 128, 133, 35, 21, 16], ⟨456, true, (1747/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [109, 129, 134, 36, 20, 128], ⟨469, true, (7651/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [110, 130, 135, 37, 77, 35, 117], ⟨167, true, (103747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [109, 121, 44, 73, 65, 53, 48], ⟨578, true, (177131/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [109, 77, 135, 44, 134, 12, 115], ⟨179, true, (134353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [107, 4, 43, 133, 134, 125, 55], ⟨368, true, (97157/1000000)⟩⟩]
def state67 : List Endpoint := [⟨368, true, (97157/1000000)⟩, ⟨179, true, (134353/1000000)⟩, ⟨578, true, (177131/1000000)⟩, ⟨167, true, (103747/1000000)⟩, ⟨469, true, (7651/50000)⟩, ⟨456, true, (1747/15625)⟩, ⟨136, false, (436023/1000000)⟩, ⟨269, false, (123267/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨368, true, (97157/1000000)⟩, ⟨179, true, (134353/1000000)⟩, ⟨578, true, (177131/1000000)⟩, ⟨167, true, (103747/1000000)⟩, ⟨469, true, (7651/50000)⟩, ⟨456, true, (1747/15625)⟩, ⟨136, false, (436023/1000000)⟩, ⟨269, false, (123267/200000)⟩, ⟨345, false, (111281/200000)⟩, ⟨135, false, (20971/31250)⟩, ⟨134, false, (640339/1000000)⟩, ⟨123, true, (142209/1000000)⟩, ⟨236, true, (7703/50000)⟩, ⟨28, true, (121799/1000000)⟩, ⟨148, true, (196259/500000)⟩, ⟨369, false, (228409/500000)⟩, ⟨135, true, (88719/200000)⟩, ⟨349, false, (155701/200000)⟩, ⟨345, true, (10279/31250)⟩, ⟨289, true, (201353/500000)⟩, ⟨125, true, (352793/1000000)⟩, ⟨239, true, (388037/1000000)⟩, ⟨89, true, (436853/1000000)⟩, ⟨49, true, (88263/200000)⟩, ⟨48, true, (411191/1000000)⟩, ⟨39, true, (429457/1000000)⟩, ⟨35, true, (495381/1000000)⟩, ⟨24, true, (106413/250000)⟩, ⟨789, true, (12633/125000)⟩, ⟨479, true, (43251/250000)⟩, ⟨235, true, (233649/1000000)⟩, ⟨248, true, (627/4000)⟩, ⟨689, true, (2386/15625)⟩, ⟨258, true, (35977/125000)⟩, ⟨237, true, (202037/1000000)⟩, ⟨256, true, (3181/15625)⟩, ⟨357, true, (178513/1000000)⟩, ⟨47, true, (77861/500000)⟩, ⟨79, true, (112589/1000000)⟩, ⟨137, true, (86041/500000)⟩, ⟨356, true, (125349/1000000)⟩, ⟨359, true, (183873/1000000)⟩, ⟨13, true, (93009/1000000)⟩, ⟨389, true, (32707/250000)⟩, ⟨18, true, (98951/1000000)⟩, ⟨14, true, (76121/500000)⟩, ⟨156, true, (13961/40000)⟩, ⟨145, true, (359661/1000000)⟩, ⟨349, true, (222913/500000)⟩, ⟨347, true, (178419/500000)⟩, ⟨247, true, (5604/15625)⟩, ⟨124, true, (27013/62500)⟩, ⟨34, true, (212611/500000)⟩, ⟨25, true, (23641/62500)⟩, ⟨479, false, (173449/500000)⟩, ⟨267, true, (10791/62500)⟩, ⟨569, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (9315928507/62500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 40, 42, 44, 45, 46, 47, 48, 49, 52, 53, 55, 58, 59, 60, 61, 62, 63, 65, 66, 71, 72, 73, 77, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 7,9, false⟩, [57, 79, 55, 93, 88, 54], ⟨679, false, (56083/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [67, 30, 89, 51, 101, 46, 96], ⟨17, true, (99313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 31, 90, 52, 96, 87, 45], ⟨378, true, (108547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [11, 8, 43, 89, 37, 53, 94], ⟨267, true, (87379/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [12, 9, 44, 90, 25, 96, 94], ⟨269, true, (394403/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [68, 6, 88, 44, 23, 52, 87], ⟨457, true, (174879/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [69, 7, 89, 45, 46, 52, 62], ⟨567, true, (153233/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [69, 84, 87, 1, 34, 60, 107], ⟨27, true, (48291/250000)⟩⟩]
def state68 : List Endpoint := [⟨27, true, (48291/250000)⟩, ⟨567, true, (153233/1000000)⟩, ⟨457, true, (174879/1000000)⟩, ⟨269, true, (394403/1000000)⟩, ⟨267, true, (87379/500000)⟩, ⟨378, true, (108547/1000000)⟩, ⟨17, true, (99313/1000000)⟩, ⟨679, false, (56083/250000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [70, 85, 88, 2, 16, 18], ⟨347, false, (522933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [70, 84, 87, 14, 61, 35, 108], ⟨36, true, (240417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [71, 85, 88, 15, 61, 30, 99], ⟨126, true, (123381/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [72, 86, 89, 16, 60, 47, 8], ⟨367, true, (172413/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [73, 87, 90, 17, 60, 53, 55], ⟨369, true, (40937/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [73, 14, 42, 93, 65, 55, 38], ⟨37, true, (112673/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 15, 43, 94, 38, 58, 36], ⟨78, true, (113423/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,6, true⟩, [75, 16, 44, 95, 101, 21, 30], ⟨367, false, (321791/1000000)⟩⟩]
def state69 : List Endpoint := [⟨367, false, (321791/1000000)⟩, ⟨78, true, (113423/500000)⟩, ⟨37, true, (112673/500000)⟩, ⟨369, true, (40937/200000)⟩, ⟨367, true, (172413/1000000)⟩, ⟨126, true, (123381/500000)⟩, ⟨36, true, (240417/1000000)⟩, ⟨347, false, (522933/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [76, 17, 45, 96, 76], ⟨479, false, (8659/25000)⟩⟩, ⟨.polynomial 67, [9, 113, 108], ⟨25, true, (94791/250000)⟩⟩, ⟨.polynomial 68, [8, 116, 104], ⟨34, true, (426417/1000000)⟩⟩, ⟨.polynomial 107, [5, 115, 55], ⟨35, true, (496859/1000000)⟩⟩, ⟨.polynomial 69, [57, 116, 14], ⟨45, true, (423601/1000000)⟩⟩, ⟨.polynomial 72, [117, 6, 23], ⟨58, true, (496977/1000000)⟩⟩, ⟨.polynomial 108, [7, 60, 50], ⟨89, true, (440499/1000000)⟩⟩, ⟨.polynomial 94, [116, 58, 28], ⟨245, true, (51049/125000)⟩⟩]
def state70 : List Endpoint := [⟨245, true, (51049/125000)⟩, ⟨89, true, (440499/1000000)⟩, ⟨58, true, (496977/1000000)⟩, ⟨45, true, (423601/1000000)⟩, ⟨35, true, (496859/1000000)⟩, ⟨34, true, (426417/1000000)⟩, ⟨25, true, (94791/250000)⟩, ⟨479, false, (8659/25000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 95, [117, 13, 105], ⟨124, true, (216381/500000)⟩⟩, ⟨.polynomial 73, [118, 21, 104], ⟨247, true, (180379/500000)⟩⟩, ⟨.polynomial 96, [112, 66, 31], ⟨345, true, (330157/1000000)⟩⟩, ⟨.polynomial 75, [113, 15, 106], ⟨347, true, (358413/1000000)⟩⟩, ⟨.polynomial 76, [114, 15, 32], ⟨349, true, (90141/200000)⟩⟩, ⟨.polynomial 77, [68, 112, 30], ⟨139, true, (79887/200000)⟩⟩, ⟨.polynomial 78, [24, 110, 107], ⟨145, true, (360879/1000000)⟩⟩, ⟨.polynomial 109, [36, 109, 106], ⟨458, true, (18613/62500)⟩⟩]
def state71 : List Endpoint := [⟨458, true, (18613/62500)⟩, ⟨145, true, (360879/1000000)⟩, ⟨139, true, (79887/200000)⟩, ⟨349, true, (90141/200000)⟩, ⟨347, true, (358413/1000000)⟩, ⟨345, true, (330157/1000000)⟩, ⟨247, true, (180379/500000)⟩, ⟨124, true, (216381/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨458, true, (18613/62500)⟩, ⟨145, true, (360879/1000000)⟩, ⟨139, true, (79887/200000)⟩, ⟨349, true, (90141/200000)⟩, ⟨347, true, (358413/1000000)⟩, ⟨345, true, (330157/1000000)⟩, ⟨247, true, (180379/500000)⟩, ⟨124, true, (216381/500000)⟩, ⟨245, true, (51049/125000)⟩, ⟨89, true, (440499/1000000)⟩, ⟨58, true, (496977/1000000)⟩, ⟨45, true, (423601/1000000)⟩, ⟨35, true, (496859/1000000)⟩, ⟨34, true, (426417/1000000)⟩, ⟨25, true, (94791/250000)⟩, ⟨479, false, (8659/25000)⟩, ⟨367, false, (321791/1000000)⟩, ⟨78, true, (113423/500000)⟩, ⟨37, true, (112673/500000)⟩, ⟨369, true, (40937/200000)⟩, ⟨347, false, (522933/1000000)⟩, ⟨567, true, (153233/1000000)⟩, ⟨457, true, (174879/1000000)⟩, ⟨269, true, (394403/1000000)⟩, ⟨378, true, (108547/1000000)⟩, ⟨17, true, (99313/1000000)⟩, ⟨679, false, (56083/250000)⟩, ⟨368, true, (97157/1000000)⟩, ⟨179, true, (134353/1000000)⟩, ⟨167, true, (103747/1000000)⟩, ⟨469, true, (7651/50000)⟩, ⟨136, false, (436023/1000000)⟩, ⟨269, false, (123267/200000)⟩, ⟨345, false, (111281/200000)⟩, ⟨135, false, (20971/31250)⟩, ⟨134, false, (640339/1000000)⟩, ⟨123, true, (142209/1000000)⟩, ⟨236, true, (7703/50000)⟩, ⟨28, true, (121799/1000000)⟩, ⟨148, true, (196259/500000)⟩, ⟨369, false, (228409/500000)⟩, ⟨135, true, (88719/200000)⟩, ⟨349, false, (155701/200000)⟩, ⟨289, true, (201353/500000)⟩, ⟨239, true, (388037/1000000)⟩, ⟨49, true, (88263/200000)⟩, ⟨24, true, (106413/250000)⟩, ⟨235, true, (233649/1000000)⟩, ⟨248, true, (627/4000)⟩, ⟨689, true, (2386/15625)⟩, ⟨258, true, (35977/125000)⟩, ⟨237, true, (202037/1000000)⟩, ⟨357, true, (178513/1000000)⟩, ⟨356, true, (125349/1000000)⟩, ⟨569, true, (60987/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 55, 59, 62, 63, 64, 65, 66, 68, 72, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 80, [75, 30, 49], ⟨489, true, (99681/250000)⟩⟩, ⟨.polynomial 81, [75, 22, 30], ⟨156, true, (17499/50000)⟩⟩, ⟨.polynomial 110, [48, 93, 98, 47, 71], ⟨14, true, (77407/500000)⟩⟩, ⟨.polynomial 111, [99, 12, 41, 94, 72], ⟨18, true, (100409/1000000)⟩⟩, ⟨.polynomial 4, [94, 92, 48, 52, 65], ⟨234, true, (71831/500000)⟩⟩, ⟨.polynomial 83, [46, 32, 58, 86, 36], ⟨358, true, (6279/50000)⟩⟩, ⟨.polynomial 97, [87, 25, 8, 33, 37], ⟨389, true, (132661/1000000)⟩⟩, ⟨.polynomial 118, [18, 96, 101, 15, 77], ⟨456, true, (56069/500000)⟩⟩]
def state72 : List Endpoint := [⟨456, true, (56069/500000)⟩, ⟨389, true, (132661/1000000)⟩, ⟨358, true, (6279/50000)⟩, ⟨234, true, (71831/500000)⟩, ⟨18, true, (100409/1000000)⟩, ⟨14, true, (77407/500000)⟩, ⟨156, true, (17499/50000)⟩, ⟨489, true, (99681/250000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 120, [104, 10, 99, 44, 70], ⟨13, true, (93661/1000000)⟩⟩, ⟨.polynomial 122, [45, 48, 16, 90, 44], ⟨128, true, (18753/125000)⟩⟩, ⟨.polynomial 84, [54, 89, 96, 13, 73], ⟨359, true, (185451/1000000)⟩⟩, ⟨.polynomial 112, [97, 10, 54, 90, 74], ⟨589, true, (34079/200000)⟩⟩, ⟨.polynomial 99, [14, 26, 1, 108, 67, 68, 46], ⟨29, true, (31799/200000)⟩⟩, ⟨.polynomial 85, [85, 26, 40, 24, 7, 107, 79], ⟨356, true, (126653/1000000)⟩⟩, ⟨.polynomial 17, [98, 106, 91, 26, 18, 107, 81], ⟨137, true, (172731/1000000)⟩⟩, ⟨.polynomial 87, [88, 33, 17, 107, 4, 40, 49], ⟨79, true, (114029/1000000)⟩⟩]
def state73 : List Endpoint := [⟨79, true, (114029/1000000)⟩, ⟨137, true, (172731/1000000)⟩, ⟨356, true, (126653/1000000)⟩, ⟨29, true, (31799/200000)⟩, ⟨589, true, (34079/200000)⟩, ⟨359, true, (185451/1000000)⟩, ⟨128, true, (18753/125000)⟩, ⟨13, true, (93661/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 89, [13, 68, 93, 28, 41, 21, 50], ⟨47, true, (158899/1000000)⟩⟩, ⟨.polynomial 22, [25, 97, 96, 68, 103, 21, 80], ⟨357, true, (44911/250000)⟩⟩, ⟨.polynomial 100, [65, 96, 4, 25, 55, 19, 53], ⟨256, true, (103177/500000)⟩⟩, ⟨.polynomial 101, [70, 58, 43, 26, 109, 96, 54], ⟨278, true, (26339/125000)⟩⟩, ⟨.polynomial 27, [100, 27, 105, 104, 64, 97, 77], ⟨237, true, (40431/200000)⟩⟩, ⟨.polynomial 90, [67, 93, 110, 31, 115, 71, 79], ⟨26, true, (242907/1000000)⟩⟩, ⟨.polynomial 113, [17, 10, 110, 16, 66, 22, 64], ⟨258, true, (291831/1000000)⟩⟩, ⟨.polynomial 102, [69, 51, 111, 48, 10, 100, 88], ⟨127, true, (84183/500000)⟩⟩]
def state74 : List Endpoint := [⟨127, true, (84183/500000)⟩, ⟨258, true, (291831/1000000)⟩, ⟨26, true, (242907/1000000)⟩, ⟨237, true, (40431/200000)⟩, ⟨278, true, (26339/125000)⟩, ⟨256, true, (103177/500000)⟩, ⟨357, true, (44911/250000)⟩, ⟨47, true, (158899/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 32, [37, 96, 35, 51, 36, 99, 57], ⟨68, true, (228287/1000000)⟩⟩, ⟨.polynomial 33, [20, 74, 113, 52, 69, 100, 67], ⟨268, true, (20143/125000)⟩⟩, ⟨.polynomial 34, [105, 0, 112, 101, 114, 98, 90], ⟨689, true, (76431/500000)⟩⟩, ⟨.polynomial 35, [28, 54, 68, 102, 111, 99, 60], ⟨168, true, (208411/1000000)⟩⟩, ⟨.polynomial 115, [23, 1, 110, 51, 118, 58, 68], ⟨248, true, (79759/500000)⟩⟩, ⟨.polynomial 116, [24, 100, 34, 114, 37, 109, 44], ⟨235, true, (236879/1000000)⟩⟩, ⟨.polynomial 91, [35, 58, 31, 110, 114, 101, 64], ⟨479, true, (43797/250000)⟩⟩, ⟨.polynomial 103, [70, 111, 112, 0, 113, 59, 66], ⟨789, true, (101963/1000000)⟩⟩]
def state75 : List Endpoint := [⟨789, true, (101963/1000000)⟩, ⟨479, true, (43797/250000)⟩, ⟨235, true, (236879/1000000)⟩, ⟨248, true, (79759/500000)⟩, ⟨168, true, (208411/1000000)⟩, ⟨689, true, (76431/500000)⟩, ⟨268, true, (20143/125000)⟩, ⟨68, true, (228287/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨789, true, (101963/1000000)⟩, ⟨479, true, (43797/250000)⟩, ⟨235, true, (236879/1000000)⟩, ⟨248, true, (79759/500000)⟩, ⟨168, true, (208411/1000000)⟩, ⟨689, true, (76431/500000)⟩, ⟨68, true, (228287/1000000)⟩, ⟨127, true, (84183/500000)⟩, ⟨258, true, (291831/1000000)⟩, ⟨26, true, (242907/1000000)⟩, ⟨237, true, (40431/200000)⟩, ⟨278, true, (26339/125000)⟩, ⟨256, true, (103177/500000)⟩, ⟨357, true, (44911/250000)⟩, ⟨47, true, (158899/1000000)⟩, ⟨79, true, (114029/1000000)⟩, ⟨137, true, (172731/1000000)⟩, ⟨356, true, (126653/1000000)⟩, ⟨29, true, (31799/200000)⟩, ⟨589, true, (34079/200000)⟩, ⟨359, true, (185451/1000000)⟩, ⟨128, true, (18753/125000)⟩, ⟨13, true, (93661/1000000)⟩, ⟨456, true, (56069/500000)⟩, ⟨389, true, (132661/1000000)⟩, ⟨358, true, (6279/50000)⟩, ⟨234, true, (71831/500000)⟩, ⟨18, true, (100409/1000000)⟩, ⟨14, true, (77407/500000)⟩, ⟨156, true, (17499/50000)⟩, ⟨145, true, (360879/1000000)⟩, ⟨349, true, (90141/200000)⟩, ⟨347, true, (358413/1000000)⟩, ⟨247, true, (180379/500000)⟩, ⟨124, true, (216381/500000)⟩, ⟨58, true, (496977/1000000)⟩, ⟨34, true, (426417/1000000)⟩, ⟨25, true, (94791/250000)⟩, ⟨479, false, (8659/25000)⟩, ⟨367, false, (321791/1000000)⟩, ⟨78, true, (113423/500000)⟩, ⟨37, true, (112673/500000)⟩, ⟨347, false, (522933/1000000)⟩, ⟨457, true, (174879/1000000)⟩, ⟨17, true, (99313/1000000)⟩, ⟨679, false, (56083/250000)⟩, ⟨179, true, (134353/1000000)⟩, ⟨269, false, (123267/200000)⟩, ⟨569, true, (60987/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 36, 38, 39, 42, 45, 46, 47, 48, 49, 50, 52, 54, 57, 58, 60, 64, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 37, [9, 88, 83], ⟨24, true, (428907/1000000)⟩⟩, ⟨.polynomial 104, [42, 87, 14], ⟨35, true, (49799/100000)⟩⟩, ⟨.polynomial 92, [43, 17, 76], ⟨39, true, (3459/8000)⟩⟩, ⟨.polynomial 40, [17, 89, 46], ⟨45, true, (213389/500000)⟩⟩, ⟨.polynomial 41, [92, 10, 73], ⟨48, true, (414287/1000000)⟩⟩, ⟨.polynomial 42, [19, 20, 6], ⟨49, true, (112029/250000)⟩⟩, ⟨.polynomial 43, [46, 21, 6], ⟨89, true, (221419/500000)⟩⟩, ⟨.polynomial 44, [17, 86, 81], ⟨239, true, (77631/200000)⟩⟩]
def state76 : List Endpoint := [⟨239, true, (77631/200000)⟩, ⟨89, true, (221419/500000)⟩, ⟨49, true, (112029/250000)⟩, ⟨48, true, (414287/1000000)⟩, ⟨45, true, (213389/500000)⟩, ⟨39, true, (3459/8000)⟩, ⟨35, true, (49799/100000)⟩, ⟨24, true, (428907/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 45, [91, 20, 31], ⟨245, true, (102873/250000)⟩⟩, ⟨.polynomial 93, [90, 16, 77], ⟨125, true, (177183/500000)⟩⟩, ⟨.polynomial 49, [21, 89, 10], ⟨289, true, (16227/40000)⟩⟩, ⟨.polynomial 50, [88, 28, 34], ⟨345, true, (331791/1000000)⟩⟩, ⟨.polynomial 105, [54, 86, 50], ⟨349, false, (776293/1000000)⟩⟩, ⟨.polynomial 119, [26, 29, 81], ⟨135, true, (3563/8000)⟩⟩, ⟨.polynomial 121, [53, 88, 59], ⟨369, false, (453123/1000000)⟩⟩, ⟨.polynomial 54, [87, 84, 19], ⟨148, true, (394411/1000000)⟩⟩]
def state77 : List Endpoint := [⟨148, true, (394411/1000000)⟩, ⟨369, false, (453123/1000000)⟩, ⟨135, true, (3563/8000)⟩, ⟨349, false, (776293/1000000)⟩, ⟨345, true, (331791/1000000)⟩, ⟨289, true, (16227/40000)⟩, ⟨125, true, (177183/500000)⟩, ⟨245, true, (102873/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 55, [87, 17, 62], ⟨149, true, (402541/1000000)⟩⟩, ⟨.polynomial 57, [16, 77], ⟨28, true, (122731/1000000)⟩⟩, ⟨.polynomial 60, [10, 65], ⟨236, true, (1543/10000)⟩⟩, ⟨.polynomial 106, [45], ⟨123, true, (71831/500000)⟩⟩, ⟨.polynomial 62, [50], ⟨134, false, (639121/1000000)⟩⟩, ⟨.polynomial 63, [9], ⟨135, false, (668209/1000000)⟩⟩, ⟨.polynomial 63, [8], ⟨345, false, (4437/8000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,9, false⟩, [87, 106, 111, 32, 41, 80], ⟨269, false, (123197/200000)⟩⟩]
def state78 : List Endpoint := [⟨269, false, (123197/200000)⟩, ⟨345, false, (4437/8000)⟩, ⟨135, false, (668209/1000000)⟩, ⟨134, false, (639121/1000000)⟩, ⟨123, true, (71831/500000)⟩, ⟨236, true, (1543/10000)⟩, ⟨28, true, (122731/1000000)⟩, ⟨149, true, (402541/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [88, 107, 112, 33, 46, 4, 3], ⟨136, false, (8697/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [89, 108, 113, 34, 21, 16], ⟨456, true, (14123/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [90, 109, 114, 35, 20, 108], ⟨469, true, (153937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [91, 110, 115, 36, 71, 34, 98], ⟨167, true, (13001/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [90, 102, 43, 69, 63, 53, 47], ⟨578, true, (89617/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [90, 72, 115, 43, 114, 12, 96], ⟨179, true, (421/3125)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [88, 4, 42, 113, 114, 106, 55], ⟨368, true, (97391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [88, 32, 110, 64, 121, 59, 116], ⟨17, true, (99587/1000000)⟩⟩]
def state79 : List Endpoint := [⟨17, true, (99587/1000000)⟩, ⟨368, true, (97391/1000000)⟩, ⟨179, true, (421/3125)⟩, ⟨578, true, (89617/500000)⟩, ⟨167, true, (13001/125000)⟩, ⟨469, true, (153937/1000000)⟩, ⟨456, true, (14123/125000)⟩, ⟨136, false, (8697/20000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 33, 111, 65, 116, 108, 56], ⟨378, true, (27349/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [10, 7, 50, 110, 43, 66, 114], ⟨267, true, (8819/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [11, 8, 51, 111, 26, 116, 114], ⟨269, true, (99001/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [89, 5, 109, 51, 23, 65, 108], ⟨457, true, (10983/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [90, 6, 110, 52, 53, 65, 84], ⟨567, true, (76809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [90, 105, 108, 1, 36, 74, 127], ⟨27, true, (96919/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [91, 106, 109, 2, 15, 17], ⟨347, false, (260911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [91, 105, 108, 13, 75, 37, 128], ⟨36, true, (12059/50000)⟩⟩]
def state80 : List Endpoint := [⟨36, true, (12059/50000)⟩, ⟨347, false, (260911/500000)⟩, ⟨27, true, (96919/500000)⟩, ⟨567, true, (76809/500000)⟩, ⟨457, true, (10983/62500)⟩, ⟨269, true, (99001/250000)⟩, ⟨267, true, (8819/50000)⟩, ⟨378, true, (27349/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨36, true, (12059/50000)⟩, ⟨347, false, (260911/500000)⟩, ⟨27, true, (96919/500000)⟩, ⟨567, true, (76809/500000)⟩, ⟨457, true, (10983/62500)⟩, ⟨269, true, (99001/250000)⟩, ⟨267, true, (8819/50000)⟩, ⟨378, true, (27349/250000)⟩, ⟨17, true, (99587/1000000)⟩, ⟨368, true, (97391/1000000)⟩, ⟨179, true, (421/3125)⟩, ⟨578, true, (89617/500000)⟩, ⟨167, true, (13001/125000)⟩, ⟨469, true, (153937/1000000)⟩, ⟨456, true, (14123/125000)⟩, ⟨136, false, (8697/20000)⟩, ⟨269, false, (123197/200000)⟩, ⟨345, false, (4437/8000)⟩, ⟨135, false, (668209/1000000)⟩, ⟨134, false, (639121/1000000)⟩, ⟨123, true, (71831/500000)⟩, ⟨236, true, (1543/10000)⟩, ⟨28, true, (122731/1000000)⟩, ⟨148, true, (394411/1000000)⟩, ⟨369, false, (453123/1000000)⟩, ⟨135, true, (3563/8000)⟩, ⟨349, false, (776293/1000000)⟩, ⟨289, true, (16227/40000)⟩, ⟨125, true, (177183/500000)⟩, ⟨239, true, (77631/200000)⟩, ⟨89, true, (221419/500000)⟩, ⟨49, true, (112029/250000)⟩, ⟨48, true, (414287/1000000)⟩, ⟨39, true, (3459/8000)⟩, ⟨24, true, (428907/1000000)⟩, ⟨789, true, (101963/1000000)⟩, ⟨479, true, (43797/250000)⟩, ⟨235, true, (236879/1000000)⟩, ⟨248, true, (79759/500000)⟩, ⟨689, true, (76431/500000)⟩, ⟨258, true, (291831/1000000)⟩, ⟨237, true, (40431/200000)⟩, ⟨256, true, (103177/500000)⟩, ⟨357, true, (44911/250000)⟩, ⟨47, true, (158899/1000000)⟩, ⟨79, true, (114029/1000000)⟩, ⟨137, true, (172731/1000000)⟩, ⟨356, true, (126653/1000000)⟩, ⟨359, true, (185451/1000000)⟩, ⟨128, true, (18753/125000)⟩, ⟨13, true, (93661/1000000)⟩, ⟨389, true, (132661/1000000)⟩, ⟨18, true, (100409/1000000)⟩, ⟨349, true, (90141/200000)⟩, ⟨347, true, (358413/1000000)⟩, ⟨124, true, (216381/500000)⟩, ⟨34, true, (426417/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 37, 39, 40, 41, 42, 43, 45, 48, 50, 52, 53, 54, 55, 56, 57, 60, 61, 62, 64, 67, 71, 72, 74, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [60, 74, 77, 14, 55, 28, 49], ⟨126, true, (247769/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [61, 75, 78, 15, 55, 44, 8], ⟨367, true, (21683/125000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [62, 76, 79, 16, 55, 50, 53], ⟨369, true, (103539/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [62, 13, 39, 82, 59, 53, 36], ⟨37, true, (45341/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [63, 14, 40, 83, 36, 56, 34], ⟨78, true, (114811/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [64, 15, 41, 84, 64], ⟨479, false, (345993/1000000)⟩⟩, ⟨.polynomial 67, [8, 100, 95], ⟨25, true, (189919/500000)⟩⟩, ⟨.polynomial 68, [7, 103, 92], ⟨34, true, (21359/50000)⟩⟩]
def state81 : List Endpoint := [⟨34, true, (21359/50000)⟩, ⟨25, true, (189919/500000)⟩, ⟨479, false, (345993/1000000)⟩, ⟨78, true, (114811/500000)⟩, ⟨37, true, (45341/200000)⟩, ⟨369, true, (103539/500000)⟩, ⟨367, true, (21683/125000)⟩, ⟨126, true, (247769/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 107, [4, 102, 51], ⟨35, true, (499349/1000000)⟩⟩, ⟨.polynomial 69, [53, 103, 13], ⟨45, true, (427627/1000000)⟩⟩, ⟨.polynomial 72, [104, 5, 21], ⟨58, true, (15683/31250)⟩⟩, ⟨.polynomial 108, [6, 56, 46], ⟨89, true, (222807/500000)⟩⟩, ⟨.polynomial 94, [103, 54, 26], ⟨245, true, (206169/500000)⟩⟩, ⟨.polynomial 95, [104, 12, 93], ⟨124, true, (433769/1000000)⟩⟩, ⟨.polynomial 73, [105, 20, 92], ⟨247, true, (18119/50000)⟩⟩, ⟨.polynomial 96, [100, 62, 29], ⟨345, true, (332637/1000000)⟩⟩]
def state82 : List Endpoint := [⟨345, true, (332637/1000000)⟩, ⟨247, true, (18119/50000)⟩, ⟨124, true, (433769/1000000)⟩, ⟨245, true, (206169/500000)⟩, ⟨89, true, (222807/500000)⟩, ⟨58, true, (15683/31250)⟩, ⟨45, true, (427627/1000000)⟩, ⟨35, true, (499349/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 75, [101, 14, 94], ⟨347, true, (44933/125000)⟩⟩, ⟨.polynomial 76, [102, 14, 30], ⟨349, true, (90803/200000)⟩⟩, ⟨.polynomial 77, [64, 100, 28], ⟨139, true, (400451/1000000)⟩⟩, ⟨.polynomial 78, [23, 98, 95], ⟨145, true, (5652/15625)⟩⟩, ⟨.polynomial 109, [34, 97, 94], ⟨458, true, (37373/125000)⟩⟩, ⟨.polynomial 80, [98, 34, 60], ⟨489, true, (399799/1000000)⟩⟩, ⟨.polynomial 81, [98, 25, 34], ⟨156, true, (175313/500000)⟩⟩, ⟨.polynomial 110, [57, 116, 121, 54, 94], ⟨14, true, (15661/100000)⟩⟩]
def state83 : List Endpoint := [⟨14, true, (15661/100000)⟩, ⟨156, true, (175313/500000)⟩, ⟨489, true, (399799/1000000)⟩, ⟨458, true, (37373/125000)⟩, ⟨145, true, (5652/15625)⟩, ⟨139, true, (400451/1000000)⟩, ⟨349, true, (90803/200000)⟩, ⟨347, true, (44933/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 111, [122, 12, 46, 117, 95], ⟨18, true, (101489/1000000)⟩⟩, ⟨.polynomial 4, [117, 115, 54, 63, 88], ⟨234, true, (72457/500000)⟩⟩, ⟨.polynomial 83, [51, 35, 73, 109, 41], ⟨358, true, (25367/200000)⟩⟩, ⟨.polynomial 97, [110, 24, 8, 36, 42], ⟨389, true, (133973/1000000)⟩⟩, ⟨.polynomial 118, [18, 119, 124, 15, 100], ⟨456, true, (28303/250000)⟩⟩, ⟨.polynomial 120, [127, 10, 122, 49, 93], ⟨13, true, (11761/125000)⟩⟩, ⟨.polynomial 122, [50, 53, 16, 113, 49], ⟨128, true, (75887/500000)⟩⟩, ⟨.polynomial 84, [60, 112, 119, 13, 96], ⟨359, true, (186521/1000000)⟩⟩]
def state84 : List Endpoint := [⟨359, true, (186521/1000000)⟩, ⟨128, true, (75887/500000)⟩, ⟨13, true, (11761/125000)⟩, ⟨456, true, (28303/250000)⟩, ⟨389, true, (133973/1000000)⟩, ⟨358, true, (25367/200000)⟩, ⟨234, true, (72457/500000)⟩, ⟨18, true, (101489/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨359, true, (186521/1000000)⟩, ⟨128, true, (75887/500000)⟩, ⟨13, true, (11761/125000)⟩, ⟨456, true, (28303/250000)⟩, ⟨389, true, (133973/1000000)⟩, ⟨358, true, (25367/200000)⟩, ⟨234, true, (72457/500000)⟩, ⟨18, true, (101489/1000000)⟩, ⟨14, true, (15661/100000)⟩, ⟨156, true, (175313/500000)⟩, ⟨489, true, (399799/1000000)⟩, ⟨458, true, (37373/125000)⟩, ⟨145, true, (5652/15625)⟩, ⟨139, true, (400451/1000000)⟩, ⟨349, true, (90803/200000)⟩, ⟨347, true, (44933/125000)⟩, ⟨345, true, (332637/1000000)⟩, ⟨247, true, (18119/50000)⟩, ⟨124, true, (433769/1000000)⟩, ⟨245, true, (206169/500000)⟩, ⟨58, true, (15683/31250)⟩, ⟨45, true, (427627/1000000)⟩, ⟨35, true, (499349/1000000)⟩, ⟨34, true, (21359/50000)⟩, ⟨25, true, (189919/500000)⟩, ⟨479, false, (345993/1000000)⟩, ⟨78, true, (114811/500000)⟩, ⟨37, true, (45341/200000)⟩, ⟨347, false, (260911/500000)⟩, ⟨457, true, (10983/62500)⟩, ⟨269, true, (99001/250000)⟩, ⟨378, true, (27349/250000)⟩, ⟨17, true, (99587/1000000)⟩, ⟨368, true, (97391/1000000)⟩, ⟨179, true, (421/3125)⟩, ⟨469, true, (153937/1000000)⟩, ⟨136, false, (8697/20000)⟩, ⟨269, false, (123197/200000)⟩, ⟨345, false, (4437/8000)⟩, ⟨135, false, (668209/1000000)⟩, ⟨134, false, (639121/1000000)⟩, ⟨236, true, (1543/10000)⟩, ⟨148, true, (394411/1000000)⟩, ⟨369, false, (453123/1000000)⟩, ⟨135, true, (3563/8000)⟩, ⟨349, false, (776293/1000000)⟩, ⟨289, true, (16227/40000)⟩, ⟨239, true, (77631/200000)⟩, ⟨24, true, (428907/1000000)⟩, ⟨235, true, (236879/1000000)⟩, ⟨689, true, (76431/500000)⟩, ⟨258, true, (291831/1000000)⟩, ⟨237, true, (40431/200000)⟩, ⟨357, true, (44911/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 33, 36, 37, 39, 40, 41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 61, 66, 69, 71, 72, 73, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 112, [85, 10, 46, 78, 62], ⟨589, true, (34211/200000)⟩⟩, ⟨.polynomial 99, [14, 25, 1, 96, 55, 56, 40], ⟨29, true, (32161/200000)⟩⟩, ⟨.polynomial 85, [73, 25, 35, 23, 7, 95, 67], ⟨356, true, (127583/1000000)⟩⟩, ⟨.polynomial 17, [86, 94, 79, 25, 18, 95, 69], ⟨137, true, (173209/1000000)⟩⟩, ⟨.polynomial 87, [76, 31, 17, 95, 4, 36, 43], ⟨79, true, (28771/250000)⟩⟩, ⟨.polynomial 123, [41, 68, 49, 93, 2, 23, 14], ⟨234, false, (289889/500000)⟩⟩, ⟨.polynomial 89, [14, 59, 82, 28, 38, 22, 45], ⟨47, true, (20147/125000)⟩⟩, ⟨.polynomial 22, [26, 86, 85, 59, 92, 22, 69], ⟨357, true, (180413/1000000)⟩⟩]
def state85 : List Endpoint := [⟨357, true, (180413/1000000)⟩, ⟨47, true, (20147/125000)⟩, ⟨234, false, (289889/500000)⟩, ⟨79, true, (28771/250000)⟩, ⟨137, true, (173209/1000000)⟩, ⟨356, true, (127583/1000000)⟩, ⟨29, true, (32161/200000)⟩, ⟨589, true, (34211/200000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 100, [57, 85, 5, 26, 49, 20, 48], ⟨256, true, (208389/1000000)⟩⟩, ⟨.polynomial 101, [61, 51, 40, 27, 98, 85, 49], ⟨278, true, (53133/250000)⟩⟩, ⟨.polynomial 27, [89, 28, 94, 93, 57, 86, 66], ⟨237, true, (202337/1000000)⟩⟩, ⟨.polynomial 90, [59, 82, 99, 31, 104, 62, 68], ⟨26, true, (49069/200000)⟩⟩, ⟨.polynomial 113, [18, 11, 99, 17, 59, 23, 57], ⟨258, true, (9213/31250)⟩⟩, ⟨.polynomial 102, [61, 47, 100, 45, 11, 89, 77], ⟨127, true, (33901/200000)⟩⟩, ⟨.polynomial 32, [37, 85, 35, 47, 36, 88, 52], ⟨68, true, (230451/1000000)⟩⟩, ⟨.polynomial 33, [21, 65, 102, 48, 62, 89, 60], ⟨268, true, (162103/1000000)⟩⟩]
def state86 : List Endpoint := [⟨268, true, (162103/1000000)⟩, ⟨68, true, (230451/1000000)⟩, ⟨127, true, (33901/200000)⟩, ⟨258, true, (9213/31250)⟩, ⟨26, true, (49069/200000)⟩, ⟨237, true, (202337/1000000)⟩, ⟨278, true, (53133/250000)⟩, ⟨256, true, (208389/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 34, [94, 0, 101, 90, 103, 87, 79], ⟨689, true, (4781/31250)⟩⟩, ⟨.polynomial 35, [29, 50, 61, 91, 100, 88, 55], ⟨168, true, (209679/1000000)⟩⟩, ⟨.polynomial 115, [24, 1, 99, 48, 107, 53, 61], ⟨248, true, (161799/1000000)⟩⟩, ⟨.polynomial 116, [25, 89, 35, 103, 38, 98, 44], ⟨235, true, (119597/500000)⟩⟩, ⟨.polynomial 91, [36, 54, 32, 99, 103, 90, 59], ⟨479, true, (88369/500000)⟩⟩, ⟨.polynomial 103, [63, 100, 101, 0, 102, 55, 61], ⟨789, true, (12839/125000)⟩⟩, ⟨.polynomial 37, [10, 115, 110], ⟨24, true, (86269/200000)⟩⟩, ⟨.polynomial 104, [50, 114, 15], ⟨35, true, (250059/500000)⟩⟩]
def state87 : List Endpoint := [⟨35, true, (250059/500000)⟩, ⟨24, true, (86269/200000)⟩, ⟨789, true, (12839/125000)⟩, ⟨479, true, (88369/500000)⟩, ⟨235, true, (119597/500000)⟩, ⟨248, true, (161799/1000000)⟩, ⟨168, true, (209679/1000000)⟩, ⟨689, true, (4781/31250)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨35, true, (250059/500000)⟩, ⟨24, true, (86269/200000)⟩, ⟨789, true, (12839/125000)⟩, ⟨479, true, (88369/500000)⟩, ⟨235, true, (119597/500000)⟩, ⟨248, true, (161799/1000000)⟩, ⟨168, true, (209679/1000000)⟩, ⟨689, true, (4781/31250)⟩, ⟨68, true, (230451/1000000)⟩, ⟨127, true, (33901/200000)⟩, ⟨258, true, (9213/31250)⟩, ⟨26, true, (49069/200000)⟩, ⟨237, true, (202337/1000000)⟩, ⟨278, true, (53133/250000)⟩, ⟨256, true, (208389/1000000)⟩, ⟨357, true, (180413/1000000)⟩, ⟨47, true, (20147/125000)⟩, ⟨234, false, (289889/500000)⟩, ⟨79, true, (28771/250000)⟩, ⟨137, true, (173209/1000000)⟩, ⟨356, true, (127583/1000000)⟩, ⟨589, true, (34211/200000)⟩, ⟨359, true, (186521/1000000)⟩, ⟨128, true, (75887/500000)⟩, ⟨13, true, (11761/125000)⟩, ⟨456, true, (28303/250000)⟩, ⟨389, true, (133973/1000000)⟩, ⟨358, true, (25367/200000)⟩, ⟨234, true, (72457/500000)⟩, ⟨18, true, (101489/1000000)⟩, ⟨14, true, (15661/100000)⟩, ⟨145, true, (5652/15625)⟩, ⟨349, true, (90803/200000)⟩, ⟨347, true, (44933/125000)⟩, ⟨247, true, (18119/50000)⟩, ⟨124, true, (433769/1000000)⟩, ⟨58, true, (15683/31250)⟩, ⟨34, true, (21359/50000)⟩, ⟨25, true, (189919/500000)⟩, ⟨479, false, (345993/1000000)⟩, ⟨78, true, (114811/500000)⟩, ⟨37, true, (45341/200000)⟩, ⟨347, false, (260911/500000)⟩, ⟨457, true, (10983/62500)⟩, ⟨179, true, (421/3125)⟩, ⟨269, false, (123197/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 38, 39, 41, 42, 44, 47, 48, 49, 50, 51, 52, 53, 58, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 92, [41, 18, 71], ⟨39, true, (434789/1000000)⟩⟩, ⟨.polynomial 40, [17, 84, 44], ⟨45, true, (26869/62500)⟩⟩, ⟨.polynomial 41, [86, 10, 68], ⟨48, true, (416451/1000000)⟩⟩, ⟨.polynomial 42, [19, 21, 6], ⟨49, true, (226499/500000)⟩⟩, ⟨.polynomial 43, [44, 22, 6], ⟨89, true, (223709/500000)⟩⟩, ⟨.polynomial 44, [17, 81, 76], ⟨239, true, (388337/1000000)⟩⟩, ⟨.polynomial 45, [86, 20, 31], ⟨245, true, (414601/1000000)⟩⟩, ⟨.polynomial 93, [85, 16, 72], ⟨125, true, (71101/200000)⟩⟩]
def state88 : List Endpoint := [⟨125, true, (71101/200000)⟩, ⟨245, true, (414601/1000000)⟩, ⟨239, true, (388337/1000000)⟩, ⟨89, true, (223709/500000)⟩, ⟨49, true, (226499/500000)⟩, ⟨48, true, (416451/1000000)⟩, ⟨45, true, (26869/62500)⟩, ⟨39, true, (434789/1000000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 49, [21, 84, 10], ⟨289, true, (102061/250000)⟩⟩, ⟨.polynomial 50, [83, 29, 34], ⟨345, true, (66759/200000)⟩⟩, ⟨.polynomial 105, [52, 81, 49], ⟨349, false, (154963/200000)⟩⟩, ⟨.polynomial 119, [26, 30, 76], ⟨135, true, (223311/500000)⟩⟩, ⟨.polynomial 54, [81, 78, 18], ⟨148, true, (395679/1000000)⟩⟩, ⟨.polynomial 55, [81, 16, 57], ⟨149, true, (202229/500000)⟩⟩, ⟨.polynomial 57, [15, 71], ⟨28, true, (30857/250000)⟩⟩, ⟨.polynomial 60, [9, 60], ⟨236, true, (30901/200000)⟩⟩]
def state89 : List Endpoint := [⟨236, true, (30901/200000)⟩, ⟨28, true, (30857/250000)⟩, ⟨149, true, (202229/500000)⟩, ⟨148, true, (395679/1000000)⟩, ⟨135, true, (223311/500000)⟩, ⟨349, false, (154963/200000)⟩, ⟨345, true, (66759/200000)⟩, ⟨289, true, (102061/250000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 106, [44], ⟨123, true, (72457/500000)⟩⟩, ⟨.polynomial 62, [48], ⟨134, false, (9973/15625)⟩⟩, ⟨.polynomial 63, [8], ⟨135, false, (133241/200000)⟩⟩, ⟨.polynomial 63, [7], ⟨345, false, (276689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [81, 100, 104, 31, 44, 3, 2], ⟨136, false, (434003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [82, 101, 105, 32, 19, 14], ⟨456, true, (3557/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [83, 102, 106, 33, 18, 101], ⟨469, true, (30919/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [82, 94, 41, 64, 59, 50, 44], ⟨578, true, (36161/200000)⟩⟩]
def state90 : List Endpoint := [⟨578, true, (36161/200000)⟩, ⟨469, true, (30919/200000)⟩, ⟨456, true, (3557/31250)⟩, ⟨136, false, (434003/1000000)⟩, ⟨345, false, (276689/500000)⟩, ⟨135, false, (133241/200000)⟩, ⟨134, false, (9973/15625)⟩, ⟨123, true, (72457/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [82, 67, 107, 40, 106, 10, 88], ⟨179, true, (134979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [80, 3, 39, 105, 106, 98, 52], ⟨368, true, (2439/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [80, 29, 102, 60, 112, 56, 108], ⟨17, true, (99779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 30, 103, 61, 108, 100, 53], ⟨378, true, (55007/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [8, 6, 48, 102, 40, 62, 106], ⟨267, true, (35519/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [80, 4, 100, 48, 19, 60, 99], ⟨457, true, (44081/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [80, 95, 98, 0, 31, 68, 116], ⟨27, true, (194343/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [80, 94, 97, 9, 68, 31, 116], ⟨36, true, (1511/6250)⟩⟩]
def state91 : List Endpoint := [⟨36, true, (1511/6250)⟩, ⟨27, true, (194343/1000000)⟩, ⟨457, true, (44081/250000)⟩, ⟨267, true, (35519/200000)⟩, ⟨378, true, (55007/500000)⟩, ⟨17, true, (99779/1000000)⟩, ⟨368, true, (2439/25000)⟩, ⟨179, true, (134979/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [81, 95, 98, 10, 67, 24, 55], ⟨126, true, (249247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,7, true⟩, [82, 96, 99, 11, 66, 48, 5], ⟨367, true, (871/5000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [83, 97, 100, 12, 66, 56, 60], ⟨369, true, (104371/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [83, 10, 38, 103, 72, 59, 34], ⟨37, true, (227683/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [84, 11, 39, 104, 33, 65, 31], ⟨78, true, (115833/500000)⟩⟩, ⟨.polynomial 67, [6, 120, 115], ⟨25, true, (380343/1000000)⟩⟩, ⟨.polynomial 68, [6, 122, 112], ⟨34, true, (5347/12500)⟩⟩, ⟨.polynomial 107, [3, 122, 54], ⟨35, true, (62637/125000)⟩⟩]
def state92 : List Endpoint := [⟨35, true, (62637/125000)⟩, ⟨34, true, (5347/12500)⟩, ⟨25, true, (380343/1000000)⟩, ⟨78, true, (115833/500000)⟩, ⟨37, true, (227683/1000000)⟩, ⟨369, true, (104371/500000)⟩, ⟨367, true, (871/5000)⟩, ⟨126, true, (249247/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨35, true, (62637/125000)⟩, ⟨34, true, (5347/12500)⟩, ⟨25, true, (380343/1000000)⟩, ⟨78, true, (115833/500000)⟩, ⟨37, true, (227683/1000000)⟩, ⟨369, true, (104371/500000)⟩, ⟨367, true, (871/5000)⟩, ⟨126, true, (249247/1000000)⟩, ⟨457, true, (44081/250000)⟩, ⟨267, true, (35519/200000)⟩, ⟨17, true, (99779/1000000)⟩, ⟨368, true, (2439/25000)⟩, ⟨179, true, (134979/1000000)⟩, ⟨578, true, (36161/200000)⟩, ⟨469, true, (30919/200000)⟩, ⟨456, true, (3557/31250)⟩, ⟨136, false, (434003/1000000)⟩, ⟨345, false, (276689/500000)⟩, ⟨135, false, (133241/200000)⟩, ⟨134, false, (9973/15625)⟩, ⟨123, true, (72457/500000)⟩, ⟨236, true, (30901/200000)⟩, ⟨28, true, (30857/250000)⟩, ⟨148, true, (395679/1000000)⟩, ⟨135, true, (223311/500000)⟩, ⟨349, false, (154963/200000)⟩, ⟨289, true, (102061/250000)⟩, ⟨239, true, (388337/1000000)⟩, ⟨49, true, (226499/500000)⟩, ⟨24, true, (86269/200000)⟩, ⟨789, true, (12839/125000)⟩, ⟨235, true, (119597/500000)⟩, ⟨248, true, (161799/1000000)⟩, ⟨689, true, (4781/31250)⟩, ⟨258, true, (9213/31250)⟩, ⟨237, true, (202337/1000000)⟩, ⟨256, true, (208389/1000000)⟩, ⟨357, true, (180413/1000000)⟩, ⟨47, true, (20147/125000)⟩, ⟨234, false, (289889/500000)⟩, ⟨79, true, (28771/250000)⟩, ⟨137, true, (173209/1000000)⟩, ⟨356, true, (127583/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (872651/1000000)⟩, ⟨129, false, (268908750543/500000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 34, 36, 41, 42, 44, 45, 47, 50, 52, 54, 55, 56, 57, 58, 59, 60, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 69, [38, 80, 8], ⟨45, true, (861/2000)⟩⟩, ⟨.polynomial 72, [81, 4, 14], ⟨58, true, (505471/1000000)⟩⟩, ⟨.polynomial 108, [5, 42, 32], ⟨89, true, (224731/500000)⟩⟩, ⟨.polynomial 94, [80, 39, 18], ⟨245, true, (415213/1000000)⟩⟩, ⟨.polynomial 95, [81, 11, 70], ⟨124, true, (435247/1000000)⟩⟩, ⟨.polynomial 73, [82, 14, 69], ⟨247, true, (72719/200000)⟩⟩, ⟨.polynomial 96, [77, 48, 21], ⟨345, true, (334407/1000000)⟩⟩, ⟨.polynomial 75, [78, 13, 71], ⟨347, true, (1801/5000)⟩⟩]
def state93 : List Endpoint := [⟨347, true, (1801/5000)⟩, ⟨345, true, (334407/1000000)⟩, ⟨247, true, (72719/200000)⟩, ⟨124, true, (435247/1000000)⟩, ⟨245, true, (415213/1000000)⟩, ⟨89, true, (224731/500000)⟩, ⟨58, true, (505471/1000000)⟩, ⟨45, true, (861/2000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 76, [79, 13, 22], ⟨349, true, (456337/1000000)⟩⟩, ⟨.polynomial 77, [50, 77, 21], ⟨139, true, (100297/250000)⟩⟩, ⟨.polynomial 78, [18, 75, 72], ⟨145, true, (90581/250000)⟩⟩, ⟨.polynomial 109, [26, 74, 71], ⟨458, true, (18739/62500)⟩⟩, ⟨.polynomial 80, [75, 26, 45], ⟨489, true, (400587/1000000)⟩⟩, ⟨.polynomial 110, [42, 92, 96, 41, 70], ⟨14, true, (157917/1000000)⟩⟩, ⟨.polynomial 111, [97, 11, 36, 93, 71], ⟨18, true, (102301/1000000)⟩⟩, ⟨.polynomial 4, [93, 91, 42, 47, 64], ⟨234, true, (72981/500000)⟩⟩]
def state94 : List Endpoint := [⟨234, true, (72981/500000)⟩, ⟨18, true, (102301/1000000)⟩, ⟨14, true, (157917/1000000)⟩, ⟨489, true, (400587/1000000)⟩, ⟨458, true, (18739/62500)⟩, ⟨145, true, (90581/250000)⟩, ⟨139, true, (100297/250000)⟩, ⟨349, true, (456337/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 82, [94, 7, 43, 86, 55], ⟨389, true, (13549/100000)⟩⟩, ⟨.polynomial 83, [41, 28, 59, 86, 33], ⟨358, true, (25547/200000)⟩⟩, ⟨.polynomial 118, [17, 95, 99, 14, 76], ⟨456, true, (113987/1000000)⟩⟩, ⟨.polynomial 120, [102, 9, 98, 39, 69], ⟨13, true, (2951/31250)⟩⟩, ⟨.polynomial 122, [40, 43, 15, 89, 39], ⟨128, true, (153253/1000000)⟩⟩, ⟨.polynomial 84, [48, 88, 95, 12, 72], ⟨359, true, (187283/1000000)⟩⟩, ⟨.polynomial 112, [96, 9, 48, 89, 73], ⟨589, true, (171581/1000000)⟩⟩, ⟨.polynomial 99, [13, 25, 1, 106, 66, 67, 41], ⟨29, true, (4053/25000)⟩⟩]
def state95 : List Endpoint := [⟨29, true, (4053/25000)⟩, ⟨589, true, (171581/1000000)⟩, ⟨359, true, (187283/1000000)⟩, ⟨128, true, (153253/1000000)⟩, ⟨13, true, (2951/31250)⟩, ⟨456, true, (113987/1000000)⟩, ⟨358, true, (25547/200000)⟩, ⟨389, true, (13549/100000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 85, [84, 25, 35, 23, 6, 105, 78], ⟨356, true, (64127/500000)⟩⟩, ⟨.polynomial 87, [86, 29, 15, 105, 3, 35, 43], ⟨79, true, (57919/500000)⟩⟩, ⟨.polynomial 89, [12, 63, 91, 26, 36, 19, 44], ⟨47, true, (162801/1000000)⟩⟩, ⟨.polynomial 22, [23, 95, 94, 62, 101, 19, 78], ⟨357, true, (90487/500000)⟩⟩, ⟨.polynomial 100, [59, 94, 3, 23, 49, 17, 47], ⟨256, true, (210017/1000000)⟩⟩, ⟨.polynomial 27, [97, 24, 102, 101, 56, 94, 74], ⟨237, true, (101303/500000)⟩⟩, ⟨.polynomial 90, [59, 90, 107, 28, 111, 64, 76], ⟨26, true, (247159/1000000)⟩⟩, ⟨.polynomial 113, [15, 8, 107, 13, 58, 19, 56], ⟨258, true, (148503/500000)⟩⟩]
def state96 : List Endpoint := [⟨258, true, (148503/500000)⟩, ⟨26, true, (247159/1000000)⟩, ⟨237, true, (101303/500000)⟩, ⟨256, true, (210017/1000000)⟩, ⟨357, true, (90487/500000)⟩, ⟨47, true, (162801/1000000)⟩, ⟨79, true, (57919/500000)⟩, ⟨356, true, (64127/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨258, true, (148503/500000)⟩, ⟨26, true, (247159/1000000)⟩, ⟨237, true, (101303/500000)⟩, ⟨256, true, (210017/1000000)⟩, ⟨357, true, (90487/500000)⟩, ⟨47, true, (162801/1000000)⟩, ⟨79, true, (57919/500000)⟩, ⟨356, true, (64127/500000)⟩, ⟨29, true, (4053/25000)⟩, ⟨589, true, (171581/1000000)⟩, ⟨359, true, (187283/1000000)⟩, ⟨128, true, (153253/1000000)⟩, ⟨13, true, (2951/31250)⟩, ⟨456, true, (113987/1000000)⟩, ⟨358, true, (25547/200000)⟩, ⟨389, true, (13549/100000)⟩, ⟨234, true, (72981/500000)⟩, ⟨18, true, (102301/1000000)⟩, ⟨14, true, (157917/1000000)⟩, ⟨145, true, (90581/250000)⟩, ⟨349, true, (456337/1000000)⟩, ⟨345, true, (334407/1000000)⟩, ⟨247, true, (72719/200000)⟩, ⟨124, true, (435247/1000000)⟩, ⟨58, true, (505471/1000000)⟩, ⟨45, true, (861/2000)⟩, ⟨35, true, (62637/125000)⟩, ⟨34, true, (5347/12500)⟩, ⟨25, true, (380343/1000000)⟩, ⟨78, true, (115833/500000)⟩, ⟨37, true, (227683/1000000)⟩, ⟨457, true, (44081/250000)⟩, ⟨17, true, (99779/1000000)⟩, ⟨368, true, (2439/25000)⟩, ⟨179, true, (134979/1000000)⟩, ⟨345, false, (276689/500000)⟩, ⟨135, false, (133241/200000)⟩, ⟨134, false, (9973/15625)⟩, ⟨148, true, (395679/1000000)⟩, ⟨349, false, (154963/200000)⟩, ⟨239, true, (388337/1000000)⟩, ⟨24, true, (86269/200000)⟩, ⟨689, true, (4781/31250)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (872651/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (26151521623/31250000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (51998324371/62500000000)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 40, 42, 43, 44, 49, 50, 51, 55, 57, 59, 61, 65, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 102, [41, 34, 72, 32, 8, 61, 49], ⟨127, true, (170337/1000000)⟩⟩, ⟨.polynomial 124, [28, 59, 22, 33, 27, 62, 52], ⟨137, true, (173551/1000000)⟩⟩, ⟨.polynomial 32, [29, 58, 27, 35, 28, 61, 37], ⟨68, true, (231999/1000000)⟩⟩, ⟨.polynomial 33, [19, 45, 75, 36, 43, 62, 42], ⟨268, true, (2544/15625)⟩⟩, ⟨.polynomial 34, [67, 0, 74, 63, 76, 60, 52], ⟨689, true, (2392/15625)⟩⟩, ⟨.polynomial 91, [26, 39, 24, 69, 73, 60, 41], ⟨479, true, (177841/1000000)⟩⟩, ⟨.polynomial 103, [44, 70, 71, 0, 72, 40, 43], ⟨789, true, (1613/15625)⟩⟩, ⟨.polynomial 37, [8, 84, 80], ⟨24, true, (433159/1000000)⟩⟩]
def state97 : List Endpoint := [⟨24, true, (433159/1000000)⟩, ⟨789, true, (1613/15625)⟩, ⟨479, true, (177841/1000000)⟩, ⟨689, true, (2392/15625)⟩, ⟨268, true, (2544/15625)⟩, ⟨68, true, (231999/1000000)⟩, ⟨137, true, (173551/1000000)⟩, ⟨127, true, (170337/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 104, [38, 84, 12], ⟨35, true, (501657/1000000)⟩⟩, ⟨.polynomial 92, [39, 15, 73], ⟨39, true, (436521/1000000)⟩⟩, ⟨.polynomial 40, [15, 86, 41], ⟨45, true, (3457/8000)⟩⟩, ⟨.polynomial 41, [88, 8, 70], ⟨48, true, (417999/1000000)⟩⟩, ⟨.polynomial 42, [17, 18, 6], ⟨49, true, (2853/6250)⟩⟩, ⟨.polynomial 43, [42, 19, 6], ⟨89, true, (28171/62500)⟩⟩, ⟨.polynomial 44, [16, 83, 78], ⟨239, true, (194303/500000)⟩⟩, ⟨.polynomial 45, [88, 18, 28], ⟨245, true, (104251/250000)⟩⟩]
def state98 : List Endpoint := [⟨245, true, (104251/250000)⟩, ⟨239, true, (194303/500000)⟩, ⟨89, true, (28171/62500)⟩, ⟨49, true, (2853/6250)⟩, ⟨48, true, (417999/1000000)⟩, ⟨45, true, (3457/8000)⟩, ⟨39, true, (436521/1000000)⟩, ⟨35, true, (501657/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 93, [87, 15, 74], ⟨125, true, (356337/1000000)⟩⟩, ⟨.polynomial 50, [84, 24, 30], ⟨345, true, (335241/1000000)⟩⟩, ⟨.polynomial 119, [22, 16, 76], ⟨135, true, (17901/40000)⟩⟩, ⟨.polynomial 55, [80, 13, 53], ⟨149, true, (20291/50000)⟩⟩, ⟨.polynomial 106, [36], ⟨123, true, (72981/500000)⟩⟩, ⟨.polynomial 62, [40], ⟨134, false, (159419/250000)⟩⟩, ⟨.polynomial 63, [4], ⟨135, false, (664759/1000000)⟩⟩, ⟨.polynomial 63, [4], ⟨345, false, (22099/40000)⟩⟩]
def state99 : List Endpoint := [⟨345, false, (22099/40000)⟩, ⟨135, false, (664759/1000000)⟩, ⟨134, false, (159419/250000)⟩, ⟨123, true, (72981/500000)⟩, ⟨149, true, (20291/50000)⟩, ⟨135, true, (17901/40000)⟩, ⟨345, true, (335241/1000000)⟩, ⟨125, true, (356337/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [78, 97, 101, 25, 36, 3, 2], ⟨136, false, (21669/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, false⟩, [79, 98, 102, 26, 14, 9], ⟨456, true, (114447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [80, 99, 103, 27, 13, 98], ⟨469, true, (19383/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [79, 91, 33, 57, 51, 41, 36], ⟨578, true, (90979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 6,8, true⟩, [80, 92, 34, 58, 25, 61, 23], ⟨678, true, (15973/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [80, 60, 105, 34, 104, 9, 86], ⟨179, true, (67581/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [78, 4, 33, 103, 104, 96, 44], ⟨368, true, (97681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [78, 25, 100, 53, 110, 49, 106], ⟨17, true, (49959/500000)⟩⟩]
def state100 : List Endpoint := [⟨17, true, (49959/500000)⟩, ⟨368, true, (97681/1000000)⟩, ⟨179, true, (67581/500000)⟩, ⟨678, true, (15973/125000)⟩, ⟨578, true, (90979/500000)⟩, ⟨469, true, (19383/125000)⟩, ⟨456, true, (114447/1000000)⟩, ⟨136, false, (21669/50000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨17, true, (49959/500000)⟩, ⟨368, true, (97681/1000000)⟩, ⟨179, true, (67581/500000)⟩, ⟨678, true, (15973/125000)⟩, ⟨578, true, (90979/500000)⟩, ⟨469, true, (19383/125000)⟩, ⟨456, true, (114447/1000000)⟩, ⟨136, false, (21669/50000)⟩, ⟨345, false, (22099/40000)⟩, ⟨135, false, (664759/1000000)⟩, ⟨135, true, (17901/40000)⟩, ⟨345, true, (335241/1000000)⟩, ⟨125, true, (356337/1000000)⟩, ⟨239, true, (194303/500000)⟩, ⟨89, true, (28171/62500)⟩, ⟨49, true, (2853/6250)⟩, ⟨48, true, (417999/1000000)⟩, ⟨39, true, (436521/1000000)⟩, ⟨35, true, (501657/1000000)⟩, ⟨24, true, (433159/1000000)⟩, ⟨479, true, (177841/1000000)⟩, ⟨137, true, (173551/1000000)⟩, ⟨258, true, (148503/500000)⟩, ⟨237, true, (101303/500000)⟩, ⟨256, true, (210017/1000000)⟩, ⟨357, true, (90487/500000)⟩, ⟨47, true, (162801/1000000)⟩, ⟨356, true, (64127/500000)⟩, ⟨359, true, (187283/1000000)⟩, ⟨128, true, (153253/1000000)⟩, ⟨13, true, (2951/31250)⟩, ⟨389, true, (13549/100000)⟩, ⟨18, true, (102301/1000000)⟩, ⟨145, true, (90581/250000)⟩, ⟨349, true, (456337/1000000)⟩, ⟨247, true, (72719/200000)⟩, ⟨124, true, (435247/1000000)⟩, ⟨34, true, (5347/12500)⟩, ⟨25, true, (380343/1000000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨145, false, (573713/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (872651/1000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (260401654833/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 26, 30, 32, 34, 35, 36, 37, 39, 42, 43, 44, 47, 49, 51, 52, 54, 55, 59, 60, 75, 76, 77, 78, 79, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [8, 6, 27, 60, 23, 35, 64], ⟨267, true, (89261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [9, 7, 28, 61, 14, 66, 64], ⟨269, true, (79609/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [44, 4, 59, 23, 13, 35, 58], ⟨457, true, (11047/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [44, 54, 57, 0, 22, 41, 75], ⟨27, true, (194719/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 0,3, false⟩, [44, 53, 56, 10, 41, 22, 75], ⟨36, true, (121093/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 2,1, true⟩, [45, 54, 57, 11, 41, 17, 34], ⟨126, true, (62649/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 6, 3,9, true⟩, [46, 55, 58, 12, 40, 34, 37], ⟨369, true, (210269/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [46, 9, 27, 61, 44, 37, 24], ⟨37, true, (114207/500000)⟩⟩]
def state101 : List Endpoint := [⟨37, true, (114207/500000)⟩, ⟨369, true, (210269/1000000)⟩, ⟨126, true, (62649/250000)⟩, ⟨36, true, (121093/500000)⟩, ⟨27, true, (194719/1000000)⟩, ⟨457, true, (11047/62500)⟩, ⟨269, true, (79609/200000)⟩, ⟨267, true, (89261/500000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [47, 10, 28, 62, 24, 40, 22], ⟨78, true, (116579/500000)⟩⟩, ⟨.polynomial 67, [5, 78, 73], ⟨25, true, (380719/1000000)⟩⟩, ⟨.polynomial 68, [5, 80, 70], ⟨34, true, (214093/500000)⟩⟩, ⟨.polynomial 107, [3, 80, 36], ⟨35, true, (125597/250000)⟩⟩, ⟨.polynomial 69, [38, 81, 9], ⟨45, true, (432553/1000000)⟩⟩, ⟨.polynomial 72, [82, 4, 17], ⟨58, true, (127029/250000)⟩⟩, ⟨.polynomial 94, [80, 38, 20], ⟨245, true, (52183/125000)⟩⟩, ⟨.polynomial 95, [81, 9, 70], ⟨124, true, (109149/250000)⟩⟩]
def state102 : List Endpoint := [⟨124, true, (109149/250000)⟩, ⟨245, true, (52183/125000)⟩, ⟨58, true, (127029/250000)⟩, ⟨45, true, (432553/1000000)⟩, ⟨35, true, (125597/250000)⟩, ⟨34, true, (214093/500000)⟩, ⟨25, true, (380719/1000000)⟩, ⟨78, true, (116579/500000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 73, [82, 15, 69], ⟨247, true, (182261/500000)⟩⟩, ⟨.polynomial 96, [77, 44, 23], ⟨345, true, (335701/1000000)⟩⟩, ⟨.polynomial 76, [78, 11, 23], ⟨349, true, (458333/1000000)⟩⟩, ⟨.polynomial 77, [40, 76, 21], ⟨139, true, (401713/1000000)⟩⟩, ⟨.polynomial 78, [17, 74, 71], ⟨145, true, (5668/15625)⟩⟩, ⟨.polynomial 79, [74, 73, 24], ⟨478, true, (39223/125000)⟩⟩, ⟨.polynomial 110, [41, 90, 94, 37, 68], ⟨14, true, (158863/1000000)⟩⟩, ⟨.polynomial 83, [33, 24, 50, 81, 30], ⟨358, true, (128391/1000000)⟩⟩]
def state103 : List Endpoint := [⟨358, true, (128391/1000000)⟩, ⟨14, true, (158863/1000000)⟩, ⟨478, true, (39223/125000)⟩, ⟨145, true, (5668/15625)⟩, ⟨139, true, (401713/1000000)⟩, ⟨349, true, (458333/1000000)⟩, ⟨345, true, (335701/1000000)⟩, ⟨247, true, (182261/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨358, true, (128391/1000000)⟩, ⟨14, true, (158863/1000000)⟩, ⟨478, true, (39223/125000)⟩, ⟨145, true, (5668/15625)⟩, ⟨139, true, (401713/1000000)⟩, ⟨349, true, (458333/1000000)⟩, ⟨345, true, (335701/1000000)⟩, ⟨247, true, (182261/500000)⟩, ⟨124, true, (109149/250000)⟩, ⟨245, true, (52183/125000)⟩, ⟨58, true, (127029/250000)⟩, ⟨45, true, (432553/1000000)⟩, ⟨35, true, (125597/250000)⟩, ⟨34, true, (214093/500000)⟩, ⟨25, true, (380719/1000000)⟩, ⟨37, true, (114207/500000)⟩, ⟨457, true, (11047/62500)⟩, ⟨269, true, (79609/200000)⟩, ⟨17, true, (49959/500000)⟩, ⟨368, true, (97681/1000000)⟩, ⟨179, true, (67581/500000)⟩, ⟨345, false, (22099/40000)⟩, ⟨135, false, (664759/1000000)⟩, ⟨135, true, (17901/40000)⟩, ⟨239, true, (194303/500000)⟩, ⟨24, true, (433159/1000000)⟩, ⟨258, true, (148503/500000)⟩, ⟨357, true, (90487/500000)⟩, ⟨149, false, (573713/1000000)⟩, ⟨458, false, (115858281313/250000000000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨48, false, (73027/100000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (426287/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 21, 22, 24, 25, 26, 32, 33, 34, 37, 43, 46, 49, 63, 64, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 118, [11, 49, 53, 9, 33], ⟨456, true, (114567/1000000)⟩⟩, ⟨.polynomial 84, [25, 41, 47, 6, 31], ⟨359, true, (3759/20000)⟩⟩, ⟨.polynomial 85, [37, 15, 21, 13, 2, 55, 33], ⟨356, true, (64369/500000)⟩⟩, ⟨.polynomial 87, [39, 18, 7, 55, 1, 21, 25], ⟨79, true, (23281/200000)⟩⟩, ⟨.polynomial 89, [5, 31, 43, 16, 22, 10, 26], ⟨47, true, (163991/1000000)⟩⟩, ⟨.polynomial 27, [46, 13, 50, 49, 29, 44, 33], ⟨237, true, (50717/250000)⟩⟩, ⟨.polynomial 90, [31, 41, 55, 16, 59, 32, 35], ⟨26, true, (248493/1000000)⟩⟩, ⟨.polynomial 32, [20, 42, 18, 26, 19, 44, 28], ⟨68, true, (58281/250000)⟩⟩]
def state104 : List Endpoint := [⟨68, true, (58281/250000)⟩, ⟨26, true, (248493/1000000)⟩, ⟨237, true, (50717/250000)⟩, ⟨47, true, (163991/1000000)⟩, ⟨79, true, (23281/200000)⟩, ⟨356, true, (64369/500000)⟩, ⟨359, true, (3759/20000)⟩, ⟨456, true, (114567/1000000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 35, [11, 27, 31, 45, 52, 43, 29], ⟨168, true, (52807/250000)⟩⟩, ⟨.polynomial 91, [15, 29, 12, 50, 53, 43, 31], ⟨479, true, (178643/1000000)⟩⟩, ⟨.polynomial 37, [3, 63, 59], ⟨24, true, (434493/1000000)⟩⟩, ⟨.polynomial 41, [64, 3, 48], ⟨48, true, (104781/250000)⟩⟩, ⟨.polynomial 42, [7, 8, 2], ⟨49, true, (459039/1000000)⟩⟩, ⟨.polynomial 44, [7, 58, 54], ⟨239, true, (97217/250000)⟩⟩, ⟨.polynomial 50, [57, 11, 13], ⟨345, true, (67261/200000)⟩⟩, ⟨.polynomial 125, [14, 52, 50], ⟨458, true, (300567/1000000)⟩⟩]
def state105 : List Endpoint := [⟨458, true, (300567/1000000)⟩, ⟨345, true, (67261/200000)⟩, ⟨239, true, (97217/250000)⟩, ⟨49, true, (459039/1000000)⟩, ⟨48, true, (104781/250000)⟩, ⟨24, true, (434493/1000000)⟩, ⟨479, true, (178643/1000000)⟩, ⟨168, true, (52807/250000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨458, true, (300567/1000000)⟩, ⟨345, true, (67261/200000)⟩, ⟨239, true, (97217/250000)⟩, ⟨49, true, (459039/1000000)⟩, ⟨48, true, (104781/250000)⟩, ⟨24, true, (434493/1000000)⟩, ⟨479, true, (178643/1000000)⟩, ⟨168, true, (52807/250000)⟩, ⟨68, true, (58281/250000)⟩, ⟨26, true, (248493/1000000)⟩, ⟨47, true, (163991/1000000)⟩, ⟨356, true, (64369/500000)⟩, ⟨14, true, (158863/1000000)⟩, ⟨478, true, (39223/125000)⟩, ⟨145, true, (5668/15625)⟩, ⟨247, true, (182261/500000)⟩, ⟨25, true, (380719/1000000)⟩, ⟨457, true, (11047/62500)⟩, ⟨269, true, (79609/200000)⟩, ⟨179, true, (67581/500000)⟩, ⟨249, false, (872651/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 17, 18, 19, 23, 30, 32, 33, 36, 46, 48, 49, 50, 51, 52, 54, 55, 57, 58, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 55, [27, 6, 19], ⟨149, true, (81361/200000)⟩⟩, ⟨.polynomial 62, [15], ⟨134, false, (9957/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,9, false⟩, [24, 35, 39, 11, 5, 34], ⟨469, true, (155409/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [24, 20, 39, 13, 38, 2, 28], ⟨179, true, (27059/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [24, 1, 22, 37, 42, 16, 39], ⟨16, true, (61521/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [25, 11, 35, 20, 43, 17, 40], ⟨17, true, (100019/1000000)⟩⟩]
def state106 : List Endpoint := [⟨17, true, (100019/1000000)⟩, ⟨16, true, (61521/500000)⟩, ⟨179, true, (27059/200000)⟩, ⟨469, true, (155409/1000000)⟩, ⟨134, false, (9957/15625)⟩, ⟨149, true, (81361/200000)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-104781/250000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-459039/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-97217/250000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((132739/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((9957/15625),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((699433/1000000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((9957/15625),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-81361/200000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-61521/500000),[])]
def factor13 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-39223/125000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-27059/200000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-100019/1000000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-52807/250000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-64369/500000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-58281/250000),[])]
def factor25 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor34 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation37
def factor37 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor38 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-434493/1000000),[])]
def factor39 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-380719/1000000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (104781/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((104781/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (459039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((459039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (97217/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((97217/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨345, true, (67261/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((67261/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (9957/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((9957/15625):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (300567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((300567/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (5668/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((5668/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (81361/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((81361/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (61521/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((61521/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (39223/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((39223/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (27059/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((27059/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (100019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((100019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (52807/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((52807/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (64369/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((64369/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (58281/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((58281/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation37.terms (by simpa [CoordinateRelation37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (434493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((434493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (380719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((380719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((277001/1000000),(425497/1000000)), ((251147/1000000),(406671/1000000)), ((658723/1000000),(101001/125000)), ((108781/200000),(323651/500000)), ((53069/100000),(161879/250000)), ((53069/100000),(323651/500000)), ((310297/500000),(220/251)), ((71581/200000),(23653/40000)), ((116099/500000),(525243/1000000)), ((542123/1000000),(205303/250000)), ((444143/500000),1), ((162909/1000000),(114089/500000)), ((251147/1000000),(175999/500000)), ((3707/4000),1)]

def box0 : Box := [((124781/1000000),(553343/1000000)), ((127349/1000000),(241891/500000)), ((516217/1000000),(17453/20000)), ((53069/100000),(855023/1000000)), ((213121/500000),(17453/20000)), ((426287/1000000),(855023/1000000)), ((271481/500000),(220/251)), ((113901/500000),(727683/1000000)), ((52921/250000),(305191/500000)), ((259621/500000),(875247/1000000)), ((10836/15625),1), ((124781/1000000),(435899/1000000)), ((127349/1000000),(463989/1000000)), ((161117/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124781/1000000)⟩, ⟨1,3,true,(53069/100000)⟩, ⟨1,11,false,(435899/1000000)⟩, ⟨2,0,false,(553343/1000000)⟩, ⟨3,11,true,(124781/1000000)⟩, ⟨4,1,false,(241891/500000)⟩, ⟨4,2,true,(516217/1000000)⟩, ⟨5,12,false,(463989/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124781/1000000),(553343/1000000)), ((127349/1000000),(241891/500000)), ((516217/1000000),(17453/20000)), ((53069/100000),(166991/200000)), ((213121/500000),(161879/250000)), ((426287/1000000),(323651/500000)), ((271481/500000),(220/251)), ((113901/500000),(727683/1000000)), ((52921/250000),(305191/500000)), ((259621/500000),(875247/1000000)), ((173897/250000),1), ((124781/1000000),(79733/200000)), ((127349/1000000),(463989/1000000)), ((846387/1000000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(173897/250000)⟩, ⟨7,4,false,(198529/250000)⟩, ⟨8,3,false,(166991/200000)⟩, ⟨9,4,false,(161879/250000)⟩, ⟨9,11,false,(79733/200000)⟩, ⟨10,5,false,(208249/250000)⟩, ⟨11,5,false,(323651/500000)⟩, ⟨11,13,true,(846387/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124781/1000000),(236743/500000)), ((127349/1000000),(241891/500000)), ((516217/1000000),(17453/20000)), ((53069/100000),(166991/200000)), ((213121/500000),(161879/250000)), ((426287/1000000),(323651/500000)), ((271481/500000),(220/251)), ((292553/1000000),(356873/500000)), ((54683/250000),(57543/100000)), ((259621/500000),(205303/250000)), ((173897/250000),1), ((124781/1000000),(79733/200000)), ((127349/1000000),(56759/125000)), ((846387/1000000),1)]
def cutGroup2 : List Cut := [⟨12,0,false,(506923/1000000)⟩, ⟨13,8,false,(57543/100000)⟩, ⟨14,9,false,(205303/250000)⟩, ⟨14,12,false,(56759/125000)⟩, ⟨15,8,true,(54683/250000)⟩, ⟨16,0,false,(236743/500000)⟩, ⟨17,7,false,(356873/500000)⟩, ⟨18,7,true,(292553/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124781/1000000),(236743/500000)), ((127349/1000000),(241891/500000)), ((516217/1000000),(17453/20000)), ((53069/100000),(166991/200000)), ((213121/500000),(161879/250000)), ((426287/1000000),(323651/500000)), ((310297/500000),(220/251)), ((71581/200000),(21791/31250)), ((116099/500000),(525243/1000000)), ((542123/1000000),(205303/250000)), ((173897/250000),1), ((124781/1000000),(79733/200000)), ((127349/1000000),(56759/125000)), ((846387/1000000),1)]
def cutGroup3 : List Cut := [⟨19,9,true,(542123/1000000)⟩, ⟨20,8,true,(116099/500000)⟩, ⟨21,6,true,(116147/200000)⟩, ⟨22,8,false,(55273/100000)⟩, ⟨23,6,true,(310297/500000)⟩, ⟨24,7,true,(71581/200000)⟩, ⟨25,7,false,(21791/31250)⟩, ⟨26,8,false,(525243/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124781/1000000),(220169/500000)), ((177983/1000000),(241891/500000)), ((516217/1000000),(822017/1000000)), ((53069/100000),(323651/500000)), ((53069/100000),(161879/250000)), ((53069/100000),(323651/500000)), ((310297/500000),(220/251)), ((71581/200000),(21791/31250)), ((116099/500000),(525243/1000000)), ((542123/1000000),(205303/250000)), ((173897/250000),1), ((124781/1000000),(79733/200000)), ((177983/1000000),(449353/1000000)), ((846387/1000000),1)]
def cutGroup4 : List Cut := [⟨27,3,false,(323651/500000)⟩, ⟨27,5,true,(53069/100000)⟩, ⟨28,2,false,(822017/1000000)⟩, ⟨29,12,false,(449353/1000000)⟩, ⟨30,0,false,(220169/500000)⟩, ⟨30,12,true,(177983/1000000)⟩, ⟨31,1,true,(177983/1000000)⟩, ⟨32,4,true,(53069/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((277001/1000000),(425497/1000000)), ((183119/1000000),(425307/1000000)), ((53069/100000),(822017/1000000)), ((53069/100000),(323651/500000)), ((53069/100000),(161879/250000)), ((53069/100000),(323651/500000)), ((310297/500000),(220/251)), ((71581/200000),(23653/40000)), ((116099/500000),(525243/1000000)), ((542123/1000000),(205303/250000)), ((173897/250000),1), ((124781/1000000),(38841/125000)), ((177983/1000000),(449353/1000000)), ((846387/1000000),1)]
def cutGroup5 : List Cut := [⟨33,1,false,(425307/1000000)⟩, ⟨34,0,false,(425497/1000000)⟩, ⟨35,7,false,(23653/40000)⟩, ⟨36,11,false,(38841/125000)⟩, ⟨37,2,true,(53069/100000)⟩, ⟨0,0,true,(72201/500000)⟩, ⟨38,0,true,(277001/1000000)⟩, ⟨39,1,true,(183119/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((277001/1000000),(425497/1000000)), ((251147/1000000),(406671/1000000)), ((658723/1000000),(822017/1000000)), ((108781/200000),(323651/500000)), ((53069/100000),(161879/250000)), ((53069/100000),(323651/500000)), ((310297/500000),(220/251)), ((71581/200000),(23653/40000)), ((116099/500000),(525243/1000000)), ((542123/1000000),(205303/250000)), ((173897/250000),1), ((162909/1000000),(114089/500000)), ((251147/1000000),(449353/1000000)), ((846387/1000000),1)]
def cutGroup6 : List Cut := [⟨40,1,true,(251147/1000000)⟩, ⟨1,3,true,(108781/200000)⟩, ⟨1,11,false,(114089/500000)⟩, ⟨41,12,true,(251147/1000000)⟩, ⟨3,1,false,(414441/1000000)⟩, ⟨3,2,true,(658723/1000000)⟩, ⟨3,11,true,(162909/1000000)⟩, ⟨5,1,false,(406671/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨5,12,false,(175999/500000)⟩, ⟨5,13,true,(3707/4000)⟩, ⟨6,2,false,(101001/125000)⟩, ⟨6,10,true,(444143/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state106, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor9.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor9 (by simp [coordinateFactors])) (by decide +kernel)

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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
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
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  exact coordinate_false p hbox hs hstate106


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
    (hFPR : OrientHolds false (Bracket.eval W (5,6,8))) : False := by
  have hbox := BoundsRmmmpmpmm.bounds_hold p hc  hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFP hBQS hCFP hCQS hFPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmpmpmmm
