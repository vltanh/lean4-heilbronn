module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmpmmm

/-! The scalar contradiction of the BC/FS route BoundsRpmmmmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-999875882149/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2217729031749/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((537536507617/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((49730593/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((2279861999837/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-120212548467/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((6077295546569/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((15315686383379/172562500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 9) (W 1) := ⟨Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26215380153/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (979311988703/6902500000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (2727969067/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((2727969067/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (685970303/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((685970303/984390625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26215380153/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26215380153/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (65273183/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((65273183/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (979311988703/6902500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-979311988703/6902500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [[(-1,[158, 369]), (1,[189, 356]), (-1,[589, 136]), (-1,[159, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 5 1 6 8
def clause : Clause := [[(-1,[156, 389]), (-1,[168, 359]), (1,[568, 139]), (-1,[158, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 8 0 5 6 9
def clause : Clause := [[(-1,[56, 189]), (-1,[569, 18]), (1,[69, 158]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(1,[356, 189]), (-1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(1,[135, 678]), (-1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (1,[178]), (-1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (1,7,8) 6
def clause : Clause := [[(1,[178]), (-1,[167]), (-1,[678]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 6 5 1 8 9
def clause : Clause := [[(1,[158, 69]), (-1,[189, 56]), (-1,[589, 16]), (-1,[159, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 1 8 2 5 6 9
def clause : Clause := [[(-1,[256, 189]), (-1,[569, 128]), (1,[269, 158]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 7 4 5 1 8
def clause : Clause := [[(-1,[145, 678]), (1,[158, 467]), (-1,[148, 567]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.1
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.2
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 83, 88, 86, 22], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [91, 81, 90, 86, 21], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [90, 82, 0, 85, 24], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 3, [76, 70, 75, 71, 14], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [73, 67, 71, 70, 19], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [95, 60, 4, 80, 25], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 6, [96, 60, 92, 79, 22], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [1, 61, 80, 62, 23], ⟨138, true, (98979/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (98979/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 47, 75, 64, 18], ⟨248, true, (28041/250000)⟩⟩, ⟨.polynomial 9, [90, 73, 89, 74, 31], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [93, 41, 90, 45, 13], ⟨59, true, (107811/1000000)⟩⟩, ⟨.polynomial 11, [99, 53, 88, 81, 23], ⟨14, true, (62889/500000)⟩⟩, ⟨.polynomial 12, [9, 47, 89, 48, 12], ⟨15, true, (108021/1000000)⟩⟩, ⟨.polynomial 13, [69, 49, 5, 58, 19], ⟨358, true, (97939/1000000)⟩⟩, ⟨.polynomial 14, [81, 39, 73, 54, 18], ⟨279, true, (64927/500000)⟩⟩, ⟨.polynomial 15, [44, 101, 65, 2, 7, 97, 32], ⟨136, true, (29151/250000)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (29151/250000)⟩, ⟨279, true, (64927/500000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (62889/500000)⟩, ⟨59, true, (107811/1000000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨248, true, (28041/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [0, 5, 65, 3, 68, 98, 36], ⟨169, true, (114613/1000000)⟩⟩, ⟨.polynomial 17, [42, 88, 56, 82, 57, 81, 30], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 18, [61, 67, 57, 2, 60, 68, 18], ⟨346, true, (122357/1000000)⟩⟩, ⟨.polynomial 19, [55, 68, 50, 3, 54, 69, 19], ⟨356, true, (76611/500000)⟩⟩, ⟨.polynomial 20, [58, 68, 49, 73, 56, 69, 28], ⟨568, true, (168747/1000000)⟩⟩, ⟨.polynomial 21, [110, 65, 86, 9, 102, 91, 28], ⟨27, true, (133977/1000000)⟩⟩, ⟨.polynomial 22, [6, 61, 5, 78, 71, 65, 30], ⟨468, true, (501/5000)⟩⟩, ⟨.polynomial 23, [11, 2, 102, 68, 107, 59, 40], ⟨146, true, (107719/1000000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (107719/1000000)⟩, ⟨468, true, (501/5000)⟩, ⟨27, true, (133977/1000000)⟩, ⟨568, true, (168747/1000000)⟩, ⟨356, true, (76611/500000)⟩, ⟨346, true, (122357/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨169, true, (114613/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [12, 14, 68, 104, 102, 69, 27], ⟨47, true, (53427/500000)⟩⟩, ⟨.polynomial 25, [111, 54, 5, 22, 107, 17, 28], ⟨36, true, (64707/500000)⟩⟩, ⟨.polynomial 26, [108, 53, 59, 23, 15, 55, 29], ⟨69, true, (28081/200000)⟩⟩, ⟨.polynomial 27, [60, 19, 76, 63, 80, 56, 27], ⟨356, true, (34233/200000)⟩⟩, ⟨.polynomial 28, [0, 105, 110, 80, 2, 63, 48], ⟨169, true, (60351/500000)⟩⟩, ⟨.polynomial 29, [65, 80, 21, 63, 15, 59, 38], ⟨678, true, (9453/100000)⟩⟩, ⟨.polynomial 30, [116, 59, 17, 80, 29, 9, 39], ⟨68, true, (105519/1000000)⟩⟩, ⟨.polynomial 31, [17, 4, 111, 80, 24, 64, 51], ⟨689, true, (24053/200000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (24053/200000)⟩, ⟨68, true, (105519/1000000)⟩, ⟨678, true, (9453/100000)⟩, ⟨169, true, (60351/500000)⟩, ⟨356, true, (34233/200000)⟩, ⟨69, true, (28081/200000)⟩, ⟨36, true, (64707/500000)⟩, ⟨47, true, (53427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [87, 57, 24, 64, 18, 60, 35], ⟨379, true, (24679/250000)⟩⟩, ⟨.polynomial 33, [11, 114, 98], ⟨25, true, (319977/1000000)⟩⟩, ⟨.polynomial 34, [54, 8, 6], ⟨56, false, (143979/250000)⟩⟩, ⟨.polynomial 35, [10, 116, 81], ⟨45, true, (146427/500000)⟩⟩, ⟨.polynomial 36, [120, 5, 13], ⟨48, true, (298719/1000000)⟩⟩, ⟨.polynomial 37, [113, 6, 7], ⟨78, true, (293049/1000000)⟩⟩, ⟨.polynomial 38, [112, 104, 10], ⟨235, true, (71433/200000)⟩⟩, ⟨.polynomial 39, [104, 24, 71], ⟨259, true, (157927/500000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (157927/500000)⟩, ⟨235, true, (71433/200000)⟩, ⟨78, true, (293049/1000000)⟩, ⟨48, true, (298719/1000000)⟩, ⟨45, true, (146427/500000)⟩, ⟨56, false, (143979/250000)⟩, ⟨25, true, (319977/1000000)⟩, ⟨379, true, (24679/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨259, true, (157927/500000)⟩, ⟨235, true, (71433/200000)⟩, ⟨78, true, (293049/1000000)⟩, ⟨48, true, (298719/1000000)⟩, ⟨45, true, (146427/500000)⟩, ⟨56, false, (143979/250000)⟩, ⟨25, true, (319977/1000000)⟩, ⟨379, true, (24679/250000)⟩, ⟨689, true, (24053/200000)⟩, ⟨68, true, (105519/1000000)⟩, ⟨678, true, (9453/100000)⟩, ⟨169, true, (60351/500000)⟩, ⟨356, true, (34233/200000)⟩, ⟨69, true, (28081/200000)⟩, ⟨36, true, (64707/500000)⟩, ⟨146, true, (107719/1000000)⟩, ⟨468, true, (501/5000)⟩, ⟨27, true, (133977/1000000)⟩, ⟨568, true, (168747/1000000)⟩, ⟨346, true, (122357/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨136, true, (29151/250000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (62889/500000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨248, true, (28041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (979311988703/6902500000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 26, 27, 28, 30, 31, 33, 35, 37, 38, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 87, 89, 91, 95, 96, 97, 98, 100, 101, 102, 105, 106, 107, 109, 110, 113, 116, 117, 118, 120, 121, 122, 124, 126, 127, 128, 130] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [76, 28, 8], ⟨289, true, (43051/125000)⟩⟩, ⟨.polynomial 41, [22, 72, 57], ⟨137, true, (75651/250000)⟩⟩, ⟨.polynomial 42, [17, 18, 57], ⟨148, true, (300919/1000000)⟩⟩, ⟨.polynomial 43, [23, 67, 56], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 44, [38, 22, 59], ⟨156, false, (577583/1000000)⟩⟩, ⟨.polynomial 45, [30, 62, 58], ⟨589, true, (317143/1000000)⟩⟩, ⟨.polynomial 46, [62, 61, 16], ⟨178, true, (28053/100000)⟩⟩, ⟨.polynomial 47, [62, 18, 15], ⟨189, true, (333967/1000000)⟩⟩]
def state5 : List Endpoint := [⟨189, true, (333967/1000000)⟩, ⟨178, true, (28053/100000)⟩, ⟨589, true, (317143/1000000)⟩, ⟨156, false, (577583/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨148, true, (300919/1000000)⟩, ⟨137, true, (75651/250000)⟩, ⟨289, true, (43051/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [73, 44], ⟨146, true, (122023/1000000)⟩⟩, ⟨.polynomial 49, [10, 52], ⟨234, true, (116261/1000000)⟩⟩, ⟨.polynomial 50, [0], ⟨123, true, (116261/1000000)⟩⟩, ⟨.polynomial 51, [34], ⟨13, true, (108021/1000000)⟩⟩, ⟨.polynomial 52, [81], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 53, [85], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 96, 105, 107, 41, 98, 87], ⟨368, true, (46783/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [65, 94, 104, 32, 45, 60], ⟨78, false, (626307/1000000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (626307/1000000)⟩, ⟨368, true, (46783/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨123, true, (116261/1000000)⟩, ⟨234, true, (116261/1000000)⟩, ⟨146, true, (122023/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [66, 95, 105, 33, 68, 60], ⟨237, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 96, 106, 34, 109, 18], ⟨357, true, (70839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [68, 97, 107, 35, 45, 102, 40], ⟨378, true, (3781/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [69, 98, 108, 36, 48, 97, 53], ⟨178, false, (579471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [69, 39, 111, 34, 107, 18, 86], ⟨167, true, (1816/15625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 91, 34, 35, 24, 94, 17], ⟨468, true, (146507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [69, 92, 35, 36, 110, 44, 16], ⟨568, true, (993/5000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [70, 93, 36, 37, 25, 4, 76], ⟨678, true, (28901/250000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (28901/250000)⟩, ⟨568, true, (993/5000)⟩, ⟨468, true, (146507/1000000)⟩, ⟨167, true, (1816/15625)⟩, ⟨178, false, (579471/1000000)⟩, ⟨378, true, (3781/40000)⟩, ⟨357, true, (70839/500000)⟩, ⟨237, false, (24337/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [29, 83, 109, 113, 51, 46, 9], ⟨378, true, (47429/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [30, 84, 110, 114, 28, 92, 3], ⟨478, true, (6743/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [31, 85, 111, 115, 114, 3], ⟨578, true, (72069/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [72, 4, 36, 117, 113, 87, 19], ⟨169, true, (169703/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 1, 30, 117, 114, 88, 20], ⟨179, true, (118567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [13, 5, 38, 114, 33, 97, 96], ⟨456, true, (129889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 0, 110, 112, 124, 54, 53], ⟨16, true, (49721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 1, 111, 113, 112, 31], ⟨269, true, (13611/100000)⟩⟩]
def state8 : List Endpoint := [⟨269, true, (13611/100000)⟩, ⟨16, true, (49721/500000)⟩, ⟨456, true, (129889/1000000)⟩, ⟨179, true, (118567/1000000)⟩, ⟨169, true, (169703/1000000)⟩, ⟨578, true, (72069/500000)⟩, ⟨478, true, (6743/50000)⟩, ⟨378, true, (47429/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨269, true, (13611/100000)⟩, ⟨16, true, (49721/500000)⟩, ⟨456, true, (129889/1000000)⟩, ⟨179, true, (118567/1000000)⟩, ⟨169, true, (169703/1000000)⟩, ⟨478, true, (6743/50000)⟩, ⟨378, true, (47429/500000)⟩, ⟨167, true, (1816/15625)⟩, ⟨178, false, (579471/1000000)⟩, ⟨357, true, (70839/500000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (108021/1000000)⟩, ⟨123, true, (116261/1000000)⟩, ⟨146, true, (122023/1000000)⟩, ⟨178, true, (28053/100000)⟩, ⟨589, true, (317143/1000000)⟩, ⟨156, false, (577583/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨148, true, (300919/1000000)⟩, ⟨137, true, (75651/250000)⟩, ⟨289, true, (43051/125000)⟩, ⟨235, true, (71433/200000)⟩, ⟨25, true, (319977/1000000)⟩, ⟨379, true, (24679/250000)⟩, ⟨689, true, (24053/200000)⟩, ⟨68, true, (105519/1000000)⟩, ⟨356, true, (34233/200000)⟩, ⟨136, true, (29151/250000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨15, true, (108021/1000000)⟩, ⟨14, true, (62889/500000)⟩, ⟨248, true, (28041/250000)⟩, ⟨38, true, (243/2500)⟩, ⟨18, true, (107453/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 11, 12, 14, 15, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 38, 39, 40, 41, 44, 53, 54, 55, 56, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 124, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [48, 2, 79, 81, 83, 73, 30], ⟨368, true, (18733/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 64, 22, 10, 92, 25, 91], ⟨27, true, (85681/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [45, 6, 73, 31, 75, 22, 21], ⟨468, true, (154209/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [46, 7, 74, 32, 33, 65, 20], ⟨568, true, (215321/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [47, 8, 75, 33, 10, 20, 59], ⟨678, true, (29683/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 68, 72, 74, 93, 92, 6], ⟨67, true, (124093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [46, 61, 71, 11, 38, 41, 90], ⟨17, true, (99303/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [47, 62, 72, 12, 87, 29], ⟨279, true, (17323/125000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (17323/125000)⟩, ⟨17, true, (99303/1000000)⟩, ⟨67, true, (124093/1000000)⟩, ⟨678, true, (29683/250000)⟩, ⟨568, true, (215321/1000000)⟩, ⟨468, true, (154209/1000000)⟩, ⟨27, true, (85681/500000)⟩, ⟨368, true, (18733/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [26, 15, 68, 71, 70, 4], ⟨578, true, (29283/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [48, 66, 5, 73, 98, 22, 43], ⟨36, true, (166103/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [49, 67, 6, 74, 41, 60], ⟨56, false, (52681/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [50, 68, 7, 75, 34, 25, 94], ⟨236, true, (128237/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [51, 69, 8, 76, 51], ⟨156, false, (531009/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, true⟩, [52, 70, 9, 77, 51, 50], ⟨569, false, (68687/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [53, 71, 10, 78, 31, 50], ⟨689, false, (69809/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [1, 71, 73, 75, 83, 12, 34], ⟨478, true, (27319/200000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (27319/200000)⟩, ⟨689, false, (69809/200000)⟩, ⟨569, false, (68687/125000)⟩, ⟨156, false, (531009/1000000)⟩, ⟨236, true, (128237/1000000)⟩, ⟨56, false, (52681/100000)⟩, ⟨36, true, (166103/1000000)⟩, ⟨578, true, (29283/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 71, 74, 7, 44, 15, 87], ⟨367, true, (103581/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [25, 12, 74, 24, 87, 86, 85], ⟨456, true, (13111/100000)⟩⟩, ⟨.polynomial 54, [16, 104, 96], ⟨25, true, (178681/500000)⟩⟩, ⟨.polynomial 55, [9, 13, 2], ⟨37, true, (393777/1000000)⟩⟩, ⟨.polynomial 56, [106, 14, 80], ⟨56, true, (310093/1000000)⟩⟩, ⟨.polynomial 57, [9, 100, 49], ⟨235, true, (196201/500000)⟩⟩, ⟨.polynomial 58, [10, 99, 5], ⟨237, true, (162409/500000)⟩⟩, ⟨.polynomial 59, [11, 23, 94], ⟨239, true, (357347/1000000)⟩⟩]
def state11 : List Endpoint := [⟨239, true, (357347/1000000)⟩, ⟨237, true, (162409/500000)⟩, ⟨235, true, (196201/500000)⟩, ⟨56, true, (310093/1000000)⟩, ⟨37, true, (393777/1000000)⟩, ⟨25, true, (178681/500000)⟩, ⟨456, true, (13111/100000)⟩, ⟨367, true, (103581/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [105, 103, 6], ⟨245, true, (31711/100000)⟩⟩, ⟨.polynomial 61, [103, 17, 83], ⟨259, true, (40573/125000)⟩⟩, ⟨.polynomial 62, [102, 26, 52], ⟨289, true, (559/1600)⟩⟩, ⟨.polynomial 63, [36, 52, 85], ⟨359, true, (166697/500000)⟩⟩, ⟨.polynomial 64, [57, 11, 35], ⟨137, true, (336409/1000000)⟩⟩, ⟨.polynomial 65, [58, 100, 33], ⟨139, true, (379307/1000000)⟩⟩, ⟨.polynomial 66, [45, 27, 87], ⟨148, true, (23077/62500)⟩⟩, ⟨.polynomial 67, [98, 96, 34], ⟨149, true, (304567/1000000)⟩⟩]
def state12 : List Endpoint := [⟨149, true, (304567/1000000)⟩, ⟨148, true, (23077/62500)⟩, ⟨139, true, (379307/1000000)⟩, ⟨137, true, (336409/1000000)⟩, ⟨359, true, (166697/500000)⟩, ⟨289, true, (559/1600)⟩, ⟨259, true, (40573/125000)⟩, ⟨245, true, (31711/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [16, 97, 87], ⟨489, true, (64519/200000)⟩⟩, ⟨.polynomial 69, [96, 93, 40], ⟨156, true, (18889/62500)⟩⟩, ⟨.polynomial 70, [25, 92, 89], ⟨589, true, (66483/200000)⟩⟩, ⟨.polynomial 71, [42, 92, 30], ⟨178, true, (81989/250000)⟩⟩, ⟨.polynomial 72, [93, 40, 62], ⟨189, true, (47871/125000)⟩⟩, ⟨.polynomial 0, [128, 68, 127, 126, 91], ⟨13, true, (54049/500000)⟩⟩, ⟨.polynomial 1, [129, 123, 19, 72, 91], ⟨28, true, (56633/500000)⟩⟩, ⟨.polynomial 2, [129, 124, 0, 70, 93], ⟨18, true, (111271/1000000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (111271/1000000)⟩, ⟨28, true, (56633/500000)⟩, ⟨13, true, (54049/500000)⟩, ⟨189, true, (47871/125000)⟩, ⟨178, true, (81989/250000)⟩, ⟨589, true, (66483/200000)⟩, ⟨156, true, (18889/62500)⟩, ⟨489, true, (64519/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨18, true, (111271/1000000)⟩, ⟨28, true, (56633/500000)⟩, ⟨13, true, (54049/500000)⟩, ⟨189, true, (47871/125000)⟩, ⟨178, true, (81989/250000)⟩, ⟨589, true, (66483/200000)⟩, ⟨156, true, (18889/62500)⟩, ⟨489, true, (64519/200000)⟩, ⟨149, true, (304567/1000000)⟩, ⟨148, true, (23077/62500)⟩, ⟨139, true, (379307/1000000)⟩, ⟨137, true, (336409/1000000)⟩, ⟨359, true, (166697/500000)⟩, ⟨289, true, (559/1600)⟩, ⟨259, true, (40573/125000)⟩, ⟨245, true, (31711/100000)⟩, ⟨239, true, (357347/1000000)⟩, ⟨237, true, (162409/500000)⟩, ⟨235, true, (196201/500000)⟩, ⟨56, true, (310093/1000000)⟩, ⟨37, true, (393777/1000000)⟩, ⟨25, true, (178681/500000)⟩, ⟨367, true, (103581/1000000)⟩, ⟨689, false, (69809/200000)⟩, ⟨156, false, (531009/1000000)⟩, ⟨56, false, (52681/100000)⟩, ⟨36, true, (166103/1000000)⟩, ⟨17, true, (99303/1000000)⟩, ⟨67, true, (124093/1000000)⟩, ⟨678, true, (29683/250000)⟩, ⟨568, true, (215321/1000000)⟩, ⟨468, true, (154209/1000000)⟩, ⟨27, true, (85681/500000)⟩, ⟨368, true, (18733/200000)⟩, ⟨16, true, (49721/500000)⟩, ⟨179, true, (118567/1000000)⟩, ⟨167, true, (1816/15625)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨68, true, (105519/1000000)⟩, ⟨356, true, (34233/200000)⟩, ⟨358, true, (97939/1000000)⟩, ⟨248, true, (28041/250000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 29, 30, 33, 34, 35, 36, 37, 38, 39, 41, 43, 47, 50, 51, 52, 67, 68, 70, 73, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [88, 85, 16, 43, 52], ⟨234, true, (23873/200000)⟩⟩, ⟨.polynomial 4, [87, 15, 86, 85, 56], ⟨269, true, (137287/1000000)⟩⟩, ⟨.polynomial 5, [97, 80, 4, 20, 62], ⟨123, true, (122031/1000000)⟩⟩, ⟨.polynomial 6, [98, 45, 96, 91, 59], ⟨38, true, (9781/100000)⟩⟩, ⟨.polynomial 7, [1, 46, 92, 82, 60], ⟨138, true, (50793/500000)⟩⟩, ⟨.polynomial 73, [86, 0, 84, 83, 44], ⟨358, true, (53459/500000)⟩⟩, ⟨.polynomial 74, [5, 80, 21, 85, 44], ⟨248, true, (66327/500000)⟩⟩, ⟨.polynomial 75, [100, 74, 98, 48, 32], ⟨357, true, (152731/1000000)⟩⟩]
def state14 : List Endpoint := [⟨357, true, (152731/1000000)⟩, ⟨248, true, (66327/500000)⟩, ⟨358, true, (53459/500000)⟩, ⟨138, true, (50793/500000)⟩, ⟨38, true, (9781/100000)⟩, ⟨123, true, (122031/1000000)⟩, ⟨269, true, (137287/1000000)⟩, ⟨234, true, (23873/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [99, 38, 98, 75, 33], ⟨578, true, (80263/500000)⟩⟩, ⟨.polynomial 11, [103, 17, 98, 96, 62], ⟨14, true, (130349/1000000)⟩⟩, ⟨.polynomial 12, [10, 78, 99, 79, 54], ⟨15, true, (13567/125000)⟩⟩, ⟨.polynomial 14, [96, 73, 24, 82, 58], ⟨279, true, (69623/500000)⟩⟩, ⟨.polynomial 15, [76, 105, 45, 1, 7, 31, 69], ⟨136, true, (60587/500000)⟩⟩, ⟨.polynomial 77, [16, 32, 18, 47, 81, 53, 59], ⟨69, true, (48141/250000)⟩⟩, ⟨.polynomial 78, [48, 8, 78, 107, 14, 55, 65], ⟨68, true, (13437/125000)⟩⟩, ⟨.polynomial 18, [24, 92, 22, 2, 23, 48, 59], ⟨346, true, (73881/500000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (73881/500000)⟩, ⟨68, true, (13437/125000)⟩, ⟨69, true, (48141/250000)⟩, ⟨136, true, (60587/500000)⟩, ⟨279, true, (69623/500000)⟩, ⟨15, true, (13567/125000)⟩, ⟨14, true, (130349/1000000)⟩, ⟨578, true, (80263/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [111, 86, 34, 43, 37, 27, 76], ⟨127, true, (38297/200000)⟩⟩, ⟨.polynomial 27, [83, 12, 94, 86, 29, 81, 61], ⟨356, true, (3591/20000)⟩⟩, ⟨.polynomial 28, [0, 107, 37, 28, 44, 86, 78], ⟨169, true, (170869/1000000)⟩⟩, ⟨.polynomial 80, [100, 55, 95, 41, 99, 86, 70], ⟨467, true, (4719/50000)⟩⟩, ⟨.polynomial 81, [115, 50, 38, 5, 41, 53, 80], ⟨268, true, (2729/25000)⟩⟩, ⟨.polynomial 30, [114, 85, 10, 54, 23, 51, 72], ⟨68, true, (11179/100000)⟩⟩, ⟨.polynomial 31, [16, 8, 112, 99, 18, 88, 82], ⟨689, true, (6413/50000)⟩⟩, ⟨.polynomial 82, [102, 21, 16, 100, 111, 95, 46], ⟨234, true, (7313/50000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (7313/50000)⟩, ⟨689, true, (6413/50000)⟩, ⟨68, true, (11179/100000)⟩, ⟨268, true, (2729/25000)⟩, ⟨467, true, (4719/50000)⟩, ⟨169, true, (170869/1000000)⟩, ⟨356, true, (3591/20000)⟩, ⟨127, true, (38297/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [102, 86, 19, 89, 18, 59, 70], ⟨379, true, (12907/125000)⟩⟩, ⟨.polynomial 36, [117, 3, 56], ⟨48, true, (358999/1000000)⟩⟩, ⟨.polynomial 37, [54, 4, 55], ⟨78, true, (70923/200000)⟩⟩, ⟨.polynomial 39, [110, 15, 92], ⟨259, true, (162623/500000)⟩⟩, ⟨.polynomial 40, [7, 26, 5], ⟨289, true, (374707/1000000)⟩⟩, ⟨.polynomial 83, [9, 100, 92], ⟨469, true, (14019/50000)⟩⟩, ⟨.polynomial 45, [21, 95, 92], ⟨589, true, (173263/500000)⟩⟩, ⟨.polynomial 47, [95, 12, 8], ⟨189, true, (392129/1000000)⟩⟩]
def state17 : List Endpoint := [⟨189, true, (392129/1000000)⟩, ⟨589, true, (173263/500000)⟩, ⟨469, true, (14019/50000)⟩, ⟨289, true, (374707/1000000)⟩, ⟨259, true, (162623/500000)⟩, ⟨78, true, (70923/200000)⟩, ⟨48, true, (358999/1000000)⟩, ⟨379, true, (12907/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨189, true, (392129/1000000)⟩, ⟨589, true, (173263/500000)⟩, ⟨469, true, (14019/50000)⟩, ⟨289, true, (374707/1000000)⟩, ⟨259, true, (162623/500000)⟩, ⟨78, true, (70923/200000)⟩, ⟨48, true, (358999/1000000)⟩, ⟨379, true, (12907/125000)⟩, ⟨234, true, (7313/50000)⟩, ⟨689, true, (6413/50000)⟩, ⟨68, true, (11179/100000)⟩, ⟨268, true, (2729/25000)⟩, ⟨356, true, (3591/20000)⟩, ⟨127, true, (38297/200000)⟩, ⟨346, true, (73881/500000)⟩, ⟨69, true, (48141/250000)⟩, ⟨136, true, (60587/500000)⟩, ⟨15, true, (13567/125000)⟩, ⟨14, true, (130349/1000000)⟩, ⟨357, true, (152731/1000000)⟩, ⟨358, true, (53459/500000)⟩, ⟨138, true, (50793/500000)⟩, ⟨38, true, (9781/100000)⟩, ⟨18, true, (111271/1000000)⟩, ⟨28, true, (56633/500000)⟩, ⟨178, true, (81989/250000)⟩, ⟨156, true, (18889/62500)⟩, ⟨489, true, (64519/200000)⟩, ⟨148, true, (23077/62500)⟩, ⟨245, true, (31711/100000)⟩, ⟨237, true, (162409/500000)⟩, ⟨56, true, (310093/1000000)⟩, ⟨37, true, (393777/1000000)⟩, ⟨25, true, (178681/500000)⟩, ⟨367, true, (103581/1000000)⟩, ⟨156, false, (531009/1000000)⟩, ⟨56, false, (52681/100000)⟩, ⟨36, true, (166103/1000000)⟩, ⟨17, true, (99303/1000000)⟩, ⟨67, true, (124093/1000000)⟩, ⟨27, true, (85681/500000)⟩, ⟨368, true, (18733/200000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 21, 22, 24, 26, 27, 28, 32, 33, 36, 38, 39, 41, 47, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 64, 65, 69, 70, 71, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [2, 49], ⟨146, true, (61313/500000)⟩⟩, ⟨.polynomial 50, [9], ⟨123, true, (7313/50000)⟩⟩, ⟨.polynomial 51, [19], ⟨13, true, (13567/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [64, 83, 91, 43, 25, 88, 23], ⟨378, true, (6069/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [64, 23, 92, 36, 26, 61], ⟨78, false, (124077/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [65, 24, 93, 37, 28, 26, 52], ⟨178, false, (11477/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [65, 80, 21, 43, 12, 82, 33], ⟨468, true, (168523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [66, 81, 22, 44, 94, 27, 8], ⟨568, true, (220307/1000000)⟩⟩]
def state18 : List Endpoint := [⟨568, true, (220307/1000000)⟩, ⟨468, true, (168523/1000000)⟩, ⟨178, false, (11477/20000)⟩, ⟨78, false, (124077/200000)⟩, ⟨378, true, (6069/62500)⟩, ⟨13, true, (13567/125000)⟩, ⟨123, true, (7313/50000)⟩, ⟨146, true, (61313/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [67, 82, 23, 45, 13, 4, 70], ⟨678, true, (61587/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [67, 2, 19, 98, 47, 80, 34], ⟨167, true, (123429/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [46, 77, 49, 98, 100, 22], ⟨357, true, (154211/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [47, 78, 50, 99, 33, 31, 52], ⟨378, true, (48759/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 79, 51, 100, 18, 84, 5], ⟨478, true, (15329/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [49, 80, 52, 101, 100, 5], ⟨578, true, (80703/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [71, 6, 24, 45, 100, 82, 14], ⟨169, true, (49707/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [72, 1, 20, 103, 32, 84], ⟨157, true, (93623/1000000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (93623/1000000)⟩, ⟨169, true, (49707/250000)⟩, ⟨578, true, (80703/500000)⟩, ⟨478, true, (15329/100000)⟩, ⟨378, true, (48759/500000)⟩, ⟨357, true, (154211/1000000)⟩, ⟨167, true, (123429/1000000)⟩, ⟨678, true, (61587/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 2, 21, 104, 102, 84, 16], ⟨179, true, (62369/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 8, 27, 56, 109, 47, 102], ⟨236, true, (33693/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [60, 52, 97, 0, 47, 96, 91], ⟨456, true, (16977/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 0, 100, 102, 110, 37, 36], ⟨16, true, (100127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 1, 101, 103, 102, 24], ⟨269, true, (4293/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [76, 2, 102, 104, 106, 97, 41], ⟨368, true, (759/8000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [73, 7, 96, 38, 98, 50, 49], ⟨468, true, (170551/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [74, 8, 97, 39, 43, 92, 24], ⟨568, true, (73/320)⟩⟩]
def state20 : List Endpoint := [⟨568, true, (73/320)⟩, ⟨468, true, (170551/1000000)⟩, ⟨368, true, (759/8000)⟩, ⟨269, true, (4293/31250)⟩, ⟨16, true, (100127/1000000)⟩, ⟨456, true, (16977/125000)⟩, ⟨236, true, (33693/250000)⟩, ⟨179, true, (62369/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [75, 9, 98, 40, 12, 49, 86], ⟨678, true, (125969/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [75, 9, 96, 98, 114, 56, 5], ⟨67, true, (32307/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [74, 88, 96, 13, 44, 49, 112], ⟨17, true, (50211/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [75, 89, 97, 14, 109, 30], ⟨279, true, (142627/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [63, 18, 95, 12, 106, 105, 42], ⟨347, true, (180483/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [64, 19, 96, 13, 101, 57, 6], ⟨478, true, (155051/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [65, 20, 97, 14, 99, 6], ⟨578, true, (161767/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [78, 95, 7, 57, 121, 28, 53], ⟨36, true, (2606/15625)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (2606/15625)⟩, ⟨578, true, (161767/1000000)⟩, ⟨478, true, (155051/1000000)⟩, ⟨347, true, (180483/1000000)⟩, ⟨279, true, (142627/1000000)⟩, ⟨17, true, (50211/500000)⟩, ⟨67, true, (32307/250000)⟩, ⟨678, true, (125969/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨36, true, (2606/15625)⟩, ⟨578, true, (161767/1000000)⟩, ⟨478, true, (155051/1000000)⟩, ⟨347, true, (180483/1000000)⟩, ⟨279, true, (142627/1000000)⟩, ⟨17, true, (50211/500000)⟩, ⟨67, true, (32307/250000)⟩, ⟨678, true, (125969/1000000)⟩, ⟨568, true, (73/320)⟩, ⟨468, true, (170551/1000000)⟩, ⟨368, true, (759/8000)⟩, ⟨269, true, (4293/31250)⟩, ⟨16, true, (100127/1000000)⟩, ⟨456, true, (16977/125000)⟩, ⟨179, true, (62369/500000)⟩, ⟨157, true, (93623/1000000)⟩, ⟨169, true, (49707/250000)⟩, ⟨357, true, (154211/1000000)⟩, ⟨167, true, (123429/1000000)⟩, ⟨178, false, (11477/20000)⟩, ⟨13, true, (13567/125000)⟩, ⟨123, true, (7313/50000)⟩, ⟨146, true, (61313/500000)⟩, ⟨589, true, (173263/500000)⟩, ⟨469, true, (14019/50000)⟩, ⟨379, true, (12907/125000)⟩, ⟨234, true, (7313/50000)⟩, ⟨689, true, (6413/50000)⟩, ⟨68, true, (11179/100000)⟩, ⟨268, true, (2729/25000)⟩, ⟨356, true, (3591/20000)⟩, ⟨127, true, (38297/200000)⟩, ⟨15, true, (13567/125000)⟩, ⟨358, true, (53459/500000)⟩, ⟨38, true, (9781/100000)⟩, ⟨28, true, (56633/500000)⟩, ⟨178, true, (81989/250000)⟩, ⟨156, true, (18889/62500)⟩, ⟨237, true, (162409/500000)⟩, ⟨25, true, (178681/500000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 26, 29, 30, 31, 33, 34, 39, 40, 41, 42, 43, 44, 45, 49, 52, 54, 56, 57, 58, 62, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [45, 62, 8, 37, 32, 55], ⟨56, false, (511651/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [46, 63, 9, 38, 42, 43, 75], ⟨346, false, (190957/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [47, 64, 10, 39, 47], ⟨156, false, (103641/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [48, 65, 11, 40, 26, 46], ⟨689, false, (326697/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [49, 40, 5, 19, 43, 93, 39], ⟨27, true, (49639/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 65, 68, 6, 35, 15, 77], ⟨367, true, (104869/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [25, 13, 68, 24, 27, 44, 89], ⟨236, true, (7113/50000)⟩⟩, ⟨.polynomial 54, [2, 93, 85], ⟨25, true, (96139/250000)⟩⟩]
def state22 : List Endpoint := [⟨25, true, (96139/250000)⟩, ⟨236, true, (7113/50000)⟩, ⟨367, true, (104869/1000000)⟩, ⟨27, true, (49639/250000)⟩, ⟨689, false, (326697/1000000)⟩, ⟨156, false, (103641/200000)⟩, ⟨346, false, (190957/500000)⟩, ⟨56, false, (511651/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 55, [8, 14, 2], ⟨37, true, (400881/1000000)⟩⟩, ⟨.polynomial 56, [95, 15, 74], ⟨56, true, (78807/250000)⟩⟩, ⟨.polynomial 57, [3, 89, 40], ⟨235, true, (41481/100000)⟩⟩, ⟨.polynomial 58, [4, 88, 5], ⟨237, true, (340129/1000000)⟩⟩, ⟨.polynomial 60, [93, 91, 25], ⟨245, true, (40227/125000)⟩⟩, ⟨.polynomial 84, [91, 44, 28], ⟨125, true, (94527/250000)⟩⟩, ⟨.polynomial 85, [93, 43, 22], ⟨258, true, (86057/200000)⟩⟩, ⟨.polynomial 61, [93, 19, 78], ⟨259, true, (328627/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (328627/1000000)⟩, ⟨258, true, (86057/200000)⟩, ⟨125, true, (94527/250000)⟩, ⟨245, true, (40227/125000)⟩, ⟨237, true, (340129/1000000)⟩, ⟨235, true, (41481/100000)⟩, ⟨56, true, (78807/250000)⟩, ⟨37, true, (400881/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [45, 27, 43], ⟨289, true, (93699/250000)⟩⟩, ⟨.polynomial 86, [20, 42, 85], ⟨349, true, (376739/1000000)⟩⟩, ⟨.polynomial 63, [35, 43, 81], ⟨359, true, (350467/1000000)⟩⟩, ⟨.polynomial 87, [90, 88, 34], ⟨145, true, (279623/1000000)⟩⟩, ⟨.polynomial 66, [42, 29, 82], ⟨148, true, (386177/1000000)⟩⟩, ⟨.polynomial 67, [90, 89, 35], ⟨149, true, (155369/500000)⟩⟩, ⟨.polynomial 68, [24, 90, 82], ⟨489, true, (341051/1000000)⟩⟩, ⟨.polynomial 70, [24, 86, 83], ⟨589, true, (347767/1000000)⟩⟩]
def state24 : List Endpoint := [⟨589, true, (347767/1000000)⟩, ⟨489, true, (341051/1000000)⟩, ⟨149, true, (155369/500000)⟩, ⟨148, true, (386177/1000000)⟩, ⟨145, true, (279623/1000000)⟩, ⟨359, true, (350467/1000000)⟩, ⟨349, true, (376739/1000000)⟩, ⟨289, true, (93699/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [42, 86, 31], ⟨178, true, (171199/500000)⟩⟩, ⟨.polynomial 72, [87, 41, 52], ⟨189, true, (52511/125000)⟩⟩, ⟨.polynomial 1, [116, 111, 18, 60, 84], ⟨28, true, (2331/20000)⟩⟩, ⟨.polynomial 2, [116, 112, 0, 59, 86], ⟨18, true, (1748/15625)⟩⟩, ⟨.polynomial 6, [118, 61, 116, 111, 82], ⟨38, true, (98919/1000000)⟩⟩, ⟨.polynomial 7, [50, 62, 112, 102, 83], ⟨138, true, (53241/500000)⟩⟩, ⟨.polynomial 73, [106, 0, 104, 103, 72], ⟨358, true, (107757/1000000)⟩⟩, ⟨.polynomial 88, [105, 103, 13, 41, 29], ⟨389, true, (23247/200000)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (23247/200000)⟩, ⟨358, true, (107757/1000000)⟩, ⟨138, true, (53241/500000)⟩, ⟨38, true, (98919/1000000)⟩, ⟨18, true, (1748/15625)⟩, ⟨28, true, (2331/20000)⟩, ⟨189, true, (52511/125000)⟩, ⟨178, true, (171199/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [58, 102, 19, 106, 73], ⟨248, true, (71129/500000)⟩⟩, ⟨.polynomial 75, [121, 98, 119, 63, 32], ⟨357, true, (7939/50000)⟩⟩, ⟨.polynomial 89, [66, 35, 120, 101, 89], ⟨157, true, (23417/250000)⟩⟩, ⟨.polynomial 76, [121, 43, 120, 100, 34], ⟨578, true, (167609/1000000)⟩⟩, ⟨.polynomial 11, [125, 14, 120, 118, 87], ⟨14, true, (131453/1000000)⟩⟩, ⟨.polynomial 12, [9, 103, 121, 104, 80], ⟨15, true, (108617/1000000)⟩⟩, ⟨.polynomial 14, [118, 98, 21, 106, 84], ⟨279, true, (142639/1000000)⟩⟩, ⟨.polynomial 90, [60, 124, 9, 31, 122, 1, 97], ⟨128, true, (3481/20000)⟩⟩]
def state26 : List Endpoint := [⟨128, true, (3481/20000)⟩, ⟨279, true, (142639/1000000)⟩, ⟨15, true, (108617/1000000)⟩, ⟨14, true, (131453/1000000)⟩, ⟨578, true, (167609/1000000)⟩, ⟨157, true, (23417/250000)⟩, ⟨357, true, (7939/50000)⟩, ⟨248, true, (71129/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [102, 128, 50, 2, 10, 30, 95], ⟨136, true, (123689/1000000)⟩⟩, ⟨.polynomial 77, [15, 31, 17, 53, 107, 69, 86], ⟨69, true, (105823/500000)⟩⟩, ⟨.polynomial 18, [21, 114, 19, 1, 20, 52, 85], ⟨346, true, (155913/1000000)⟩⟩, ⟨.polynomial 91, [35, 18, 28, 48, 16, 8, 98], ⟨127, true, (105989/500000)⟩⟩, ⟨.polynomial 92, [123, 18, 108, 4, 28, 106, 89], ⟨269, true, (28163/200000)⟩⟩, ⟨.polynomial 27, [109, 15, 117, 112, 26, 107, 88], ⟨356, true, (183831/1000000)⟩⟩, ⟨.polynomial 93, [26, 53, 25, 111, 116, 64, 91], ⟨467, true, (1538/15625)⟩⟩, ⟨.polynomial 30, [135, 109, 9, 57, 67, 55, 97], ⟨68, true, (56821/500000)⟩⟩]
def state27 : List Endpoint := [⟨68, true, (56821/500000)⟩, ⟨467, true, (1538/15625)⟩, ⟨356, true, (183831/1000000)⟩, ⟨269, true, (28163/200000)⟩, ⟨127, true, (105989/500000)⟩, ⟨346, true, (155913/1000000)⟩, ⟨69, true, (105823/500000)⟩, ⟨136, true, (123689/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨68, true, (56821/500000)⟩, ⟨467, true, (1538/15625)⟩, ⟨356, true, (183831/1000000)⟩, ⟨269, true, (28163/200000)⟩, ⟨127, true, (105989/500000)⟩, ⟨346, true, (155913/1000000)⟩, ⟨69, true, (105823/500000)⟩, ⟨136, true, (123689/1000000)⟩, ⟨279, true, (142639/1000000)⟩, ⟨15, true, (108617/1000000)⟩, ⟨14, true, (131453/1000000)⟩, ⟨578, true, (167609/1000000)⟩, ⟨157, true, (23417/250000)⟩, ⟨357, true, (7939/50000)⟩, ⟨248, true, (71129/500000)⟩, ⟨389, true, (23247/200000)⟩, ⟨358, true, (107757/1000000)⟩, ⟨138, true, (53241/500000)⟩, ⟨38, true, (98919/1000000)⟩, ⟨18, true, (1748/15625)⟩, ⟨28, true, (2331/20000)⟩, ⟨178, true, (171199/500000)⟩, ⟨489, true, (341051/1000000)⟩, ⟨148, true, (386177/1000000)⟩, ⟨125, true, (94527/250000)⟩, ⟨245, true, (40227/125000)⟩, ⟨237, true, (340129/1000000)⟩, ⟨235, true, (41481/100000)⟩, ⟨56, true, (78807/250000)⟩, ⟨37, true, (400881/1000000)⟩, ⟨25, true, (96139/250000)⟩, ⟨236, true, (7113/50000)⟩, ⟨367, true, (104869/1000000)⟩, ⟨689, false, (326697/1000000)⟩, ⟨156, false, (103641/200000)⟩, ⟨56, false, (511651/1000000)⟩, ⟨36, true, (2606/15625)⟩, ⟨17, true, (50211/500000)⟩, ⟨67, true, (32307/250000)⟩, ⟨678, true, (125969/1000000)⟩, ⟨568, true, (73/320)⟩, ⟨468, true, (170551/1000000)⟩, ⟨368, true, (759/8000)⟩, ⟨179, true, (62369/500000)⟩, ⟨169, true, (49707/250000)⟩, ⟨167, true, (123429/1000000)⟩, ⟨123, true, (7313/50000)⟩, ⟨469, true, (14019/50000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 53, 54, 55, 56, 57, 58, 62, 64, 66, 69, 72, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 94, [27, 69, 24, 42, 46, 40, 57], ⟨268, true, (1922/15625)⟩⟩, ⟨.polynomial 82, [82, 4, 15, 80, 91, 48, 34], ⟨234, true, (40099/250000)⟩⟩, ⟨.polynomial 95, [76, 81, 19, 73, 18, 46, 59], ⟨689, true, (5279/40000)⟩⟩, ⟨.polynomial 32, [83, 70, 20, 73, 19, 46, 55], ⟨379, true, (10471/100000)⟩⟩, ⟨.polynomial 36, [98, 4, 45], ⟨48, true, (377193/1000000)⟩⟩, ⟨.polynomial 37, [43, 5, 44], ⟨78, true, (368839/1000000)⟩⟩, ⟨.polynomial 96, [94, 90, 7], ⟨247, true, (17777/62500)⟩⟩, ⟨.polynomial 40, [6, 10, 4], ⟨289, true, (197899/500000)⟩⟩]
def state28 : List Endpoint := [⟨289, true, (197899/500000)⟩, ⟨247, true, (17777/62500)⟩, ⟨78, true, (368839/1000000)⟩, ⟨48, true, (377193/1000000)⟩, ⟨379, true, (10471/100000)⟩, ⟨689, true, (5279/40000)⟩, ⟨234, true, (40099/250000)⟩, ⟨268, true, (1922/15625)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 97, [86, 84, 20], ⟨145, true, (69917/250000)⟩⟩, ⟨.polynomial 83, [10, 84, 77], ⟨469, true, (17777/62500)⟩⟩, ⟨.polynomial 98, [22, 82, 55], ⟨156, true, (310097/1000000)⟩⟩, ⟨.polynomial 45, [22, 81, 78], ⟨589, true, (353609/1000000)⟩⟩, ⟨.polynomial 47, [81, 56, 9], ⟨189, true, (423803/1000000)⟩⟩, ⟨.polynomial 48, [3, 67], ⟨146, true, (62199/500000)⟩⟩, ⟨.polynomial 50, [12], ⟨123, true, (40099/250000)⟩⟩, ⟨.polynomial 51, [24], ⟨13, true, (108617/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (108617/1000000)⟩, ⟨123, true, (40099/250000)⟩, ⟨146, true, (62199/500000)⟩, ⟨189, true, (423803/1000000)⟩, ⟨589, true, (353609/1000000)⟩, ⟨156, true, (310097/1000000)⟩, ⟨469, true, (17777/62500)⟩, ⟨145, true, (69917/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [7], ⟨134, false, (180083/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [82, 30, 110, 46, 36, 34, 69], ⟨178, false, (283331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 97, 24, 54, 13, 99, 40], ⟨468, true, (174441/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [82, 0, 19, 113, 56, 95, 40], ⟨167, true, (62761/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [55, 92, 58, 113, 115, 22], ⟨357, true, (79779/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [56, 93, 59, 114, 16, 98, 2], ⟨478, true, (159459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [84, 62, 22, 50, 113, 95, 9], ⟨169, true, (52993/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [85, 34, 17, 116, 32, 97], ⟨157, true, (94407/1000000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (94407/1000000)⟩, ⟨169, true, (52993/250000)⟩, ⟨478, true, (159459/1000000)⟩, ⟨357, true, (79779/500000)⟩, ⟨167, true, (62761/500000)⟩, ⟨468, true, (174441/1000000)⟩, ⟨178, false, (283331/500000)⟩, ⟨134, false, (180083/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 35, 18, 117, 115, 97, 11], ⟨179, true, (128099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [73, 57, 109, 56, 50, 108, 103], ⟨456, true, (68551/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [86, 0, 112, 114, 122, 36, 35], ⟨16, true, (100287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 17, 30, 115, 117, 108, 42], ⟨368, true, (19093/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 103, 36, 21, 118, 109, 43], ⟨378, true, (5027/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [85, 6, 108, 36, 110, 52, 51], ⟨468, true, (8849/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [86, 7, 109, 37, 46, 104, 18], ⟨568, true, (230843/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [87, 8, 110, 38, 2, 52, 98], ⟨678, true, (12893/100000)⟩⟩]
def state31 : List Endpoint := [⟨678, true, (12893/100000)⟩, ⟨568, true, (230843/1000000)⟩, ⟨468, true, (8849/50000)⟩, ⟨378, true, (5027/50000)⟩, ⟨368, true, (19093/200000)⟩, ⟨16, true, (100287/1000000)⟩, ⟨456, true, (68551/500000)⟩, ⟨179, true, (128099/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨678, true, (12893/100000)⟩, ⟨568, true, (230843/1000000)⟩, ⟨468, true, (8849/50000)⟩, ⟨368, true, (19093/200000)⟩, ⟨16, true, (100287/1000000)⟩, ⟨456, true, (68551/500000)⟩, ⟨179, true, (128099/1000000)⟩, ⟨157, true, (94407/1000000)⟩, ⟨169, true, (52993/250000)⟩, ⟨478, true, (159459/1000000)⟩, ⟨357, true, (79779/500000)⟩, ⟨167, true, (62761/500000)⟩, ⟨178, false, (283331/500000)⟩, ⟨134, false, (180083/250000)⟩, ⟨13, true, (108617/1000000)⟩, ⟨123, true, (40099/250000)⟩, ⟨146, true, (62199/500000)⟩, ⟨589, true, (353609/1000000)⟩, ⟨156, true, (310097/1000000)⟩, ⟨469, true, (17777/62500)⟩, ⟨289, true, (197899/500000)⟩, ⟨379, true, (10471/100000)⟩, ⟨689, true, (5279/40000)⟩, ⟨234, true, (40099/250000)⟩, ⟨268, true, (1922/15625)⟩, ⟨356, true, (183831/1000000)⟩, ⟨127, true, (105989/500000)⟩, ⟨346, true, (155913/1000000)⟩, ⟨15, true, (108617/1000000)⟩, ⟨14, true, (131453/1000000)⟩, ⟨578, true, (167609/1000000)⟩, ⟨358, true, (107757/1000000)⟩, ⟨38, true, (98919/1000000)⟩, ⟨18, true, (1748/15625)⟩, ⟨28, true, (2331/20000)⟩, ⟨178, true, (171199/500000)⟩, ⟨148, true, (386177/1000000)⟩, ⟨237, true, (340129/1000000)⟩, ⟨56, true, (78807/250000)⟩, ⟨25, true, (96139/250000)⟩, ⟨156, false, (103641/200000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 28, 29, 30, 31, 34, 36, 37, 41, 42, 43, 48, 50, 51, 52, 53, 55, 58, 60, 62, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 7, 68, 70, 86, 38, 4], ⟨67, true, (32521/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [47, 60, 68, 10, 30, 34, 84], ⟨17, true, (2013/20000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [48, 61, 69, 11, 81, 22], ⟨279, true, (72721/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [43, 14, 67, 10, 78, 77, 30], ⟨347, true, (183413/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [44, 15, 68, 11, 73, 40, 6], ⟨478, true, (80457/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [50, 66, 6, 23, 92, 19, 37], ⟨36, true, (83761/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [51, 67, 7, 24, 34, 61], ⟨56, false, (508439/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [52, 68, 8, 25, 49, 20, 80], ⟨346, false, (373931/1000000)⟩⟩]
def state32 : List Endpoint := [⟨346, false, (373931/1000000)⟩, ⟨56, false, (508439/1000000)⟩, ⟨36, true, (83761/500000)⟩, ⟨478, true, (80457/500000)⟩, ⟨347, true, (183413/1000000)⟩, ⟨279, true, (72721/500000)⟩, ⟨17, true, (2013/20000)⟩, ⟨67, true, (32521/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [53, 69, 9, 26, 53], ⟨156, false, (515487/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [54, 70, 10, 27, 26, 52], ⟨689, false, (3993/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [55, 45, 40, 17, 49, 98, 44], ⟨27, true, (107293/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [55, 70, 73, 41, 36, 14, 82], ⟨367, true, (105523/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [24, 12, 73, 23, 27, 49, 94], ⟨236, true, (37223/250000)⟩⟩, ⟨.polynomial 54, [2, 98, 90], ⟨25, true, (200293/500000)⟩⟩, ⟨.polynomial 55, [8, 13, 2], ⟨37, true, (403129/1000000)⟩⟩, ⟨.polynomial 56, [100, 14, 79], ⟨56, true, (79021/250000)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (79021/250000)⟩, ⟨37, true, (403129/1000000)⟩, ⟨25, true, (200293/500000)⟩, ⟨236, true, (37223/250000)⟩, ⟨367, true, (105523/1000000)⟩, ⟨27, true, (107293/500000)⟩, ⟨689, false, (3993/12500)⟩, ⟨156, false, (515487/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 57, [3, 94, 41], ⟨235, true, (425723/1000000)⟩⟩, ⟨.polynomial 58, [4, 93, 5], ⟨237, true, (69483/200000)⟩⟩, ⟨.polynomial 60, [98, 96, 23], ⟨245, true, (161551/500000)⟩⟩, ⟨.polynomial 84, [96, 45, 26], ⟨125, true, (79877/200000)⟩⟩, ⟨.polynomial 85, [98, 44, 21], ⟨258, true, (446851/1000000)⟩⟩, ⟨.polynomial 61, [98, 18, 83], ⟨259, true, (165721/500000)⟩⟩, ⟨.polynomial 86, [18, 43, 89], ⟨349, true, (381123/1000000)⟩⟩, ⟨.polynomial 63, [33, 44, 85], ⟨359, true, (89317/250000)⟩⟩]
def state34 : List Endpoint := [⟨359, true, (89317/250000)⟩, ⟨349, true, (381123/1000000)⟩, ⟨259, true, (165721/500000)⟩, ⟨258, true, (446851/1000000)⟩, ⟨125, true, (79877/200000)⟩, ⟨245, true, (161551/500000)⟩, ⟨237, true, (69483/200000)⟩, ⟨235, true, (425723/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 87, [94, 92, 31], ⟨145, true, (280407/1000000)⟩⟩, ⟨.polynomial 66, [41, 27, 86], ⟨148, true, (197189/500000)⟩⟩, ⟨.polynomial 67, [94, 93, 32], ⟨149, true, (314099/1000000)⟩⟩, ⟨.polynomial 68, [22, 94, 86], ⟨489, true, (173457/500000)⟩⟩, ⟨.polynomial 69, [35, 92, 39], ⟨156, true, (312929/1000000)⟩⟩, ⟨.polynomial 71, [40, 90, 29], ⟨178, true, (86863/250000)⟩⟩, ⟨.polynomial 72, [91, 38, 52], ⟨189, true, (436947/1000000)⟩⟩, ⟨.polynomial 1, [120, 115, 17, 63, 88], ⟨28, true, (23769/200000)⟩⟩]
def state35 : List Endpoint := [⟨28, true, (23769/200000)⟩, ⟨189, true, (436947/1000000)⟩, ⟨178, true, (86863/250000)⟩, ⟨156, true, (312929/1000000)⟩, ⟨489, true, (173457/500000)⟩, ⟨149, true, (314099/1000000)⟩, ⟨148, true, (197189/500000)⟩, ⟨145, true, (280407/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 2, [120, 116, 0, 60, 90], ⟨18, true, (112247/1000000)⟩⟩, ⟨.polynomial 6, [122, 64, 120, 115, 87], ⟨38, true, (99023/1000000)⟩⟩, ⟨.polynomial 7, [49, 65, 116, 106, 88], ⟨138, true, (27167/250000)⟩⟩, ⟨.polynomial 73, [110, 0, 108, 107, 48], ⟨358, true, (13529/125000)⟩⟩, ⟨.polynomial 88, [109, 107, 13, 39, 28], ⟨389, true, (120431/1000000)⟩⟩, ⟨.polynomial 74, [60, 106, 18, 110, 79], ⟨248, true, (29389/200000)⟩⟩, ⟨.polynomial 75, [125, 102, 123, 63, 31], ⟨357, true, (80283/500000)⟩⟩, ⟨.polynomial 76, [124, 40, 123, 103, 32], ⟨578, true, (33833/200000)⟩⟩]
def state36 : List Endpoint := [⟨578, true, (33833/200000)⟩, ⟨357, true, (80283/500000)⟩, ⟨248, true, (29389/200000)⟩, ⟨389, true, (120431/1000000)⟩, ⟨358, true, (13529/125000)⟩, ⟨138, true, (27167/250000)⟩, ⟨38, true, (99023/1000000)⟩, ⟨18, true, (112247/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨578, true, (33833/200000)⟩, ⟨357, true, (80283/500000)⟩, ⟨248, true, (29389/200000)⟩, ⟨389, true, (120431/1000000)⟩, ⟨358, true, (13529/125000)⟩, ⟨138, true, (27167/250000)⟩, ⟨38, true, (99023/1000000)⟩, ⟨18, true, (112247/1000000)⟩, ⟨28, true, (23769/200000)⟩, ⟨189, true, (436947/1000000)⟩, ⟨178, true, (86863/250000)⟩, ⟨156, true, (312929/1000000)⟩, ⟨489, true, (173457/500000)⟩, ⟨149, true, (314099/1000000)⟩, ⟨148, true, (197189/500000)⟩, ⟨145, true, (280407/1000000)⟩, ⟨359, true, (89317/250000)⟩, ⟨259, true, (165721/500000)⟩, ⟨258, true, (446851/1000000)⟩, ⟨125, true, (79877/200000)⟩, ⟨245, true, (161551/500000)⟩, ⟨237, true, (69483/200000)⟩, ⟨235, true, (425723/1000000)⟩, ⟨56, true, (79021/250000)⟩, ⟨37, true, (403129/1000000)⟩, ⟨25, true, (200293/500000)⟩, ⟨236, true, (37223/250000)⟩, ⟨367, true, (105523/1000000)⟩, ⟨689, false, (3993/12500)⟩, ⟨156, false, (515487/1000000)⟩, ⟨56, false, (508439/1000000)⟩, ⟨279, true, (72721/500000)⟩, ⟨17, true, (2013/20000)⟩, ⟨67, true, (32521/250000)⟩, ⟨678, true, (12893/100000)⟩, ⟨568, true, (230843/1000000)⟩, ⟨468, true, (8849/50000)⟩, ⟨368, true, (19093/200000)⟩, ⟨179, true, (128099/1000000)⟩, ⟨157, true, (94407/1000000)⟩, ⟨169, true, (52993/250000)⟩, ⟨167, true, (62761/500000)⟩, ⟨13, true, (108617/1000000)⟩, ⟨123, true, (40099/250000)⟩, ⟨469, true, (17777/62500)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 51, 54, 55, 59, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 11, [91, 13, 86, 84, 55], ⟨14, true, (66027/500000)⟩⟩, ⟨.polynomial 12, [8, 69, 87, 70, 48], ⟨15, true, (27167/250000)⟩⟩, ⟨.polynomial 90, [45, 89, 7, 27, 87, 0, 63], ⟨128, true, (37639/200000)⟩⟩, ⟨.polynomial 15, [67, 93, 40, 1, 8, 26, 62], ⟨136, true, (6233/50000)⟩⟩, ⟨.polynomial 18, [18, 78, 16, 0, 17, 41, 51], ⟨346, true, (19911/125000)⟩⟩, ⟨.polynomial 91, [30, 15, 23, 37, 13, 44, 64], ⟨127, true, (22291/100000)⟩⟩, ⟨.polynomial 92, [87, 15, 72, 3, 23, 70, 55], ⟨269, true, (147697/1000000)⟩⟩, ⟨.polynomial 27, [73, 12, 81, 76, 23, 71, 54], ⟨356, true, (5801/31250)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (5801/31250)⟩, ⟨269, true, (147697/1000000)⟩, ⟨127, true, (22291/100000)⟩, ⟨346, true, (19911/125000)⟩, ⟨136, true, (6233/50000)⟩, ⟨128, true, (37639/200000)⟩, ⟨15, true, (27167/250000)⟩, ⟨14, true, (66027/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 93, [23, 42, 22, 75, 80, 49, 57], ⟨467, true, (100679/1000000)⟩⟩, ⟨.polynomial 30, [99, 73, 7, 46, 51, 44, 63], ⟨68, true, (57039/500000)⟩⟩, ⟨.polynomial 94, [32, 74, 29, 47, 53, 45, 64], ⟨268, true, (65457/500000)⟩⟩, ⟨.polynomial 82, [87, 4, 13, 85, 96, 55, 39], ⟨234, true, (42147/250000)⟩⟩, ⟨.polynomial 95, [81, 86, 17, 78, 16, 52, 66], ⟨689, true, (134401/1000000)⟩⟩, ⟨.polynomial 32, [88, 75, 18, 78, 17, 51, 62], ⟨379, true, (6591/62500)⟩⟩, ⟨.polynomial 36, [103, 4, 50], ⟨48, true, (192029/500000)⟩⟩, ⟨.polynomial 37, [48, 5, 49], ⟨78, true, (93273/250000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (93273/250000)⟩, ⟨48, true, (192029/500000)⟩, ⟨379, true, (6591/62500)⟩, ⟨689, true, (134401/1000000)⟩, ⟨234, true, (42147/250000)⟩, ⟨268, true, (65457/500000)⟩, ⟨68, true, (57039/500000)⟩, ⟨467, true, (100679/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 96, [99, 95, 7], ⟨247, true, (286679/1000000)⟩⟩, ⟨.polynomial 40, [6, 10, 4], ⟨289, true, (103253/250000)⟩⟩, ⟨.polynomial 83, [9, 88, 81], ⟨469, true, (286679/1000000)⟩⟩, ⟨.polynomial 45, [19, 84, 81], ⟨589, true, (71033/200000)⟩⟩, ⟨.polynomial 47, [84, 60, 7], ⟨189, true, (439373/1000000)⟩⟩, ⟨.polynomial 48, [2, 72], ⟨146, true, (125381/1000000)⟩⟩, ⟨.polynomial 50, [10], ⟨123, true, (42147/250000)⟩⟩, ⟨.polynomial 51, [21], ⟨13, true, (27167/250000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (27167/250000)⟩, ⟨123, true, (42147/250000)⟩, ⟨146, true, (125381/1000000)⟩, ⟨189, true, (439373/1000000)⟩, ⟨589, true, (71033/200000)⟩, ⟨469, true, (286679/1000000)⟩, ⟨289, true, (103253/250000)⟩, ⟨247, true, (286679/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 52, [39], ⟨134, false, (719593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [86, 26, 113, 49, 32, 30, 74], ⟨178, false, (564423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [86, 62, 16, 115, 58, 97, 36], ⟨167, true, (7889/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [57, 94, 60, 115, 117, 19], ⟨357, true, (32179/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [58, 95, 61, 116, 13, 100, 64], ⟨478, true, (161599/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [88, 64, 19, 52, 36, 78], ⟨168, false, (286031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [89, 65, 20, 53, 116, 98, 9], ⟨169, true, (21791/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [90, 31, 15, 119, 29, 100], ⟨157, true, (94609/1000000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (94609/1000000)⟩, ⟨169, true, (21791/100000)⟩, ⟨168, false, (286031/1000000)⟩, ⟨478, true, (161599/1000000)⟩, ⟨357, true, (32179/200000)⟩, ⟨167, true, (7889/62500)⟩, ⟨178, false, (564423/1000000)⟩, ⟨134, false, (719593/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [91, 32, 16, 120, 118, 100, 11], ⟨179, true, (129751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [78, 60, 112, 59, 53, 111, 106], ⟨456, true, (13757/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [91, 0, 115, 117, 125, 33, 32], ⟨16, true, (803/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [91, 16, 28, 118, 120, 111, 38], ⟨368, true, (9591/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [92, 106, 67, 19, 121, 112, 39], ⟨378, true, (101971/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [90, 6, 111, 33, 113, 51, 49], ⟨468, true, (89747/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [91, 7, 112, 34, 42, 107, 18], ⟨568, true, (46359/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [92, 8, 113, 35, 2, 49, 101], ⟨678, true, (8133/62500)⟩⟩]
def state41 : List Endpoint := [⟨678, true, (8133/62500)⟩, ⟨568, true, (46359/200000)⟩, ⟨468, true, (89747/500000)⟩, ⟨378, true, (101971/1000000)⟩, ⟨368, true, (9591/100000)⟩, ⟨16, true, (803/8000)⟩, ⟨456, true, (13757/100000)⟩, ⟨179, true, (129751/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨678, true, (8133/62500)⟩, ⟨568, true, (46359/200000)⟩, ⟨468, true, (89747/500000)⟩, ⟨368, true, (9591/100000)⟩, ⟨16, true, (803/8000)⟩, ⟨456, true, (13757/100000)⟩, ⟨179, true, (129751/1000000)⟩, ⟨157, true, (94609/1000000)⟩, ⟨169, true, (21791/100000)⟩, ⟨168, false, (286031/1000000)⟩, ⟨478, true, (161599/1000000)⟩, ⟨357, true, (32179/200000)⟩, ⟨167, true, (7889/62500)⟩, ⟨178, false, (564423/1000000)⟩, ⟨134, false, (719593/1000000)⟩, ⟨13, true, (27167/250000)⟩, ⟨123, true, (42147/250000)⟩, ⟨146, true, (125381/1000000)⟩, ⟨589, true, (71033/200000)⟩, ⟨469, true, (286679/1000000)⟩, ⟨289, true, (103253/250000)⟩, ⟨379, true, (6591/62500)⟩, ⟨689, true, (134401/1000000)⟩, ⟨234, true, (42147/250000)⟩, ⟨268, true, (65457/500000)⟩, ⟨356, true, (5801/31250)⟩, ⟨127, true, (22291/100000)⟩, ⟨346, true, (19911/125000)⟩, ⟨128, true, (37639/200000)⟩, ⟨15, true, (27167/250000)⟩, ⟨14, true, (66027/500000)⟩, ⟨578, true, (33833/200000)⟩, ⟨358, true, (13529/125000)⟩, ⟨38, true, (99023/1000000)⟩, ⟨18, true, (112247/1000000)⟩, ⟨28, true, (23769/200000)⟩, ⟨178, true, (86863/250000)⟩, ⟨156, true, (312929/1000000)⟩, ⟨148, true, (197189/500000)⟩, ⟨237, true, (69483/200000)⟩, ⟨56, true, (79021/250000)⟩, ⟨25, true, (200293/500000)⟩, ⟨156, false, (515487/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 27, 28, 29, 32, 34, 35, 37, 38, 39, 40, 44, 46, 47, 48, 50, 51, 54, 61, 63, 65, 69, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 7, 69, 71, 87, 40, 4], ⟨67, true, (32559/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [49, 61, 69, 11, 31, 35, 85], ⟨17, true, (5039/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [50, 62, 70, 12, 82, 22], ⟨279, true, (147739/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [45, 15, 68, 10, 79, 78, 30], ⟨347, true, (184361/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [46, 16, 69, 11, 74, 42, 6], ⟨478, true, (81623/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [52, 67, 6, 42, 93, 20, 38], ⟨36, true, (167611/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [53, 68, 7, 43, 35, 63], ⟨56, false, (126827/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [54, 69, 8, 44, 51, 21, 81], ⟨346, false, (185403/500000)⟩⟩]
def state42 : List Endpoint := [⟨346, false, (185403/500000)⟩, ⟨56, false, (126827/250000)⟩, ⟨36, true, (167611/1000000)⟩, ⟨478, true, (81623/500000)⟩, ⟨347, true, (184361/1000000)⟩, ⟨279, true, (147739/1000000)⟩, ⟨17, true, (5039/50000)⟩, ⟨67, true, (32559/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [55, 70, 9, 45, 55], ⟨156, false, (102907/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [56, 71, 10, 46, 27, 54], ⟨689, false, (316939/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [57, 46, 41, 17, 51, 99, 45], ⟨27, true, (111621/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 71, 74, 42, 36, 14, 83], ⟨367, true, (4233/40000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [25, 12, 74, 24, 28, 51, 95], ⟨236, true, (76173/500000)⟩⟩, ⟨.polynomial 54, [2, 99, 91], ⟨25, true, (204621/500000)⟩⟩, ⟨.polynomial 56, [100, 13, 79], ⟨56, true, (79059/250000)⟩⟩, ⟨.polynomial 57, [2, 94, 40], ⟨235, true, (215489/500000)⟩⟩]
def state43 : List Endpoint := [⟨235, true, (215489/500000)⟩, ⟨56, true, (79059/250000)⟩, ⟨25, true, (204621/500000)⟩, ⟨236, true, (76173/500000)⟩, ⟨367, true, (4233/40000)⟩, ⟨27, true, (111621/500000)⟩, ⟨689, false, (316939/1000000)⟩, ⟨156, false, (102907/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 58, [3, 93, 4], ⟨237, true, (351171/1000000)⟩⟩, ⟨.polynomial 60, [98, 96, 22], ⟨245, true, (32357/100000)⟩⟩, ⟨.polynomial 84, [96, 44, 25], ⟨125, true, (410519/1000000)⟩⟩, ⟨.polynomial 85, [98, 43, 20], ⟨258, true, (455709/1000000)⟩⟩, ⟨.polynomial 61, [98, 17, 83], ⟨259, true, (333739/1000000)⟩⟩, ⟨.polynomial 86, [17, 42, 89], ⟨349, true, (382817/1000000)⟩⟩, ⟨.polynomial 63, [33, 43, 85], ⟨359, true, (359351/1000000)⟩⟩, ⟨.polynomial 87, [94, 92, 30], ⟨145, true, (280609/1000000)⟩⟩]
def state44 : List Endpoint := [⟨145, true, (280609/1000000)⟩, ⟨359, true, (359351/1000000)⟩, ⟨349, true, (382817/1000000)⟩, ⟨259, true, (333739/1000000)⟩, ⟨258, true, (455709/1000000)⟩, ⟨125, true, (410519/1000000)⟩, ⟨245, true, (32357/100000)⟩, ⟨237, true, (351171/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 66, [41, 26, 86], ⟨148, true, (3183/8000)⟩⟩, ⟨.polynomial 67, [94, 93, 31], ⟨149, true, (315751/1000000)⟩⟩, ⟨.polynomial 68, [21, 94, 86], ⟨489, true, (174623/500000)⟩⟩, ⟨.polynomial 69, [34, 92, 39], ⟨156, true, (313833/1000000)⟩⟩, ⟨.polynomial 71, [40, 90, 28], ⟨178, true, (43669/125000)⟩⟩, ⟨.polynomial 72, [91, 37, 51], ⟨189, true, (445311/1000000)⟩⟩, ⟨.polynomial 1, [120, 115, 16, 63, 89], ⟨28, true, (119871/1000000)⟩⟩, ⟨.polynomial 6, [121, 63, 119, 114, 87], ⟨38, true, (49541/500000)⟩⟩]
def state45 : List Endpoint := [⟨38, true, (49541/500000)⟩, ⟨28, true, (119871/1000000)⟩, ⟨189, true, (445311/1000000)⟩, ⟨178, true, (43669/125000)⟩, ⟨156, true, (313833/1000000)⟩, ⟨489, true, (174623/500000)⟩, ⟨149, true, (315751/1000000)⟩, ⟨148, true, (3183/8000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 7, [48, 64, 115, 105, 88], ⟨138, true, (54973/500000)⟩⟩, ⟨.polynomial 73, [109, 0, 107, 106, 47], ⟨358, true, (54281/500000)⟩⟩, ⟨.polynomial 88, [108, 106, 12, 37, 26], ⟨389, true, (122341/1000000)⟩⟩, ⟨.polynomial 74, [58, 105, 17, 109, 79], ⟨248, true, (149577/1000000)⟩⟩, ⟨.polynomial 76, [122, 37, 121, 101, 29], ⟨578, true, (169717/1000000)⟩⟩, ⟨.polynomial 11, [126, 11, 121, 119, 90], ⟨14, true, (132349/1000000)⟩⟩, ⟨.polynomial 99, [127, 8, 122, 66, 91], ⟨18, true, (113277/1000000)⟩⟩, ⟨.polynomial 12, [0, 105, 123, 106, 84], ⟨15, true, (54403/500000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (54403/500000)⟩, ⟨18, true, (113277/1000000)⟩, ⟨14, true, (132349/1000000)⟩, ⟨578, true, (169717/1000000)⟩, ⟨248, true, (149577/1000000)⟩, ⟨389, true, (122341/1000000)⟩, ⟨358, true, (54281/500000)⟩, ⟨138, true, (54973/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨15, true, (54403/500000)⟩, ⟨18, true, (113277/1000000)⟩, ⟨14, true, (132349/1000000)⟩, ⟨578, true, (169717/1000000)⟩, ⟨248, true, (149577/1000000)⟩, ⟨389, true, (122341/1000000)⟩, ⟨358, true, (54281/500000)⟩, ⟨138, true, (54973/500000)⟩, ⟨38, true, (49541/500000)⟩, ⟨28, true, (119871/1000000)⟩, ⟨189, true, (445311/1000000)⟩, ⟨178, true, (43669/125000)⟩, ⟨156, true, (313833/1000000)⟩, ⟨489, true, (174623/500000)⟩, ⟨149, true, (315751/1000000)⟩, ⟨148, true, (3183/8000)⟩, ⟨145, true, (280609/1000000)⟩, ⟨359, true, (359351/1000000)⟩, ⟨259, true, (333739/1000000)⟩, ⟨258, true, (455709/1000000)⟩, ⟨125, true, (410519/1000000)⟩, ⟨245, true, (32357/100000)⟩, ⟨237, true, (351171/1000000)⟩, ⟨235, true, (215489/500000)⟩, ⟨56, true, (79059/250000)⟩, ⟨25, true, (204621/500000)⟩, ⟨236, true, (76173/500000)⟩, ⟨367, true, (4233/40000)⟩, ⟨689, false, (316939/1000000)⟩, ⟨156, false, (102907/200000)⟩, ⟨56, false, (126827/250000)⟩, ⟨36, true, (167611/1000000)⟩, ⟨478, true, (81623/500000)⟩, ⟨279, true, (147739/1000000)⟩, ⟨17, true, (5039/50000)⟩, ⟨67, true, (32559/250000)⟩, ⟨678, true, (8133/62500)⟩, ⟨568, true, (46359/200000)⟩, ⟨468, true, (89747/500000)⟩, ⟨368, true, (9591/100000)⟩, ⟨179, true, (129751/1000000)⟩, ⟨157, true, (94609/1000000)⟩, ⟨169, true, (21791/100000)⟩, ⟨168, false, (286031/1000000)⟩, ⟨167, true, (7889/62500)⟩, ⟨13, true, (27167/250000)⟩, ⟨123, true, (42147/250000)⟩, ⟨469, true, (286679/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 52, 55, 56, 59, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 90, [46, 89, 7, 25, 87, 0, 64], ⟨128, true, (39273/200000)⟩⟩, ⟨.polynomial 15, [68, 93, 40, 1, 8, 25, 63], ⟨136, true, (12521/100000)⟩⟩, ⟨.polynomial 18, [17, 79, 15, 0, 16, 41, 52], ⟨346, true, (160891/1000000)⟩⟩, ⟨.polynomial 91, [28, 14, 22, 37, 12, 44, 65], ⟨127, true, (228451/1000000)⟩⟩, ⟨.polynomial 92, [87, 14, 73, 3, 22, 71, 56], ⟨269, true, (75797/500000)⟩⟩, ⟨.polynomial 27, [74, 12, 82, 77, 22, 72, 55], ⟨356, true, (186429/1000000)⟩⟩, ⟨.polynomial 93, [22, 42, 21, 76, 81, 50, 58], ⟨467, true, (12697/125000)⟩⟩, ⟨.polynomial 30, [99, 74, 7, 46, 52, 44, 64], ⟨68, true, (2857/25000)⟩⟩]
def state47 : List Endpoint := [⟨68, true, (2857/25000)⟩, ⟨467, true, (12697/125000)⟩, ⟨356, true, (186429/1000000)⟩, ⟨269, true, (75797/500000)⟩, ⟨127, true, (228451/1000000)⟩, ⟨346, true, (160891/1000000)⟩, ⟨136, true, (12521/100000)⟩, ⟨128, true, (39273/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 94, [31, 75, 28, 47, 54, 45, 65], ⟨268, true, (135233/1000000)⟩⟩, ⟨.polynomial 82, [88, 4, 13, 86, 96, 56, 37], ⟨234, true, (172493/1000000)⟩⟩, ⟨.polynomial 95, [82, 87, 17, 79, 16, 52, 67], ⟨689, true, (16953/125000)⟩⟩, ⟨.polynomial 32, [89, 76, 18, 79, 17, 51, 63], ⟨379, true, (105861/1000000)⟩⟩, ⟨.polynomial 100, [43, 103, 9], ⟨34, true, (210751/500000)⟩⟩, ⟨.polynomial 37, [48, 5, 49], ⟨78, true, (93661/250000)⟩⟩, ⟨.polynomial 96, [99, 95, 7], ⟨247, true, (35947/125000)⟩⟩, ⟨.polynomial 40, [6, 10, 4], ⟨289, true, (422451/1000000)⟩⟩]
def state48 : List Endpoint := [⟨289, true, (422451/1000000)⟩, ⟨247, true, (35947/125000)⟩, ⟨78, true, (93661/250000)⟩, ⟨34, true, (210751/500000)⟩, ⟨379, true, (105861/1000000)⟩, ⟨689, true, (16953/125000)⟩, ⟨234, true, (172493/1000000)⟩, ⟨268, true, (135233/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 83, [9, 89, 82], ⟨469, true, (35947/125000)⟩⟩, ⟨.polynomial 45, [20, 85, 82], ⟨589, true, (355717/1000000)⟩⟩, ⟨.polynomial 47, [85, 60, 7], ⟨189, true, (223267/500000)⟩⟩, ⟨.polynomial 48, [2, 73], ⟨146, true, (125773/1000000)⟩⟩, ⟨.polynomial 50, [10], ⟨123, true, (172493/1000000)⟩⟩, ⟨.polynomial 51, [21], ⟨13, true, (54403/500000)⟩⟩, ⟨.polynomial 52, [38], ⟨134, false, (719391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [86, 61, 15, 114, 57, 97, 34], ⟨167, true, (31629/250000)⟩⟩]
def state49 : List Endpoint := [⟨167, true, (31629/250000)⟩, ⟨134, false, (719391/1000000)⟩, ⟨13, true, (54403/500000)⟩, ⟨123, true, (172493/1000000)⟩, ⟨146, true, (125773/1000000)⟩, ⟨189, true, (223267/500000)⟩, ⟨589, true, (355717/1000000)⟩, ⟨469, true, (35947/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [54, 94, 59, 114, 11, 104, 21], ⟨347, true, (46247/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [55, 95, 60, 115, 117, 19], ⟨357, true, (807/5000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [56, 96, 61, 116, 27, 78, 69], ⟨178, false, (563267/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [89, 64, 19, 51, 28, 79], ⟨168, false, (284579/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [90, 65, 20, 52, 116, 99, 9], ⟨169, true, (220553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [91, 32, 15, 119, 29, 101], ⟨157, true, (5919/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 33, 16, 120, 118, 101, 11], ⟨179, true, (130511/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [79, 58, 112, 57, 52, 111, 107], ⟨456, true, (68883/500000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (68883/500000)⟩, ⟨179, true, (130511/1000000)⟩, ⟨157, true, (5919/62500)⟩, ⟨169, true, (220553/1000000)⟩, ⟨168, false, (284579/1000000)⟩, ⟨178, false, (563267/1000000)⟩, ⟨357, true, (807/5000)⟩, ⟨347, true, (46247/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨456, true, (68883/500000)⟩, ⟨179, true, (130511/1000000)⟩, ⟨157, true, (5919/62500)⟩, ⟨169, true, (220553/1000000)⟩, ⟨168, false, (284579/1000000)⟩, ⟨178, false, (563267/1000000)⟩, ⟨357, true, (807/5000)⟩, ⟨347, true, (46247/250000)⟩, ⟨167, true, (31629/250000)⟩, ⟨134, false, (719391/1000000)⟩, ⟨13, true, (54403/500000)⟩, ⟨123, true, (172493/1000000)⟩, ⟨146, true, (125773/1000000)⟩, ⟨589, true, (355717/1000000)⟩, ⟨469, true, (35947/125000)⟩, ⟨289, true, (422451/1000000)⟩, ⟨247, true, (35947/125000)⟩, ⟨379, true, (105861/1000000)⟩, ⟨689, true, (16953/125000)⟩, ⟨234, true, (172493/1000000)⟩, ⟨268, true, (135233/1000000)⟩, ⟨356, true, (186429/1000000)⟩, ⟨269, true, (75797/500000)⟩, ⟨127, true, (228451/1000000)⟩, ⟨136, true, (12521/100000)⟩, ⟨128, true, (39273/200000)⟩, ⟨15, true, (54403/500000)⟩, ⟨18, true, (113277/1000000)⟩, ⟨14, true, (132349/1000000)⟩, ⟨578, true, (169717/1000000)⟩, ⟨389, true, (122341/1000000)⟩, ⟨358, true, (54281/500000)⟩, ⟨38, true, (49541/500000)⟩, ⟨28, true, (119871/1000000)⟩, ⟨178, true, (43669/125000)⟩, ⟨156, true, (313833/1000000)⟩, ⟨489, true, (174623/500000)⟩, ⟨148, true, (3183/8000)⟩, ⟨237, true, (351171/1000000)⟩, ⟨56, true, (79059/250000)⟩, ⟨25, true, (204621/500000)⟩, ⟨156, false, (102907/200000)⟩, ⟨478, true, (81623/500000)⟩, ⟨279, true, (147739/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 26, 27, 28, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 43, 44, 45, 47, 54, 56, 57, 61, 64, 65, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [56, 0, 79, 81, 89, 28, 26], ⟨16, true, (100433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 15, 23, 82, 84, 76, 31], ⟨368, true, (96113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 71, 45, 18, 85, 77, 32], ⟨378, true, (51313/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [55, 6, 76, 27, 78, 40, 39], ⟨468, true, (180591/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [56, 7, 77, 28, 35, 72, 17], ⟨568, true, (116159/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [57, 8, 78, 29, 2, 39, 66], ⟨678, true, (32657/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 8, 76, 78, 93, 45, 5], ⟨67, true, (13027/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [56, 68, 76, 49, 35, 34, 91], ⟨17, true, (100957/1000000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (100957/1000000)⟩, ⟨67, true, (13027/100000)⟩, ⟨678, true, (32657/250000)⟩, ⟨568, true, (116159/500000)⟩, ⟨468, true, (180591/1000000)⟩, ⟨378, true, (51313/500000)⟩, ⟨368, true, (96113/1000000)⟩, ⟨16, true, (100433/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [57, 69, 77, 50, 88, 23], ⟨279, true, (148999/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [50, 17, 75, 11, 80, 46, 5], ⟨478, true, (82113/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [58, 73, 5, 45, 98, 20, 42], ⟨36, true, (41923/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [59, 74, 6, 46, 37, 69], ⟨56, false, (101331/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [60, 75, 7, 47, 57, 21, 87], ⟨346, false, (184913/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [61, 76, 8, 48, 61], ⟨156, false, (128503/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [62, 77, 9, 49, 27, 60], ⟨689, false, (63227/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [63, 49, 44, 17, 55, 104, 48], ⟨27, true, (11383/50000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (11383/50000)⟩, ⟨689, false, (63227/200000)⟩, ⟨156, false, (128503/250000)⟩, ⟨346, false, (184913/500000)⟩, ⟨56, false, (101331/200000)⟩, ⟨36, true, (41923/250000)⟩, ⟨478, true, (82113/500000)⟩, ⟨279, true, (148999/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 77, 80, 45, 37, 14, 89], ⟨367, true, (105959/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [22, 11, 80, 25, 28, 55, 100], ⟨236, true, (154061/1000000)⟩⟩, ⟨.polynomial 54, [2, 104, 96], ⟨25, true, (20683/50000)⟩⟩, ⟨.polynomial 56, [105, 12, 85], ⟨56, true, (31627/100000)⟩⟩, ⟨.polynomial 57, [2, 99, 41], ⟨235, true, (43349/100000)⟩⟩, ⟨.polynomial 58, [3, 98, 4], ⟨237, true, (17651/50000)⟩⟩, ⟨.polynomial 60, [103, 101, 22], ⟨245, true, (161883/500000)⟩⟩, ⟨.polynomial 84, [101, 46, 25], ⟨125, true, (83231/200000)⟩⟩]
def state53 : List Endpoint := [⟨125, true, (83231/200000)⟩, ⟨245, true, (161883/500000)⟩, ⟨237, true, (17651/50000)⟩, ⟨235, true, (43349/100000)⟩, ⟨56, true, (31627/100000)⟩, ⟨25, true, (20683/50000)⟩, ⟨236, true, (154061/1000000)⟩, ⟨367, true, (105959/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 85, [103, 44, 19], ⟨258, true, (460551/1000000)⟩⟩, ⟨.polynomial 61, [103, 16, 89], ⟨259, true, (334999/1000000)⟩⟩, ⟨.polynomial 86, [33, 43, 95], ⟨349, true, (383849/1000000)⟩⟩, ⟨.polynomial 63, [33, 44, 91], ⟨359, true, (360261/1000000)⟩⟩, ⟨.polynomial 65, [52, 101, 31], ⟨139, true, (438763/1000000)⟩⟩, ⟨.polynomial 87, [101, 99, 31], ⟨145, true, (4386/15625)⟩⟩, ⟨.polynomial 66, [42, 26, 93], ⟨148, true, (99841/250000)⟩⟩, ⟨.polynomial 67, [101, 100, 32], ⟨149, true, (316511/1000000)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (316511/1000000)⟩, ⟨148, true, (99841/250000)⟩, ⟨145, true, (4386/15625)⟩, ⟨139, true, (438763/1000000)⟩, ⟨359, true, (360261/1000000)⟩, ⟨349, true, (383849/1000000)⟩, ⟨259, true, (334999/1000000)⟩, ⟨258, true, (460551/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨149, true, (316511/1000000)⟩, ⟨148, true, (99841/250000)⟩, ⟨145, true, (4386/15625)⟩, ⟨139, true, (438763/1000000)⟩, ⟨359, true, (360261/1000000)⟩, ⟨349, true, (383849/1000000)⟩, ⟨259, true, (334999/1000000)⟩, ⟨258, true, (460551/1000000)⟩, ⟨125, true, (83231/200000)⟩, ⟨245, true, (161883/500000)⟩, ⟨237, true, (17651/50000)⟩, ⟨235, true, (43349/100000)⟩, ⟨56, true, (31627/100000)⟩, ⟨25, true, (20683/50000)⟩, ⟨236, true, (154061/1000000)⟩, ⟨367, true, (105959/1000000)⟩, ⟨689, false, (63227/200000)⟩, ⟨156, false, (128503/250000)⟩, ⟨346, false, (184913/500000)⟩, ⟨56, false, (101331/200000)⟩, ⟨36, true, (41923/250000)⟩, ⟨478, true, (82113/500000)⟩, ⟨279, true, (148999/1000000)⟩, ⟨17, true, (100957/1000000)⟩, ⟨67, true, (13027/100000)⟩, ⟨678, true, (32657/250000)⟩, ⟨568, true, (116159/500000)⟩, ⟨468, true, (180591/1000000)⟩, ⟨368, true, (96113/1000000)⟩, ⟨179, true, (130511/1000000)⟩, ⟨157, true, (5919/62500)⟩, ⟨169, true, (220553/1000000)⟩, ⟨168, false, (284579/1000000)⟩, ⟨167, true, (31629/250000)⟩, ⟨134, false, (719391/1000000)⟩, ⟨123, true, (172493/1000000)⟩, ⟨469, true, (35947/125000)⟩, ⟨689, true, (16953/125000)⟩, ⟨234, true, (172493/1000000)⟩, ⟨128, true, (39273/200000)⟩, ⟨358, true, (54281/500000)⟩, ⟨38, true, (49541/500000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 34, 35, 36, 40, 41, 43, 46, 50, 51, 57, 63, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 68, [21, 67, 59], ⟨489, true, (175113/500000)⟩⟩, ⟨.polynomial 69, [31, 65, 34], ⟨156, true, (15711/50000)⟩⟩, ⟨.polynomial 71, [35, 63, 27], ⟨178, true, (5471/15625)⟩⟩, ⟨.polynomial 72, [64, 34, 40], ⟨189, true, (449177/1000000)⟩⟩, ⟨.polynomial 1, [92, 87, 17, 45, 62], ⟨28, true, (60199/500000)⟩⟩, ⟨.polynomial 6, [93, 45, 91, 86, 60], ⟨38, true, (49561/500000)⟩⟩, ⟨.polynomial 7, [41, 46, 87, 78, 61], ⟨138, true, (110583/1000000)⟩⟩, ⟨.polynomial 73, [81, 0, 80, 79, 41], ⟨358, true, (54351/500000)⟩⟩]
def state55 : List Endpoint := [⟨358, true, (54351/500000)⟩, ⟨138, true, (110583/1000000)⟩, ⟨38, true, (49561/500000)⟩, ⟨28, true, (60199/500000)⟩, ⟨189, true, (449177/1000000)⟩, ⟨178, true, (5471/15625)⟩, ⟨156, true, (15711/50000)⟩, ⟨489, true, (175113/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 88, [81, 79, 13, 36, 26], ⟨389, true, (15393/125000)⟩⟩, ⟨.polynomial 74, [47, 78, 18, 82, 52], ⟨248, true, (150823/1000000)⟩⟩, ⟨.polynomial 76, [94, 36, 93, 74, 29], ⟨578, true, (10627/62500)⟩⟩, ⟨.polynomial 101, [98, 14, 93, 46, 63], ⟨13, true, (54649/500000)⟩⟩, ⟨.polynomial 11, [99, 12, 94, 92, 64], ⟨14, true, (26497/200000)⟩⟩, ⟨.polynomial 99, [100, 9, 95, 52, 65], ⟨18, true, (115429/1000000)⟩⟩, ⟨.polynomial 12, [0, 79, 96, 80, 58], ⟨15, true, (13637/125000)⟩⟩, ⟨.polynomial 90, [50, 98, 8, 28, 96, 0, 73], ⟨128, true, (200343/1000000)⟩⟩]
def state56 : List Endpoint := [⟨128, true, (200343/1000000)⟩, ⟨15, true, (13637/125000)⟩, ⟨18, true, (115429/1000000)⟩, ⟨14, true, (26497/200000)⟩, ⟨13, true, (54649/500000)⟩, ⟨578, true, (10627/62500)⟩, ⟨248, true, (150823/1000000)⟩, ⟨389, true, (15393/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 15, [77, 102, 44, 1, 9, 28, 72], ⟨136, true, (125501/1000000)⟩⟩, ⟨.polynomial 18, [18, 88, 16, 0, 17, 45, 61], ⟨346, true, (10101/62500)⟩⟩, ⟨.polynomial 91, [31, 15, 25, 41, 13, 48, 74], ⟨127, true, (115653/500000)⟩⟩, ⟨.polynomial 92, [96, 15, 82, 3, 25, 80, 65], ⟨269, true, (38371/250000)⟩⟩, ⟨.polynomial 27, [83, 13, 91, 86, 24, 81, 64], ⟨356, true, (18681/100000)⟩⟩, ⟨.polynomial 93, [23, 46, 22, 85, 90, 54, 67], ⟨467, true, (20391/200000)⟩⟩, ⟨.polynomial 30, [108, 83, 7, 50, 10, 48, 73], ⟨68, true, (114569/1000000)⟩⟩, ⟨.polynomial 94, [34, 84, 31, 51, 58, 49, 74], ⟨268, true, (137349/1000000)⟩⟩]
def state57 : List Endpoint := [⟨268, true, (137349/1000000)⟩, ⟨68, true, (114569/1000000)⟩, ⟨467, true, (20391/200000)⟩, ⟨356, true, (18681/100000)⟩, ⟨269, true, (38371/250000)⟩, ⟨127, true, (115653/500000)⟩, ⟨346, true, (10101/62500)⟩, ⟨136, true, (125501/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 82, [97, 4, 14, 95, 105, 60, 40], ⟨234, true, (174119/1000000)⟩⟩, ⟨.polynomial 95, [91, 96, 18, 88, 17, 56, 76], ⟨689, true, (136189/1000000)⟩⟩, ⟨.polynomial 32, [98, 85, 19, 88, 18, 55, 72], ⟨379, true, (26513/250000)⟩⟩, ⟨.polynomial 100, [47, 112, 9], ⟨34, true, (105577/250000)⟩⟩, ⟨.polynomial 37, [52, 5, 53], ⟨78, true, (375467/1000000)⟩⟩, ⟨.polynomial 96, [108, 104, 7], ⟨247, true, (57591/200000)⟩⟩, ⟨.polynomial 40, [6, 10, 4], ⟨289, true, (213511/500000)⟩⟩, ⟨.polynomial 83, [9, 98, 91], ⟨469, true, (57591/200000)⟩⟩]
def state58 : List Endpoint := [⟨469, true, (57591/200000)⟩, ⟨289, true, (213511/500000)⟩, ⟨247, true, (57591/200000)⟩, ⟨78, true, (375467/1000000)⟩, ⟨34, true, (105577/250000)⟩, ⟨379, true, (26513/250000)⟩, ⟨689, true, (136189/1000000)⟩, ⟨234, true, (174119/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 45, [21, 94, 91], ⟨589, true, (5563/15625)⟩⟩, ⟨.polynomial 47, [94, 64, 7], ⟨189, true, (224871/500000)⟩⟩, ⟨.polynomial 48, [2, 82], ⟨146, true, (125939/1000000)⟩⟩, ⟨.polynomial 102, [98, 54], ⟨59, true, (140821/1000000)⟩⟩, ⟨.polynomial 50, [11], ⟨123, true, (174119/1000000)⟩⟩, ⟨.polynomial 52, [39], ⟨134, false, (11239/15625)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [95, 65, 15, 123, 61, 106, 35], ⟨167, true, (126667/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [58, 103, 63, 123, 11, 113, 21], ⟨347, true, (46337/250000)⟩⟩]
def state59 : List Endpoint := [⟨347, true, (46337/250000)⟩, ⟨167, true, (126667/1000000)⟩, ⟨134, false, (11239/15625)⟩, ⟨123, true, (174119/1000000)⟩, ⟨59, true, (140821/1000000)⟩, ⟨146, true, (125939/1000000)⟩, ⟨189, true, (224871/500000)⟩, ⟨589, true, (5563/15625)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨347, true, (46337/250000)⟩, ⟨167, true, (126667/1000000)⟩, ⟨134, false, (11239/15625)⟩, ⟨123, true, (174119/1000000)⟩, ⟨59, true, (140821/1000000)⟩, ⟨146, true, (125939/1000000)⟩, ⟨189, true, (224871/500000)⟩, ⟨589, true, (5563/15625)⟩, ⟨469, true, (57591/200000)⟩, ⟨289, true, (213511/500000)⟩, ⟨247, true, (57591/200000)⟩, ⟨78, true, (375467/1000000)⟩, ⟨379, true, (26513/250000)⟩, ⟨689, true, (136189/1000000)⟩, ⟨234, true, (174119/1000000)⟩, ⟨68, true, (114569/1000000)⟩, ⟨356, true, (18681/100000)⟩, ⟨269, true, (38371/250000)⟩, ⟨127, true, (115653/500000)⟩, ⟨136, true, (125501/1000000)⟩, ⟨128, true, (200343/1000000)⟩, ⟨15, true, (13637/125000)⟩, ⟨18, true, (115429/1000000)⟩, ⟨14, true, (26497/200000)⟩, ⟨13, true, (54649/500000)⟩, ⟨578, true, (10627/62500)⟩, ⟨389, true, (15393/125000)⟩, ⟨358, true, (54351/500000)⟩, ⟨38, true, (49561/500000)⟩, ⟨28, true, (60199/500000)⟩, ⟨178, true, (5471/15625)⟩, ⟨156, true, (15711/50000)⟩, ⟨489, true, (175113/500000)⟩, ⟨148, true, (99841/250000)⟩, ⟨245, true, (161883/500000)⟩, ⟨237, true, (17651/50000)⟩, ⟨56, true, (31627/100000)⟩, ⟨25, true, (20683/50000)⟩, ⟨236, true, (154061/1000000)⟩, ⟨367, true, (105959/1000000)⟩, ⟨156, false, (128503/250000)⟩, ⟨56, false, (101331/200000)⟩, ⟨478, true, (82113/500000)⟩, ⟨279, true, (148999/1000000)⟩, ⟨67, true, (13027/100000)⟩, ⟨568, true, (116159/500000)⟩, ⟨168, false, (284579/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 41, 49, 50, 52, 53, 54, 55, 57, 59, 61, 62, 64, 66, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [41, 69, 44, 89, 91, 16], ⟨357, true, (80839/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [42, 70, 45, 90, 23, 52, 47], ⟨178, false, (562249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [63, 47, 17, 38, 24, 53], ⟨168, false, (17713/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 48, 18, 39, 90, 73, 9], ⟨169, true, (8869/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [65, 29, 15, 93, 25, 75], ⟨157, true, (237/2500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 30, 16, 94, 92, 75, 11], ⟨179, true, (130851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [53, 45, 86, 44, 40, 85, 81], ⟨456, true, (137851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 0, 89, 91, 99, 30, 28], ⟨16, true, (100491/1000000)⟩⟩]
def state60 : List Endpoint := [⟨16, true, (100491/1000000)⟩, ⟨456, true, (137851/1000000)⟩, ⟨179, true, (130851/1000000)⟩, ⟨157, true, (237/2500)⟩, ⟨169, true, (8869/40000)⟩, ⟨168, false, (17713/62500)⟩, ⟨178, false, (562249/1000000)⟩, ⟨357, true, (80839/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 16, 25, 92, 94, 86, 34], ⟨368, true, (48099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 81, 52, 19, 95, 87, 35], ⟨378, true, (102903/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 6, 86, 29, 88, 43, 42], ⟨468, true, (90539/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [66, 7, 87, 30, 38, 82, 18], ⟨568, true, (9303/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [67, 8, 88, 31, 2, 42, 76], ⟨678, true, (3271/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 8, 86, 88, 103, 49, 5], ⟨67, true, (26057/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [66, 78, 86, 56, 37, 36, 101], ⟨17, true, (50631/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [67, 79, 87, 57, 98, 24], ⟨279, true, (149609/1000000)⟩⟩]
def state61 : List Endpoint := [⟨279, true, (149609/1000000)⟩, ⟨17, true, (50631/500000)⟩, ⟨67, true, (26057/200000)⟩, ⟨678, true, (3271/25000)⟩, ⟨568, true, (9303/40000)⟩, ⟨468, true, (90539/500000)⟩, ⟨378, true, (102903/1000000)⟩, ⟨368, true, (48099/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [56, 17, 85, 11, 90, 49, 5], ⟨478, true, (82337/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [68, 83, 5, 48, 108, 41, 45], ⟨36, true, (33571/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [69, 84, 6, 49, 39, 79], ⟨56, false, (506273/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [70, 85, 7, 50, 67, 21, 97], ⟨346, false, (369403/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [71, 86, 8, 51, 71], ⟨156, false, (102751/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [72, 87, 9, 52, 28, 70], ⟨689, false, (157891/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [73, 52, 47, 17, 59, 114, 51], ⟨27, true, (28733/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [73, 87, 90, 48, 39, 14, 99], ⟨367, true, (53011/500000)⟩⟩]
def state62 : List Endpoint := [⟨367, true, (53011/500000)⟩, ⟨27, true, (28733/125000)⟩, ⟨689, false, (157891/500000)⟩, ⟨156, false, (102751/200000)⟩, ⟨346, false, (369403/1000000)⟩, ⟨56, false, (506273/1000000)⟩, ⟨36, true, (33571/200000)⟩, ⟨478, true, (82337/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [22, 11, 90, 25, 27, 59, 110], ⟨236, true, (77443/500000)⟩⟩, ⟨.polynomial 54, [2, 114, 106], ⟨25, true, (51983/125000)⟩⟩, ⟨.polynomial 56, [115, 12, 95], ⟨56, true, (63257/200000)⟩⟩, ⟨.polynomial 57, [2, 109, 43], ⟨235, true, (54337/125000)⟩⟩, ⟨.polynomial 58, [3, 108, 4], ⟨237, true, (88477/250000)⟩⟩, ⟨.polynomial 59, [4, 46, 105], ⟨239, true, (40137/100000)⟩⟩, ⟨.polynomial 60, [114, 112, 23], ⟨245, true, (323851/1000000)⟩⟩, ⟨.polynomial 84, [112, 49, 26], ⟨125, true, (209553/500000)⟩⟩]
def state63 : List Endpoint := [⟨125, true, (209553/500000)⟩, ⟨245, true, (323851/1000000)⟩, ⟨239, true, (40137/100000)⟩, ⟨237, true, (88477/250000)⟩, ⟨235, true, (54337/125000)⟩, ⟨56, true, (63257/200000)⟩, ⟨25, true, (51983/125000)⟩, ⟨236, true, (77443/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨125, true, (209553/500000)⟩, ⟨245, true, (323851/1000000)⟩, ⟨239, true, (40137/100000)⟩, ⟨237, true, (88477/250000)⟩, ⟨235, true, (54337/125000)⟩, ⟨56, true, (63257/200000)⟩, ⟨25, true, (51983/125000)⟩, ⟨236, true, (77443/500000)⟩, ⟨367, true, (53011/500000)⟩, ⟨689, false, (157891/500000)⟩, ⟨156, false, (102751/200000)⟩, ⟨346, false, (369403/1000000)⟩, ⟨56, false, (506273/1000000)⟩, ⟨36, true, (33571/200000)⟩, ⟨478, true, (82337/500000)⟩, ⟨279, true, (149609/1000000)⟩, ⟨17, true, (50631/500000)⟩, ⟨67, true, (26057/200000)⟩, ⟨678, true, (3271/25000)⟩, ⟨568, true, (9303/40000)⟩, ⟨468, true, (90539/500000)⟩, ⟨368, true, (48099/500000)⟩, ⟨179, true, (130851/1000000)⟩, ⟨157, true, (237/2500)⟩, ⟨169, true, (8869/40000)⟩, ⟨168, false, (17713/62500)⟩, ⟨357, true, (80839/500000)⟩, ⟨347, true, (46337/250000)⟩, ⟨167, true, (126667/1000000)⟩, ⟨134, false, (11239/15625)⟩, ⟨123, true, (174119/1000000)⟩, ⟨59, true, (140821/1000000)⟩, ⟨146, true, (125939/1000000)⟩, ⟨469, true, (57591/200000)⟩, ⟨379, true, (26513/250000)⟩, ⟨689, true, (136189/1000000)⟩, ⟨234, true, (174119/1000000)⟩, ⟨136, true, (125501/1000000)⟩, ⟨128, true, (200343/1000000)⟩, ⟨358, true, (54351/500000)⟩, ⟨38, true, (49561/500000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 40, 44, 45, 46, 51, 52, 59, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 61, [75, 15, 61], ⟨259, true, (335609/1000000)⟩⟩, ⟨.polynomial 86, [28, 35, 67], ⟨349, true, (961/2500)⟩⟩, ⟨.polynomial 63, [28, 36, 63], ⟨359, true, (36073/100000)⟩⟩, ⟨.polynomial 65, [40, 73, 27], ⟨139, true, (220113/500000)⟩⟩, ⟨.polynomial 87, [73, 71, 27], ⟨145, true, (351/1250)⟩⟩, ⟨.polynomial 66, [37, 25, 65], ⟨148, true, (400017/1000000)⟩⟩, ⟨.polynomial 67, [73, 72, 28], ⟨149, true, (316851/1000000)⟩⟩, ⟨.polynomial 68, [21, 73, 65], ⟨489, true, (175337/500000)⟩⟩]
def state64 : List Endpoint := [⟨489, true, (175337/500000)⟩, ⟨149, true, (316851/1000000)⟩, ⟨148, true, (400017/1000000)⟩, ⟨145, true, (351/1250)⟩, ⟨139, true, (220113/500000)⟩, ⟨359, true, (36073/100000)⟩, ⟨349, true, (961/2500)⟩, ⟨259, true, (335609/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [31, 71, 36], ⟨156, true, (314467/1000000)⟩⟩, ⟨.polynomial 71, [37, 69, 27], ⟨178, true, (350507/1000000)⟩⟩, ⟨.polynomial 72, [70, 34, 45], ⟨189, true, (225457/500000)⟩⟩, ⟨.polynomial 1, [98, 93, 17, 51, 68], ⟨28, true, (60333/500000)⟩⟩, ⟨.polynomial 6, [99, 51, 97, 92, 66], ⟨38, true, (4957/50000)⟩⟩, ⟨.polynomial 7, [43, 52, 93, 84, 67], ⟨138, true, (2217/20000)⟩⟩, ⟨.polynomial 73, [87, 0, 86, 85, 43], ⟨358, true, (54381/500000)⟩⟩, ⟨.polynomial 88, [87, 85, 13, 36, 26], ⟨389, true, (30879/250000)⟩⟩]
def state65 : List Endpoint := [⟨389, true, (30879/250000)⟩, ⟨358, true, (54381/500000)⟩, ⟨138, true, (2217/20000)⟩, ⟨38, true, (4957/50000)⟩, ⟨28, true, (60333/500000)⟩, ⟨189, true, (225457/500000)⟩, ⟨178, true, (350507/1000000)⟩, ⟨156, true, (314467/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 103, [52, 10, 95, 88, 45], ⟨248, true, (30341/200000)⟩⟩, ⟨.polynomial 76, [100, 36, 99, 80, 29], ⟨578, true, (170207/1000000)⟩⟩, ⟨.polynomial 101, [104, 14, 99, 48, 69], ⟨13, true, (109851/1000000)⟩⟩, ⟨.polynomial 11, [105, 12, 100, 98, 70], ⟨14, true, (66273/500000)⟩⟩, ⟨.polynomial 99, [106, 9, 101, 58, 71], ⟨18, true, (116451/1000000)⟩⟩, ⟨.polynomial 12, [0, 85, 102, 86, 64], ⟨15, true, (54617/500000)⟩⟩, ⟨.polynomial 90, [52, 104, 8, 28, 102, 0, 79], ⟨128, true, (4041/20000)⟩⟩, ⟨.polynomial 104, [26, 54, 57, 29, 25, 106, 80], ⟨279, true, (29953/200000)⟩⟩]
def state66 : List Endpoint := [⟨279, true, (29953/200000)⟩, ⟨128, true, (4041/20000)⟩, ⟨15, true, (54617/500000)⟩, ⟨18, true, (116451/1000000)⟩, ⟨14, true, (66273/500000)⟩, ⟨13, true, (109851/1000000)⟩, ⟨578, true, (170207/1000000)⟩, ⟨248, true, (30341/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 15, [84, 109, 45, 2, 10, 29, 79], ⟨136, true, (201/1600)⟩⟩, ⟨.polynomial 18, [19, 95, 17, 0, 18, 46, 68], ⟨346, true, (32387/200000)⟩⟩, ⟨.polynomial 92, [102, 15, 88, 3, 25, 86, 71], ⟨269, true, (154311/1000000)⟩⟩, ⟨.polynomial 27, [89, 13, 97, 92, 24, 87, 70], ⟨356, true, (186981/1000000)⟩⟩, ⟨.polynomial 93, [23, 46, 22, 91, 96, 56, 73], ⟨467, true, (10213/100000)⟩⟩, ⟨.polynomial 30, [114, 89, 7, 50, 10, 48, 79], ⟨68, true, (114773/1000000)⟩⟩, ⟨.polynomial 94, [34, 90, 30, 51, 60, 49, 80], ⟨268, true, (138323/1000000)⟩⟩, ⟨.polynomial 82, [103, 4, 14, 101, 111, 64, 40], ⟨234, true, (10933/62500)⟩⟩]
def state67 : List Endpoint := [⟨234, true, (10933/62500)⟩, ⟨268, true, (138323/1000000)⟩, ⟨68, true, (114773/1000000)⟩, ⟨467, true, (10213/100000)⟩, ⟨356, true, (186981/1000000)⟩, ⟨269, true, (154311/1000000)⟩, ⟨346, true, (32387/200000)⟩, ⟨136, true, (201/1600)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 95, [97, 102, 18, 94, 17, 56, 82], ⟨689, true, (68217/500000)⟩⟩, ⟨.polynomial 32, [104, 91, 19, 94, 18, 55, 78], ⟨379, true, (21227/200000)⟩⟩, ⟨.polynomial 100, [47, 118, 8], ⟨34, true, (42279/100000)⟩⟩, ⟨.polynomial 37, [52, 5, 53], ⟨78, true, (187949/500000)⟩⟩, ⟨.polynomial 96, [114, 110, 7], ⟨247, true, (28813/100000)⟩⟩, ⟨.polynomial 40, [6, 10, 4], ⟨289, true, (107267/250000)⟩⟩, ⟨.polynomial 83, [9, 104, 97], ⟨469, true, (28813/100000)⟩⟩, ⟨.polynomial 45, [21, 100, 97], ⟨589, true, (356207/1000000)⟩⟩]
def state68 : List Endpoint := [⟨589, true, (356207/1000000)⟩, ⟨469, true, (28813/100000)⟩, ⟨289, true, (107267/250000)⟩, ⟨247, true, (28813/100000)⟩, ⟨78, true, (187949/500000)⟩, ⟨34, true, (42279/100000)⟩, ⟨379, true, (21227/200000)⟩, ⟨689, true, (68217/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨589, true, (356207/1000000)⟩, ⟨469, true, (28813/100000)⟩, ⟨289, true, (107267/250000)⟩, ⟨247, true, (28813/100000)⟩, ⟨78, true, (187949/500000)⟩, ⟨34, true, (42279/100000)⟩, ⟨379, true, (21227/200000)⟩, ⟨689, true, (68217/500000)⟩, ⟨234, true, (10933/62500)⟩, ⟨68, true, (114773/1000000)⟩, ⟨356, true, (186981/1000000)⟩, ⟨269, true, (154311/1000000)⟩, ⟨346, true, (32387/200000)⟩, ⟨136, true, (201/1600)⟩, ⟨279, true, (29953/200000)⟩, ⟨128, true, (4041/20000)⟩, ⟨15, true, (54617/500000)⟩, ⟨18, true, (116451/1000000)⟩, ⟨14, true, (66273/500000)⟩, ⟨13, true, (109851/1000000)⟩, ⟨578, true, (170207/1000000)⟩, ⟨389, true, (30879/250000)⟩, ⟨358, true, (54381/500000)⟩, ⟨38, true, (4957/50000)⟩, ⟨28, true, (60333/500000)⟩, ⟨178, true, (350507/1000000)⟩, ⟨156, true, (314467/1000000)⟩, ⟨489, true, (175337/500000)⟩, ⟨148, true, (400017/1000000)⟩, ⟨145, true, (351/1250)⟩, ⟨245, true, (323851/1000000)⟩, ⟨237, true, (88477/250000)⟩, ⟨56, true, (63257/200000)⟩, ⟨25, true, (51983/125000)⟩, ⟨236, true, (77443/500000)⟩, ⟨367, true, (53011/500000)⟩, ⟨156, false, (102751/200000)⟩, ⟨56, false, (506273/1000000)⟩, ⟨478, true, (82337/500000)⟩, ⟨17, true, (50631/500000)⟩, ⟨67, true, (26057/200000)⟩, ⟨568, true, (9303/40000)⟩, ⟨468, true, (90539/500000)⟩, ⟨169, true, (8869/40000)⟩, ⟨168, false, (17713/62500)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 34, 35, 41, 43, 45, 46, 47, 48, 50, 52, 54, 56, 57, 59, 60, 64, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 47, [64, 43, 7], ⟨189, true, (451159/1000000)⟩⟩, ⟨.polynomial 48, [2, 52], ⟨146, true, (1969/15625)⟩⟩, ⟨.polynomial 102, [68, 39], ⟨59, true, (5637/40000)⟩⟩, ⟨.polynomial 50, [11], ⟨123, true, (10933/62500)⟩⟩, ⟨.polynomial 52, [33], ⟨134, false, (899/1250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [65, 47, 14, 93, 44, 76, 30], ⟨167, true, (12679/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [43, 73, 46, 93, 11, 83, 18], ⟨347, true, (92771/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [44, 74, 47, 94, 96, 17], ⟨357, true, (20229/125000)⟩⟩]
def state69 : List Endpoint := [⟨357, true, (20229/125000)⟩, ⟨347, true, (92771/500000)⟩, ⟨167, true, (12679/100000)⟩, ⟨134, false, (899/1250)⟩, ⟨123, true, (10933/62500)⟩, ⟨59, true, (5637/40000)⟩, ⟨146, true, (1969/15625)⟩, ⟨189, true, (451159/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [45, 75, 48, 95, 25, 57, 52], ⟨178, false, (561637/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [68, 50, 18, 41, 26, 58], ⟨168, false, (282843/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 51, 19, 42, 95, 78, 9], ⟨169, true, (111121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [70, 31, 15, 98, 27, 80], ⟨157, true, (1482/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 32, 16, 99, 97, 80, 11], ⟨179, true, (65501/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [58, 48, 91, 47, 43, 90, 86], ⟨456, true, (13789/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [71, 0, 94, 96, 104, 32, 30], ⟨16, true, (50259/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 16, 26, 97, 99, 91, 36], ⟨368, true, (96237/1000000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (96237/1000000)⟩, ⟨16, true, (50259/500000)⟩, ⟨456, true, (13789/100000)⟩, ⟨179, true, (65501/500000)⟩, ⟨157, true, (1482/15625)⟩, ⟨169, true, (111121/500000)⟩, ⟨168, false, (282843/1000000)⟩, ⟨178, false, (561637/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 86, 30, 19, 100, 92, 37], ⟨378, true, (103031/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [70, 6, 91, 30, 93, 45, 44], ⟨468, true, (90647/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [71, 7, 92, 31, 40, 87, 18], ⟨568, true, (232693/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [72, 8, 93, 32, 2, 44, 81], ⟨678, true, (65469/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 8, 91, 93, 108, 52, 5], ⟨67, true, (32573/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [71, 83, 91, 59, 39, 38, 106], ⟨17, true, (101407/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [72, 84, 92, 60, 103, 24], ⟨279, true, (74941/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [59, 17, 90, 11, 95, 51, 5], ⟨478, true, (41219/250000)⟩⟩]
def state71 : List Endpoint := [⟨478, true, (41219/250000)⟩, ⟨279, true, (74941/500000)⟩, ⟨17, true, (101407/1000000)⟩, ⟨67, true, (32573/250000)⟩, ⟨678, true, (65469/500000)⟩, ⟨568, true, (232693/1000000)⟩, ⟨468, true, (90647/500000)⟩, ⟨378, true, (103031/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [73, 88, 5, 50, 113, 43, 47], ⟨36, true, (168021/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [74, 89, 6, 51, 41, 84], ⟨56, false, (506097/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [75, 90, 7, 52, 72, 21, 102], ⟨346, false, (184557/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [76, 91, 8, 53, 76], ⟨156, false, (513637/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [77, 92, 9, 54, 28, 75], ⟨689, false, (315559/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [78, 54, 49, 17, 62, 119, 53], ⟨27, true, (46191/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [78, 92, 95, 50, 40, 14, 104], ⟨367, true, (2121/20000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [22, 11, 95, 25, 27, 62, 115], ⟨236, true, (155303/1000000)⟩⟩]
def state72 : List Endpoint := [⟨236, true, (155303/1000000)⟩, ⟨367, true, (2121/20000)⟩, ⟨27, true, (46191/200000)⟩, ⟨689, false, (315559/1000000)⟩, ⟨156, false, (513637/1000000)⟩, ⟨346, false, (184557/500000)⟩, ⟨56, false, (506097/1000000)⟩, ⟨36, true, (168021/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨236, true, (155303/1000000)⟩, ⟨367, true, (2121/20000)⟩, ⟨27, true, (46191/200000)⟩, ⟨689, false, (315559/1000000)⟩, ⟨156, false, (513637/1000000)⟩, ⟨346, false, (184557/500000)⟩, ⟨56, false, (506097/1000000)⟩, ⟨36, true, (168021/1000000)⟩, ⟨478, true, (41219/250000)⟩, ⟨279, true, (74941/500000)⟩, ⟨17, true, (101407/1000000)⟩, ⟨67, true, (32573/250000)⟩, ⟨678, true, (65469/500000)⟩, ⟨568, true, (232693/1000000)⟩, ⟨468, true, (90647/500000)⟩, ⟨368, true, (96237/1000000)⟩, ⟨456, true, (13789/100000)⟩, ⟨179, true, (65501/500000)⟩, ⟨157, true, (1482/15625)⟩, ⟨169, true, (111121/500000)⟩, ⟨168, false, (282843/1000000)⟩, ⟨357, true, (20229/125000)⟩, ⟨347, true, (92771/500000)⟩, ⟨167, true, (12679/100000)⟩, ⟨134, false, (899/1250)⟩, ⟨123, true, (10933/62500)⟩, ⟨59, true, (5637/40000)⟩, ⟨146, true, (1969/15625)⟩, ⟨469, true, (28813/100000)⟩, ⟨379, true, (21227/200000)⟩, ⟨689, true, (68217/500000)⟩, ⟨234, true, (10933/62500)⟩, ⟨269, true, (154311/1000000)⟩, ⟨136, true, (201/1600)⟩, ⟨128, true, (4041/20000)⟩, ⟨358, true, (54381/500000)⟩, ⟨38, true, (4957/50000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 33, 38, 39, 40, 43, 45, 47, 54, 55, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 54, [2, 79, 71], ⟨25, true, (83391/200000)⟩⟩, ⟨.polynomial 56, [80, 12, 60], ⟨56, true, (79073/250000)⟩⟩, ⟨.polynomial 58, [2, 72, 3], ⟨237, true, (354353/1000000)⟩⟩, ⟨.polynomial 59, [3, 35, 69], ⟨239, true, (201307/500000)⟩⟩, ⟨.polynomial 60, [78, 76, 20], ⟨245, true, (32389/100000)⟩⟩, ⟨.polynomial 61, [76, 14, 62], ⟨259, true, (167941/500000)⟩⟩, ⟨.polynomial 86, [28, 35, 68], ⟨349, true, (384677/1000000)⟩⟩, ⟨.polynomial 63, [28, 36, 64], ⟨359, true, (360967/1000000)⟩⟩]
def state73 : List Endpoint := [⟨359, true, (360967/1000000)⟩, ⟨349, true, (384677/1000000)⟩, ⟨259, true, (167941/500000)⟩, ⟨245, true, (32389/100000)⟩, ⟨239, true, (201307/500000)⟩, ⟨237, true, (354353/1000000)⟩, ⟨56, true, (79073/250000)⟩, ⟨25, true, (83391/200000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 65, [41, 74, 27], ⟨139, true, (440867/1000000)⟩⟩, ⟨.polynomial 87, [74, 72, 27], ⟨145, true, (17553/62500)⟩⟩, ⟨.polynomial 66, [37, 24, 66], ⟨148, true, (40031/100000)⟩⟩, ⟨.polynomial 67, [74, 73, 28], ⟨149, true, (158501/500000)⟩⟩, ⟨.polynomial 68, [20, 74, 66], ⟨489, true, (87719/250000)⟩⟩, ⟨.polynomial 69, [31, 72, 36], ⟨156, true, (157319/500000)⟩⟩, ⟨.polynomial 71, [37, 70, 26], ⟨178, true, (43841/125000)⟩⟩, ⟨.polynomial 72, [71, 34, 45], ⟨189, true, (112919/250000)⟩⟩]
def state74 : List Endpoint := [⟨189, true, (112919/250000)⟩, ⟨178, true, (43841/125000)⟩, ⟨156, true, (157319/500000)⟩, ⟨489, true, (87719/250000)⟩, ⟨149, true, (158501/500000)⟩, ⟨148, true, (40031/100000)⟩, ⟨145, true, (17553/62500)⟩, ⟨139, true, (440867/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 1, [99, 94, 15, 52, 69], ⟨28, true, (60399/500000)⟩⟩, ⟨.polynomial 6, [100, 52, 98, 93, 67], ⟨38, true, (99147/1000000)⟩⟩, ⟨.polynomial 7, [43, 53, 94, 85, 68], ⟨138, true, (110981/1000000)⟩⟩, ⟨.polynomial 73, [88, 0, 87, 86, 43], ⟨358, true, (108799/1000000)⟩⟩, ⟨.polynomial 88, [88, 86, 13, 35, 25], ⟨389, true, (61863/500000)⟩⟩, ⟨.polynomial 103, [52, 10, 96, 89, 45], ⟨248, true, (152247/1000000)⟩⟩, ⟨.polynomial 76, [101, 35, 100, 81, 28], ⟨578, true, (10643/62500)⟩⟩, ⟨.polynomial 101, [105, 14, 100, 48, 70], ⟨13, true, (11011/100000)⟩⟩]
def state75 : List Endpoint := [⟨13, true, (11011/100000)⟩, ⟨578, true, (10643/62500)⟩, ⟨248, true, (152247/1000000)⟩, ⟨389, true, (61863/500000)⟩, ⟨358, true, (108799/1000000)⟩, ⟨138, true, (110981/1000000)⟩, ⟨38, true, (99147/1000000)⟩, ⟨28, true, (60399/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 11, [106, 12, 101, 99, 71], ⟨14, true, (132573/1000000)⟩⟩, ⟨.polynomial 99, [107, 9, 102, 59, 72], ⟨18, true, (29223/250000)⟩⟩, ⟨.polynomial 12, [0, 86, 103, 87, 65], ⟨15, true, (54647/500000)⟩⟩, ⟨.polynomial 90, [52, 105, 8, 26, 103, 0, 80], ⟨128, true, (202897/1000000)⟩⟩, ⟨.polynomial 104, [25, 54, 57, 27, 24, 107, 81], ⟨279, true, (75091/500000)⟩⟩, ⟨.polynomial 15, [85, 110, 44, 2, 10, 27, 80], ⟨136, true, (25137/200000)⟩⟩, ⟨.polynomial 18, [19, 96, 17, 0, 18, 45, 69], ⟨346, true, (162081/1000000)⟩⟩, ⟨.polynomial 92, [103, 15, 89, 3, 25, 87, 72], ⟨269, true, (38677/250000)⟩⟩]
def state76 : List Endpoint := [⟨269, true, (38677/250000)⟩, ⟨346, true, (162081/1000000)⟩, ⟨136, true, (25137/200000)⟩, ⟨279, true, (75091/500000)⟩, ⟨128, true, (202897/1000000)⟩, ⟨15, true, (54647/500000)⟩, ⟨18, true, (29223/250000)⟩, ⟨14, true, (132573/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 27, [90, 13, 98, 93, 24, 88, 71], ⟨356, true, (93533/500000)⟩⟩, ⟨.polynomial 93, [23, 45, 22, 92, 97, 56, 74], ⟨467, true, (102217/1000000)⟩⟩, ⟨.polynomial 30, [115, 90, 7, 49, 10, 47, 80], ⟨68, true, (28717/250000)⟩⟩, ⟨.polynomial 82, [103, 3, 13, 101, 111, 63, 38], ⟨234, true, (8769/50000)⟩⟩, ⟨.polynomial 95, [97, 102, 17, 94, 16, 55, 82], ⟨689, true, (2731/20000)⟩⟩, ⟨.polynomial 32, [104, 91, 18, 94, 17, 54, 78], ⟨379, true, (4247/40000)⟩⟩, ⟨.polynomial 100, [45, 118, 7], ⟨34, true, (211551/500000)⟩⟩, ⟨.polynomial 37, [50, 4, 51], ⟨78, true, (188049/500000)⟩⟩]
def state77 : List Endpoint := [⟨78, true, (188049/500000)⟩, ⟨34, true, (211551/500000)⟩, ⟨379, true, (4247/40000)⟩, ⟨689, true, (2731/20000)⟩, ⟨234, true, (8769/50000)⟩, ⟨68, true, (28717/250000)⟩, ⟨467, true, (102217/1000000)⟩, ⟨356, true, (93533/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨78, true, (188049/500000)⟩, ⟨34, true, (211551/500000)⟩, ⟨379, true, (4247/40000)⟩, ⟨689, true, (2731/20000)⟩, ⟨234, true, (8769/50000)⟩, ⟨68, true, (28717/250000)⟩, ⟨467, true, (102217/1000000)⟩, ⟨356, true, (93533/500000)⟩, ⟨269, true, (38677/250000)⟩, ⟨346, true, (162081/1000000)⟩, ⟨136, true, (25137/200000)⟩, ⟨279, true, (75091/500000)⟩, ⟨128, true, (202897/1000000)⟩, ⟨15, true, (54647/500000)⟩, ⟨18, true, (29223/250000)⟩, ⟨14, true, (132573/1000000)⟩, ⟨578, true, (10643/62500)⟩, ⟨389, true, (61863/500000)⟩, ⟨358, true, (108799/1000000)⟩, ⟨38, true, (99147/1000000)⟩, ⟨28, true, (60399/500000)⟩, ⟨178, true, (43841/125000)⟩, ⟨156, true, (157319/500000)⟩, ⟨489, true, (87719/250000)⟩, ⟨148, true, (40031/100000)⟩, ⟨145, true, (17553/62500)⟩, ⟨245, true, (32389/100000)⟩, ⟨237, true, (354353/1000000)⟩, ⟨56, true, (79073/250000)⟩, ⟨25, true, (83391/200000)⟩, ⟨236, true, (155303/1000000)⟩, ⟨367, true, (2121/20000)⟩, ⟨156, false, (513637/1000000)⟩, ⟨56, false, (506097/1000000)⟩, ⟨478, true, (41219/250000)⟩, ⟨17, true, (101407/1000000)⟩, ⟨67, true, (32573/250000)⟩, ⟨568, true, (232693/1000000)⟩, ⟨468, true, (90647/500000)⟩, ⟨169, true, (111121/500000)⟩, ⟨168, false, (282843/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (685970303/984390625)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 27, 29, 30, 35, 37, 38, 39, 40, 41, 44, 46, 48, 50, 51, 53, 54, 59, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 96, [78, 74, 6], ⟨247, true, (288217/1000000)⟩⟩, ⟨.polynomial 39, [76, 12, 62], ⟨259, true, (168091/500000)⟩⟩, ⟨.polynomial 83, [8, 68, 61], ⟨469, true, (288217/1000000)⟩⟩, ⟨.polynomial 45, [19, 64, 61], ⟨589, true, (5567/15625)⟩⟩, ⟨.polynomial 47, [64, 43, 7], ⟨189, true, (28237/62500)⟩⟩, ⟨.polynomial 48, [2, 52], ⟨146, true, (63027/500000)⟩⟩, ⟨.polynomial 102, [68, 39], ⟨59, true, (140973/1000000)⟩⟩, ⟨.polynomial 50, [11], ⟨123, true, (8769/50000)⟩⟩]
def state78 : List Endpoint := [⟨123, true, (8769/50000)⟩, ⟨59, true, (140973/1000000)⟩, ⟨146, true, (63027/500000)⟩, ⟨189, true, (28237/62500)⟩, ⟨589, true, (5567/15625)⟩, ⟨469, true, (288217/1000000)⟩, ⟨259, true, (168091/500000)⟩, ⟨247, true, (288217/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 52, [33], ⟨134, false, (44947/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [65, 47, 14, 93, 44, 76, 30], ⟨167, true, (25371/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [43, 73, 46, 93, 11, 83, 19], ⟨347, true, (11603/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [44, 74, 47, 94, 96, 18], ⟨357, true, (10119/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [45, 75, 48, 95, 26, 57, 52], ⟨178, false, (140339/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [68, 50, 18, 41, 27, 58], ⟨168, false, (28259/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [69, 51, 19, 42, 95, 78, 9], ⟨169, true, (222473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [70, 31, 15, 98, 28, 80], ⟨157, true, (9487/100000)⟩⟩]
def state79 : List Endpoint := [⟨157, true, (9487/100000)⟩, ⟨169, true, (222473/1000000)⟩, ⟨168, false, (28259/100000)⟩, ⟨178, false, (140339/250000)⟩, ⟨357, true, (10119/62500)⟩, ⟨347, true, (11603/62500)⟩, ⟨167, true, (25371/200000)⟩, ⟨134, false, (44947/62500)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 32, 16, 99, 97, 80, 11], ⟨179, true, (131069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [58, 48, 91, 47, 43, 90, 86], ⟨456, true, (137907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [71, 0, 94, 96, 104, 33, 31], ⟨16, true, (100529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 16, 27, 97, 99, 91, 36], ⟨368, true, (4813/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 86, 31, 19, 100, 92, 37], ⟨378, true, (103103/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [70, 6, 91, 31, 93, 45, 44], ⟨468, true, (11337/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [71, 7, 92, 32, 40, 87, 18], ⟨568, true, (116377/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [72, 8, 93, 33, 2, 44, 81], ⟨678, true, (65497/500000)⟩⟩]
def state80 : List Endpoint := [⟨678, true, (65497/500000)⟩, ⟨568, true, (116377/500000)⟩, ⟨468, true, (11337/62500)⟩, ⟨378, true, (103103/1000000)⟩, ⟨368, true, (4813/50000)⟩, ⟨16, true, (100529/1000000)⟩, ⟨456, true, (137907/1000000)⟩, ⟨179, true, (131069/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 8, 91, 93, 108, 52, 5], ⟨67, true, (26059/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [71, 83, 91, 59, 40, 39, 106], ⟨17, true, (101469/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [58, 16, 89, 10, 94, 50, 4], ⟨478, true, (20621/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [72, 87, 4, 49, 40, 82], ⟨56, false, (63251/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [73, 88, 5, 50, 70, 19, 100], ⟨346, false, (92231/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [74, 89, 6, 51, 25, 72], ⟨689, false, (31541/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [75, 51, 46, 14, 59, 116, 50], ⟨27, true, (28939/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [75, 89, 92, 47, 38, 11, 101], ⟨367, true, (6629/62500)⟩⟩]
def state81 : List Endpoint := [⟨367, true, (6629/62500)⟩, ⟨27, true, (28939/125000)⟩, ⟨689, false, (31541/100000)⟩, ⟨346, false, (92231/250000)⟩, ⟨56, false, (63251/125000)⟩, ⟨478, true, (20621/125000)⟩, ⟨17, true, (101469/1000000)⟩, ⟨67, true, (26059/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨367, true, (6629/62500)⟩, ⟨27, true, (28939/125000)⟩, ⟨689, false, (31541/100000)⟩, ⟨346, false, (92231/250000)⟩, ⟨56, false, (63251/125000)⟩, ⟨478, true, (20621/125000)⟩, ⟨17, true, (101469/1000000)⟩, ⟨67, true, (26059/200000)⟩, ⟨678, true, (65497/500000)⟩, ⟨568, true, (116377/500000)⟩, ⟨468, true, (11337/62500)⟩, ⟨368, true, (4813/50000)⟩, ⟨456, true, (137907/1000000)⟩, ⟨179, true, (131069/1000000)⟩, ⟨157, true, (9487/100000)⟩, ⟨169, true, (222473/1000000)⟩, ⟨168, false, (28259/100000)⟩, ⟨178, false, (140339/250000)⟩, ⟨357, true, (10119/62500)⟩, ⟨347, true, (11603/62500)⟩, ⟨167, true, (25371/200000)⟩, ⟨134, false, (44947/62500)⟩, ⟨123, true, (8769/50000)⟩, ⟨59, true, (140973/1000000)⟩, ⟨146, true, (63027/500000)⟩, ⟨469, true, (288217/1000000)⟩, ⟨259, true, (168091/500000)⟩, ⟨379, true, (4247/40000)⟩, ⟨689, true, (2731/20000)⟩, ⟨234, true, (8769/50000)⟩, ⟨269, true, (38677/250000)⟩, ⟨136, true, (25137/200000)⟩, ⟨128, true, (202897/1000000)⟩, ⟨358, true, (108799/1000000)⟩, ⟨38, true, (99147/1000000)⟩, ⟨237, true, (354353/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 34, 35, 36, 40, 42, 44, 50, 51, 59, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [17, 8, 54, 20, 22, 35, 74], ⟨236, true, (77761/500000)⟩⟩, ⟨.polynomial 54, [2, 78, 70], ⟨25, true, (52189/125000)⟩⟩, ⟨.polynomial 56, [79, 9, 59], ⟨56, true, (63259/200000)⟩⟩, ⟨.polynomial 58, [2, 71, 3], ⟨237, true, (177293/500000)⟩⟩, ⟨.polynomial 59, [3, 34, 68], ⟨239, true, (40323/100000)⟩⟩, ⟨.polynomial 60, [77, 75, 17], ⟨245, true, (323907/1000000)⟩⟩, ⟨.polynomial 86, [25, 33, 66], ⟨349, true, (384823/1000000)⟩⟩, ⟨.polynomial 63, [25, 34, 62], ⟨359, true, (361079/1000000)⟩⟩]
def state82 : List Endpoint := [⟨359, true, (361079/1000000)⟩, ⟨349, true, (384823/1000000)⟩, ⟨245, true, (323907/1000000)⟩, ⟨239, true, (40323/100000)⟩, ⟨237, true, (177293/500000)⟩, ⟨56, true, (63259/200000)⟩, ⟨25, true, (52189/125000)⟩, ⟨236, true, (77761/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 65, [39, 72, 23], ⟨139, true, (220579/500000)⟩⟩, ⟨.polynomial 87, [72, 70, 23], ⟨145, true, (28087/100000)⟩⟩, ⟨.polynomial 66, [34, 20, 64], ⟨148, true, (200223/500000)⟩⟩, ⟨.polynomial 67, [72, 71, 24], ⟨149, true, (317069/1000000)⟩⟩, ⟨.polynomial 68, [17, 72, 64], ⟨489, true, (43871/125000)⟩⟩, ⟨.polynomial 69, [27, 70, 33], ⟨156, true, (12589/40000)⟩⟩, ⟨.polynomial 71, [34, 68, 22], ⟨178, true, (350849/1000000)⟩⟩, ⟨.polynomial 72, [69, 30, 43], ⟨189, true, (452023/1000000)⟩⟩]
def state83 : List Endpoint := [⟨189, true, (452023/1000000)⟩, ⟨178, true, (350849/1000000)⟩, ⟨156, true, (12589/40000)⟩, ⟨489, true, (43871/125000)⟩, ⟨149, true, (317069/1000000)⟩, ⟨148, true, (200223/500000)⟩, ⟨145, true, (28087/100000)⟩, ⟨139, true, (220579/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 1, [97, 92, 14, 50, 67], ⟨28, true, (3777/31250)⟩⟩, ⟨.polynomial 7, [39, 50, 91, 82, 65], ⟨138, true, (22211/200000)⟩⟩, ⟨.polynomial 73, [85, 0, 84, 83, 39], ⟨358, true, (108819/1000000)⟩⟩, ⟨.polynomial 88, [85, 83, 12, 30, 22], ⟨389, true, (30963/250000)⟩⟩, ⟨.polynomial 103, [49, 9, 93, 86, 41], ⟨248, true, (76271/500000)⟩⟩, ⟨.polynomial 76, [98, 30, 97, 78, 25], ⟨578, true, (170329/1000000)⟩⟩, ⟨.polynomial 101, [102, 13, 97, 44, 67], ⟨13, true, (110243/1000000)⟩⟩, ⟨.polynomial 11, [103, 11, 98, 96, 68], ⟨14, true, (26517/200000)⟩⟩]
def state84 : List Endpoint := [⟨14, true, (26517/200000)⟩, ⟨13, true, (110243/1000000)⟩, ⟨578, true, (170329/1000000)⟩, ⟨248, true, (76271/500000)⟩, ⟨389, true, (30963/250000)⟩, ⟨358, true, (108819/1000000)⟩, ⟨138, true, (22211/200000)⟩, ⟨28, true, (3777/31250)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 99, [104, 8, 99, 56, 69], ⟨18, true, (58553/500000)⟩⟩, ⟨.polynomial 12, [0, 83, 100, 84, 63], ⟨15, true, (54661/500000)⟩⟩, ⟨.polynomial 90, [48, 102, 8, 24, 100, 0, 77], ⟨128, true, (50841/250000)⟩⟩, ⟨.polynomial 104, [23, 50, 54, 25, 22, 104, 78], ⟨279, true, (15039/100000)⟩⟩, ⟨.polynomial 15, [82, 107, 39, 2, 10, 25, 77], ⟨136, true, (62859/500000)⟩⟩, ⟨.polynomial 92, [99, 13, 85, 2, 55, 83, 69], ⟨269, true, (30987/200000)⟩⟩, ⟨.polynomial 27, [86, 12, 94, 89, 22, 84, 68], ⟨356, true, (187111/1000000)⟩⟩, ⟨.polynomial 93, [21, 39, 20, 88, 93, 51, 71], ⟨467, true, (102261/1000000)⟩⟩]
def state85 : List Endpoint := [⟨467, true, (102261/1000000)⟩, ⟨356, true, (187111/1000000)⟩, ⟨269, true, (30987/200000)⟩, ⟨136, true, (62859/500000)⟩, ⟨279, true, (15039/100000)⟩, ⟨128, true, (50841/250000)⟩, ⟨15, true, (54661/500000)⟩, ⟨18, true, (58553/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨467, true, (102261/1000000)⟩, ⟨356, true, (187111/1000000)⟩, ⟨269, true, (30987/200000)⟩, ⟨136, true, (62859/500000)⟩, ⟨279, true, (15039/100000)⟩, ⟨128, true, (50841/250000)⟩, ⟨15, true, (54661/500000)⟩, ⟨18, true, (58553/500000)⟩, ⟨14, true, (26517/200000)⟩, ⟨13, true, (110243/1000000)⟩, ⟨578, true, (170329/1000000)⟩, ⟨248, true, (76271/500000)⟩, ⟨389, true, (30963/250000)⟩, ⟨358, true, (108819/1000000)⟩, ⟨138, true, (22211/200000)⟩, ⟨28, true, (3777/31250)⟩, ⟨178, true, (350849/1000000)⟩, ⟨156, true, (12589/40000)⟩, ⟨489, true, (43871/125000)⟩, ⟨148, true, (200223/500000)⟩, ⟨145, true, (28087/100000)⟩, ⟨245, true, (323907/1000000)⟩, ⟨237, true, (177293/500000)⟩, ⟨56, true, (63259/200000)⟩, ⟨25, true, (52189/125000)⟩, ⟨236, true, (77761/500000)⟩, ⟨367, true, (6629/62500)⟩, ⟨689, false, (31541/100000)⟩, ⟨56, false, (63251/125000)⟩, ⟨17, true, (101469/1000000)⟩, ⟨67, true, (26059/200000)⟩, ⟨678, true, (65497/500000)⟩, ⟨568, true, (116377/500000)⟩, ⟨468, true, (11337/62500)⟩, ⟨368, true, (4813/50000)⟩, ⟨179, true, (131069/1000000)⟩, ⟨169, true, (222473/1000000)⟩, ⟨168, false, (28259/100000)⟩, ⟨469, true, (288217/1000000)⟩, ⟨237, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 26, 28, 29, 30, 31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 45, 47, 48, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 109, 110, 111, 112, 113] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 30, [79, 57, 6, 34, 9, 32, 47], ⟨68, true, (114917/1000000)⟩⟩, ⟨.polynomial 82, [69, 3, 12, 67, 76, 39, 28], ⟨234, true, (87821/500000)⟩⟩, ⟨.polynomial 95, [64, 68, 16, 61, 15, 38, 49], ⟨689, true, (136607/1000000)⟩⟩, ⟨.polynomial 32, [70, 58, 17, 61, 16, 38, 46], ⟨379, true, (21239/200000)⟩⟩, ⟨.polynomial 37, [34, 3, 35], ⟨78, true, (188103/500000)⟩⟩, ⟨.polynomial 96, [79, 75, 5], ⟨247, true, (288261/1000000)⟩⟩, ⟨.polynomial 83, [6, 69, 62], ⟨469, true, (288261/1000000)⟩⟩, ⟨.polynomial 45, [17, 65, 62], ⟨589, true, (356329/1000000)⟩⟩]
def state86 : List Endpoint := [⟨589, true, (356329/1000000)⟩, ⟨469, true, (288261/1000000)⟩, ⟨247, true, (288261/1000000)⟩, ⟨78, true, (188103/500000)⟩, ⟨379, true, (21239/200000)⟩, ⟨689, true, (136607/1000000)⟩, ⟨234, true, (87821/500000)⟩, ⟨68, true, (114917/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 47, [65, 44, 5], ⟨189, true, (5651/12500)⟩⟩, ⟨.polynomial 48, [2, 53], ⟨146, true, (126073/1000000)⟩⟩, ⟨.polynomial 102, [69, 38], ⟨59, true, (140997/1000000)⟩⟩, ⟨.polynomial 50, [9], ⟨123, true, (87821/500000)⟩⟩, ⟨.polynomial 52, [32], ⟨134, false, (71913/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [66, 46, 12, 91, 42, 77, 29], ⟨167, true, (63443/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [42, 74, 44, 91, 93, 15], ⟨357, true, (8097/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [43, 75, 45, 92, 22, 58, 52], ⟨178, false, (561221/1000000)⟩⟩]
def state87 : List Endpoint := [⟨178, false, (561221/1000000)⟩, ⟨357, true, (8097/50000)⟩, ⟨167, true, (63443/500000)⟩, ⟨134, false, (71913/100000)⟩, ⟨123, true, (87821/500000)⟩, ⟨59, true, (140997/1000000)⟩, ⟨146, true, (126073/1000000)⟩, ⟨189, true, (5651/12500)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [68, 48, 15, 39, 92, 77, 7], ⟨169, true, (111289/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [69, 27, 12, 94, 23, 79], ⟨157, true, (94881/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 28, 13, 95, 94, 79, 9], ⟨179, true, (1311/10000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [58, 45, 89, 44, 40, 88, 84], ⟨456, true, (27583/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 0, 92, 94, 100, 28, 26], ⟨16, true, (20107/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 14, 23, 95, 96, 89, 33], ⟨368, true, (96273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 85, 26, 16, 97, 90, 34], ⟨378, true, (51573/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [69, 6, 89, 26, 91, 42, 41], ⟨468, true, (567/3125)⟩⟩]
def state88 : List Endpoint := [⟨468, true, (567/3125)⟩, ⟨378, true, (51573/500000)⟩, ⟨368, true, (96273/1000000)⟩, ⟨16, true, (20107/200000)⟩, ⟨456, true, (27583/200000)⟩, ⟨179, true, (1311/10000)⟩, ⟨157, true, (94881/1000000)⟩, ⟨169, true, (111289/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨468, true, (567/3125)⟩, ⟨378, true, (51573/500000)⟩, ⟨368, true, (96273/1000000)⟩, ⟨16, true, (20107/200000)⟩, ⟨179, true, (1311/10000)⟩, ⟨157, true, (94881/1000000)⟩, ⟨169, true, (111289/500000)⟩, ⟨178, false, (561221/1000000)⟩, ⟨357, true, (8097/50000)⟩, ⟨167, true, (63443/500000)⟩, ⟨134, false, (71913/100000)⟩, ⟨123, true, (87821/500000)⟩, ⟨59, true, (140997/1000000)⟩, ⟨146, true, (126073/1000000)⟩, ⟨589, true, (356329/1000000)⟩, ⟨379, true, (21239/200000)⟩, ⟨689, true, (136607/1000000)⟩, ⟨356, true, (187111/1000000)⟩, ⟨269, true, (30987/200000)⟩, ⟨136, true, (62859/500000)⟩, ⟨128, true, (50841/250000)⟩, ⟨15, true, (54661/500000)⟩, ⟨578, true, (170329/1000000)⟩, ⟨358, true, (108819/1000000)⟩, ⟨28, true, (3777/31250)⟩, ⟨178, true, (350849/1000000)⟩, ⟨156, true, (12589/40000)⟩, ⟨237, true, (177293/500000)⟩, ⟨56, true, (63259/200000)⟩, ⟨25, true, (52189/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (2727969067/3937562500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 25, 26, 27, 29, 30, 34, 37, 39, 40, 41, 46, 47, 48, 64, 65, 66, 67, 69, 70, 71, 72, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [35, 6, 51, 19, 23, 47, 14], ⟨568, true, (232787/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [36, 7, 52, 20, 2, 26, 42], ⟨678, true, (65513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 7, 51, 52, 64, 30, 5], ⟨67, true, (16287/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [36, 45, 2, 29, 24, 42], ⟨56, false, (252981/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [37, 29, 26, 9, 33, 68, 28], ⟨27, true, (231799/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [37, 46, 48, 27, 22, 7, 56], ⟨367, true, (13259/125000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [13, 4, 48, 15, 17, 33, 65], ⟨236, true, (155641/1000000)⟩⟩, ⟨.polynomial 54, [2, 68, 63], ⟨25, true, (417799/1000000)⟩⟩]
def state89 : List Endpoint := [⟨25, true, (417799/1000000)⟩, ⟨236, true, (155641/1000000)⟩, ⟨367, true, (13259/125000)⟩, ⟨27, true, (231799/1000000)⟩, ⟨56, false, (252981/500000)⟩, ⟨67, true, (16287/125000)⟩, ⟨678, true, (65513/500000)⟩, ⟨568, true, (232787/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 58, [1, 63, 2], ⟨237, true, (354713/1000000)⟩⟩, ⟨.polynomial 59, [2, 27, 60], ⟨239, true, (50447/125000)⟩⟩, ⟨.polynomial 63, [18, 25, 53], ⟨359, true, (72227/200000)⟩⟩, ⟨.polynomial 65, [30, 62, 17], ⟨139, true, (27581/62500)⟩⟩, ⟨.polynomial 66, [25, 12, 54], ⟨148, true, (400513/1000000)⟩⟩, ⟨.polynomial 67, [62, 61, 17], ⟨149, true, (3171/10000)⟩⟩, ⟨.polynomial 69, [19, 59, 23], ⟨156, true, (314767/1000000)⟩⟩, ⟨.polynomial 71, [24, 57, 13], ⟨178, true, (5483/15625)⟩⟩]
def state90 : List Endpoint := [⟨178, true, (5483/15625)⟩, ⟨156, true, (314767/1000000)⟩, ⟨149, true, (3171/10000)⟩, ⟨148, true, (400513/1000000)⟩, ⟨139, true, (27581/62500)⟩, ⟨359, true, (72227/200000)⟩, ⟨239, true, (50447/125000)⟩, ⟨237, true, (354713/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨178, true, (5483/15625)⟩, ⟨156, true, (314767/1000000)⟩, ⟨149, true, (3171/10000)⟩, ⟨148, true, (400513/1000000)⟩, ⟨139, true, (27581/62500)⟩, ⟨359, true, (72227/200000)⟩, ⟨239, true, (50447/125000)⟩, ⟨237, true, (354713/1000000)⟩, ⟨25, true, (417799/1000000)⟩, ⟨236, true, (155641/1000000)⟩, ⟨56, false, (252981/500000)⟩, ⟨67, true, (16287/125000)⟩, ⟨568, true, (232787/1000000)⟩, ⟨468, true, (567/3125)⟩, ⟨368, true, (96273/1000000)⟩, ⟨169, true, (111289/500000)⟩, ⟨134, false, (71913/100000)⟩, ⟨123, true, (87821/500000)⟩, ⟨59, true, (140997/1000000)⟩, ⟨379, true, (21239/200000)⟩, ⟨689, true, (136607/1000000)⟩, ⟨128, true, (50841/250000)⟩, ⟨358, true, (108819/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (65273183/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 18, 22, 26, 27, 28, 31, 32, 36, 39, 46, 47, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 72, [29, 15, 20], ⟨189, true, (90437/200000)⟩⟩, ⟨.polynomial 7, [18, 23, 44, 38, 28], ⟨138, true, (111097/1000000)⟩⟩, ⟨.polynomial 73, [41, 0, 40, 39, 18], ⟨358, true, (10883/100000)⟩⟩, ⟨.polynomial 101, [51, 7, 47, 20, 29], ⟨13, true, (55157/500000)⟩⟩, ⟨.polynomial 99, [52, 3, 48, 25, 30], ⟨18, true, (58609/500000)⟩⟩, ⟨.polynomial 12, [0, 38, 49, 39, 29], ⟨15, true, (54669/500000)⟩⟩, ⟨.polynomial 104, [13, 24, 25, 14, 12, 51, 34], ⟨279, true, (75251/500000)⟩⟩, ⟨.polynomial 27, [38, 5, 43, 41, 12, 36, 31], ⟨356, true, (37427/200000)⟩⟩]
def state91 : List Endpoint := [⟨356, true, (37427/200000)⟩, ⟨279, true, (75251/500000)⟩, ⟨15, true, (54669/500000)⟩, ⟨18, true, (58609/500000)⟩, ⟨13, true, (55157/500000)⟩, ⟨358, true, (10883/100000)⟩, ⟨138, true, (111097/1000000)⟩, ⟨189, true, (90437/200000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 30, [55, 37, 2, 22, 4, 20, 33], ⟨68, true, (1796/15625)⟩⟩, ⟨.polynomial 95, [43, 45, 7, 40, 6, 24, 34], ⟨689, true, (34159/250000)⟩⟩, ⟨.polynomial 36, [56, 1, 23], ⟨48, true, (48673/125000)⟩⟩, ⟨.polynomial 38, [20, 52, 3], ⟨235, true, (6809/15625)⟩⟩, ⟨.polynomial 39, [52, 5, 42], ⟨259, true, (168251/500000)⟩⟩, ⟨.polynomial 47, [42, 28, 3], ⟨189, true, (226107/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [24, 46, 25, 59, 61, 6], ⟨357, true, (161959/1000000)⟩⟩]
def state92 : List Endpoint := [⟨357, true, (161959/1000000)⟩, ⟨189, true, (226107/500000)⟩, ⟨259, true, (168251/500000)⟩, ⟨235, true, (6809/15625)⟩, ⟨48, true, (48673/125000)⟩, ⟨689, true, (34159/250000)⟩, ⟨68, true, (1796/15625)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-48673/125000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-6809/15625),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-168251/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-400513/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-3171/10000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-314767/1000000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-37427/200000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-161959/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-75251/500000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-1796/15625),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-5483/15625),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-226107/500000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (48673/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((48673/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (6809/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((6809/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (168251/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((168251/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (400513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((400513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (3171/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((3171/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (314767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((314767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (37427/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((37427/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (161959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((161959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (75251/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((75251/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (1796/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((1796/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (5483/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((5483/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨189, true, (226107/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((226107/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((123663/1000000),(575297/1000000)), ((62047/500000),(110061/250000)), ((279891/500000),(437953/500000)), ((489491/1000000),(873093/1000000)), ((504191/1000000),(437953/500000)), ((489491/1000000),(873093/1000000)), ((321221/1000000),(338821/500000)), ((138437/500000),(612551/1000000)), ((68627/250000),(357029/500000)), ((145607/250000),(876333/1000000)), ((14571/20000),1), ((123667/1000000),(70011/250000)), ((62047/500000),(491661/1000000)), ((161303/200000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(440719/1000000)), ((559281/1000000),(220/251)), ((243111/500000),(220/251)), ((460007/1000000),(220/251)), ((23343/55000),(220/251)), ((286437/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((214407/1000000),(730983/1000000)), ((258709/500000),(220/251)), ((363743/500000),1), ((31/251),(487111/1000000)), ((31/251),(498837/1000000)), ((185937/250000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(243111/500000)⟩, ⟨0,11,false,(487111/1000000)⟩, ⟨1,1,false,(440719/1000000)⟩, ⟨1,2,true,(559281/1000000)⟩, ⟨2,12,false,(498837/1000000)⟩, ⟨2,13,true,(185937/250000)⟩, ⟨3,4,true,(460007/1000000)⟩, ⟨4,10,true,(363743/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(440719/1000000)), ((559281/1000000),(220/251)), ((243111/500000),(220/251)), ((501163/1000000),(220/251)), ((23343/55000),(220/251)), ((286437/1000000),(8617/12500)), ((43301/200000),(38557/62500)), ((270481/1000000),(89317/125000)), ((258709/500000),(220/251)), ((363743/500000),1), ((31/251),(144657/500000)), ((31/251),(498837/1000000)), ((749151/1000000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(501163/1000000)⟩, ⟨6,11,false,(237991/500000)⟩, ⟨7,11,false,(144657/500000)⟩, ⟨8,13,true,(749151/1000000)⟩, ⟨9,7,false,(38557/62500)⟩, ⟨10,6,false,(8617/12500)⟩, ⟨11,8,false,(89317/125000)⟩, ⟨12,8,true,(270481/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(440719/1000000)), ((559281/1000000),(220/251)), ((97881/200000),(220/251)), ((501163/1000000),(220/251)), ((243111/500000),(220/251)), ((306557/1000000),(8617/12500)), ((267113/1000000),(38557/62500)), ((270481/1000000),(89317/125000)), ((560317/1000000),(220/251)), ((363743/500000),1), ((31/251),(144657/500000)), ((31/251),(124099/250000)), ((749151/1000000),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(267067/500000)⟩, ⟨14,7,true,(238449/1000000)⟩, ⟨15,6,true,(306557/1000000)⟩, ⟨16,7,true,(267113/1000000)⟩, ⟨17,9,true,(560317/1000000)⟩, ⟨18,5,true,(243111/500000)⟩, ⟨0,3,true,(97881/200000)⟩, ⟨2,12,false,(124099/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(440719/1000000)), ((559281/1000000),(220/251)), ((97881/200000),(220/251)), ((125901/250000),(220/251)), ((243111/500000),(436813/500000)), ((306557/1000000),(8617/12500)), ((267113/1000000),(613899/1000000)), ((274007/1000000),(89317/125000)), ((560317/1000000),(220/251)), ((363743/500000),1), ((31/251),(140303/500000)), ((31/251),(7747/15625)), ((160743/200000),1)]
def cutGroup3 : List Cut := [⟨5,4,true,(125901/250000)⟩, ⟨7,11,false,(140303/500000)⟩, ⟨19,13,true,(151677/200000)⟩, ⟨8,5,false,(436813/500000)⟩, ⟨8,13,true,(160743/200000)⟩, ⟨20,12,false,(7747/15625)⟩, ⟨9,7,false,(613899/1000000)⟩, ⟨12,8,true,(274007/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(31657/55000)), ((31/251),(440719/1000000)), ((559281/1000000),(43801/50000)), ((97881/200000),(436813/500000)), ((125901/250000),(43801/50000)), ((97881/200000),(436813/500000)), ((63607/200000),(42613/62500)), ((137059/500000),(613899/1000000)), ((274007/1000000),(89317/125000)), ((290047/500000),(220/251)), ((363743/500000),1), ((31/251),(140303/500000)), ((31/251),(7747/15625)), ((160743/200000),1)]
def cutGroup4 : List Cut := [⟨13,9,true,(290047/500000)⟩, ⟨15,6,true,(63607/200000)⟩, ⟨21,6,false,(42613/62500)⟩, ⟨16,7,true,(137059/500000)⟩, ⟨18,3,false,(436813/500000)⟩, ⟨18,5,true,(97881/200000)⟩, ⟨22,2,false,(43801/50000)⟩, ⟨23,4,false,(43801/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123663/1000000),(575353/1000000)), ((62003/500000),(440719/1000000)), ((559281/1000000),(43801/50000)), ((489491/1000000),(436813/500000)), ((125901/250000),(43801/50000)), ((97881/200000),(436813/500000)), ((63607/200000),(42613/62500)), ((137059/500000),(613899/1000000)), ((274007/1000000),(89317/125000)), ((290047/500000),(220/251)), ((363743/500000),1), ((123667/1000000),(140303/500000)), ((62003/500000),(7747/15625)), ((160743/200000),1)]
def cutGroup5 : List Cut := [⟨24,12,true,(6199/50000)⟩, ⟨25,1,true,(6199/50000)⟩, ⟨26,0,false,(575353/1000000)⟩, ⟨27,0,true,(123663/1000000)⟩, ⟨28,1,true,(62003/500000)⟩, ⟨0,3,true,(489491/1000000)⟩, ⟨29,12,true,(62003/500000)⟩, ⟨30,11,true,(123667/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123663/1000000),(575353/1000000)), ((62003/500000),(110061/250000)), ((279891/500000),(437997/500000)), ((489491/1000000),(436813/500000)), ((504191/1000000),(43801/50000)), ((97881/200000),(873093/1000000)), ((63607/200000),(42613/62500)), ((137059/500000),(613899/1000000)), ((274007/1000000),(89317/125000)), ((290047/500000),(220/251)), ((14571/20000),1), ((123667/1000000),(70011/250000)), ((62003/500000),(7747/15625)), ((161303/200000),1)]
def cutGroup6 : List Cut := [⟨1,1,false,(110061/250000)⟩, ⟨1,2,true,(279891/500000)⟩, ⟨4,2,false,(437997/500000)⟩, ⟨4,10,true,(14571/20000)⟩, ⟨5,4,true,(504191/1000000)⟩, ⟨7,11,false,(70011/250000)⟩, ⟨8,5,false,(873093/1000000)⟩, ⟨8,13,true,(161303/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123663/1000000),(575353/1000000)), ((62003/500000),(110061/250000)), ((279891/500000),(437997/500000)), ((489491/1000000),(436813/500000)), ((504191/1000000),(43801/50000)), ((97881/200000),(873093/1000000)), ((321221/1000000),(338821/500000)), ((137059/500000),(612551/1000000)), ((68627/250000),(357029/500000)), ((145607/250000),(876333/1000000)), ((14571/20000),1), ((123667/1000000),(70011/250000)), ((62003/500000),(491661/1000000)), ((161303/200000),1)]
def cutGroup7 : List Cut := [⟨20,12,false,(491661/1000000)⟩, ⟨9,7,false,(612551/1000000)⟩, ⟨31,9,false,(876333/1000000)⟩, ⟨11,8,false,(357029/500000)⟩, ⟨12,8,true,(68627/250000)⟩, ⟨13,9,true,(145607/250000)⟩, ⟨15,6,true,(321221/1000000)⟩, ⟨21,6,false,(338821/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123663/1000000),(575353/1000000)), ((62047/500000),(110061/250000)), ((279891/500000),(437953/500000)), ((489491/1000000),(873093/1000000)), ((504191/1000000),(437953/500000)), ((489491/1000000),(873093/1000000)), ((321221/1000000),(338821/500000)), ((138437/500000),(612551/1000000)), ((68627/250000),(357029/500000)), ((145607/250000),(876333/1000000)), ((14571/20000),1), ((123667/1000000),(70011/250000)), ((62047/500000),(491661/1000000)), ((161303/200000),1)]
def cutGroup8 : List Cut := [⟨16,7,true,(138437/500000)⟩, ⟨18,3,false,(873093/1000000)⟩, ⟨18,5,true,(489491/1000000)⟩, ⟨32,4,false,(437997/500000)⟩, ⟨22,2,false,(437953/500000)⟩, ⟨23,4,false,(437953/500000)⟩, ⟨24,12,true,(62047/500000)⟩, ⟨25,1,true,(62047/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨26,0,false,(575297/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state92, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  exact coordinate_bounds p hbox hs hstate92


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((76593018601/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-80957717159/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5255190169/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-43122300287/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((1235314721/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-17973969117/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13963436373/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-96409019/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5702344947/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((699221221/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1016768203/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((689851939373/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((137564306141/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 9) (W 1) := ⟨Bracket.read_sound (b := (8,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨159, false, (95951698077/250000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨148, false, (374713/500000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨389, false, (17569681571/31250000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨258, false, (828900544301/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨124, false, (873093/1000000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨89, false, (109542062953/125000000000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨56, false, (137296771641/250000000000)⟩, ⟨49, false, (103867492521/125000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨34, false, (104517287897/125000000000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (108128797041/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (30424498409/250000000000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (310148060627/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (341423996493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((341423996493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (95951698077/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((95951698077/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (12983381821/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((12983381821/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (345437817553/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((345437817553/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (510509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((510509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (374713/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((374713/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (510509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((510509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (17569681571/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((17569681571/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (137564306141/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((137564306141/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437953/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437953/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (485135822781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((485135822781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (828900544301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((828900544301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437953/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437953/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (873093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((873093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (689851939373/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((689851939373/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187953/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187953/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109542062953/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109542062953/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (219083745809/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((219083745809/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (137296771641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((137296771641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (103867492521/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((103867492521/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (374713/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((374713/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (165677822113/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((165677822113/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437953/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437953/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (104517287897/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((104517287897/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (469824045849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((469824045849/1000000000000))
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
    cap_seed hs (0,2,3) true (108128797041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((108128797041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (30424498409/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-30424498409/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (489491/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-489491/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62047/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62047/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (97783423497/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-97783423497/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (310148060627/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-310148060627/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (489491/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-489491/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (1,[478, 179]), (-1,[479, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (-1,[18, 568]), (1,[68, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [[(-1,[158, 369]), (1,[189, 356]), (-1,[589, 136]), (-1,[159, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 5 1 6 8
def clause : Clause := [[(-1,[156, 389]), (-1,[168, 359]), (1,[568, 139]), (-1,[158, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 0 5 6 9
def clause : Clause := [[(-1,[56, 189]), (-1,[569, 18]), (1,[69, 158]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(1,[356, 189]), (-1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (1,[178]), (-1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (1,7,8) 6
def clause : Clause := [[(1,[178]), (-1,[167]), (-1,[678]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,1,6,7,8⟩
def clause : Clause := [[(1,[156, 578]), (-1,[157, 568]), (-1,[158, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 0 6 5 1 8 9
def clause : Clause := [[(1,[158, 69]), (-1,[189, 56]), (-1,[589, 16]), (-1,[159, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 1 8 2 5 6 9
def clause : Clause := [[(-1,[256, 189]), (-1,[569, 128]), (1,[269, 158]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 6 7 4 5 1 8
def clause : Clause := [[(-1,[145, 678]), (1,[158, 467]), (-1,[148, 567]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.1
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have h := p.upper_area.2
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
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
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [65, 55, 45], ⟨349, true, (307697/1000000)⟩⟩, ⟨.polynomial 1, [6, 50, 46], ⟨179, false, (324509/1000000)⟩⟩, ⟨.polynomial 2, [99, 91, 96, 94, 29], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [100, 89, 98, 94, 27], ⟨28, true, (103309/1000000)⟩⟩, ⟨.polynomial 4, [98, 90, 0, 93, 31], ⟨18, true, (107463/1000000)⟩⟩, ⟨.polynomial 5, [101, 76, 99, 82, 19], ⟨29, true, (103641/1000000)⟩⟩, ⟨.polynomial 6, [85, 79, 83, 81, 21], ⟨269, true, (131171/1000000)⟩⟩, ⟨.polynomial 7, [104, 69, 99, 88, 23], ⟨38, true, (12169/125000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (12169/125000)⟩, ⟨269, true, (131171/1000000)⟩, ⟨29, true, (103641/1000000)⟩, ⟨18, true, (107463/1000000)⟩, ⟨28, true, (103309/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨179, false, (324509/1000000)⟩, ⟨349, true, (307697/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 64, 69, 68, 17], ⟨356, true, (65779/500000)⟩⟩, ⟨.polynomial 9, [75, 54, 8, 58, 14], ⟨347, true, (18153/125000)⟩⟩, ⟨.polynomial 10, [98, 72, 96, 1, 34], ⟨568, true, (133859/1000000)⟩⟩, ⟨.polynomial 11, [100, 47, 97, 51, 14], ⟨59, true, (1089/10000)⟩⟩, ⟨.polynomial 12, [99, 1, 98, 51, 31], ⟨578, true, (14019/100000)⟩⟩, ⟨.polynomial 13, [107, 60, 96, 93, 24], ⟨14, true, (73659/500000)⟩⟩, ⟨.polynomial 14, [11, 54, 97, 77, 23], ⟨15, true, (108177/1000000)⟩⟩, ⟨.polynomial 15, [64, 45, 60, 49, 13], ⟨478, true, (10661/100000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (10661/100000)⟩, ⟨15, true, (108177/1000000)⟩, ⟨14, true, (73659/500000)⟩, ⟨578, true, (14019/100000)⟩, ⟨59, true, (1089/10000)⟩, ⟨568, true, (133859/1000000)⟩, ⟨347, true, (18153/125000)⟩, ⟨356, true, (65779/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [8, 67, 102, 80, 37], ⟨358, true, (49101/500000)⟩⟩, ⟨.polynomial 17, [103, 52, 12, 6, 20], ⟨68, true, (18997/200000)⟩⟩, ⟨.polynomial 18, [99, 59, 90, 1, 30], ⟨138, true, (101033/1000000)⟩⟩, ⟨.polynomial 19, [83, 60, 0, 70, 25], ⟨358, true, (98659/1000000)⟩⟩, ⟨.polynomial 20, [14, 67, 103, 97, 40], ⟨129, true, (14059/125000)⟩⟩, ⟨.polynomial 21, [98, 51, 89, 66, 25], ⟨279, true, (130977/1000000)⟩⟩, ⟨.polynomial 22, [102, 109, 71, 117, 100, 7, 44], ⟨127, true, (3683/25000)⟩⟩, ⟨.polynomial 23, [58, 115, 80, 8, 4, 111, 41], ⟨136, true, (7331/62500)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (7331/62500)⟩, ⟨127, true, (3683/25000)⟩, ⟨279, true, (130977/1000000)⟩, ⟨129, true, (14059/125000)⟩, ⟨358, true, (98659/1000000)⟩, ⟨138, true, (101033/1000000)⟩, ⟨68, true, (18997/200000)⟩, ⟨358, true, (49101/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 16, 80, 110, 85, 6, 41], ⟨356, true, (33721/250000)⟩⟩, ⟨.polynomial 25, [1, 98, 81, 101, 84, 100, 41], ⟨169, true, (116407/1000000)⟩⟩, ⟨.polynomial 26, [12, 1, 111, 93, 116, 89, 50], ⟨146, true, (109547/1000000)⟩⟩, ⟨.polynomial 27, [75, 83, 71, 3, 74, 84, 27], ⟨346, true, (122637/1000000)⟩⟩, ⟨.polynomial 28, [69, 84, 64, 4, 68, 85, 28], ⟨356, true, (76751/500000)⟩⟩, ⟨.polynomial 29, [72, 83, 64, 90, 70, 85, 38], ⟨568, true, (84641/500000)⟩⟩, ⟨.polynomial 30, [125, 79, 104, 16, 117, 110, 37], ⟨27, true, (166833/1000000)⟩⟩, ⟨.polynomial 31, [119, 80, 70, 17, 118, 4, 38], ⟨67, true, (97619/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (97619/1000000)⟩, ⟨27, true, (166833/1000000)⟩, ⟨568, true, (84641/500000)⟩, ⟨356, true, (76751/500000)⟩, ⟨346, true, (122637/1000000)⟩, ⟨146, true, (109547/1000000)⟩, ⟨169, true, (116407/1000000)⟩, ⟨356, true, (33721/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 76, 6, 96, 88, 80, 41], ⟨468, true, (101041/1000000)⟩⟩, ⟨.polynomial 33, [19, 3, 118, 84, 123, 74, 51], ⟨146, true, (13997/125000)⟩⟩, ⟨.polynomial 34, [20, 21, 83, 120, 118, 85, 37], ⟨47, true, (112937/1000000)⟩⟩, ⟨.polynomial 35, [127, 70, 6, 30, 123, 16, 38], ⟨36, true, (131449/1000000)⟩⟩, ⟨.polynomial 36, [124, 68, 74, 31, 24, 71, 39], ⟨69, true, (141949/1000000)⟩⟩, ⟨.polynomial 37, [75, 18, 93, 78, 98, 72, 37], ⟨356, true, (34399/200000)⟩⟩, ⟨.polynomial 38, [0, 121, 126, 97, 2, 78, 62], ⟨169, true, (121087/1000000)⟩⟩, ⟨.polynomial 39, [19, 7, 125, 97, 31, 78, 63], ⟨678, true, (95017/1000000)⟩⟩]
def state4 : List Endpoint := [⟨678, true, (95017/1000000)⟩, ⟨169, true, (121087/1000000)⟩, ⟨356, true, (34399/200000)⟩, ⟨69, true, (141949/1000000)⟩, ⟨36, true, (131449/1000000)⟩, ⟨47, true, (112937/1000000)⟩, ⟨146, true, (13997/125000)⟩, ⟨468, true, (101041/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨678, true, (95017/1000000)⟩, ⟨169, true, (121087/1000000)⟩, ⟨356, true, (34399/200000)⟩, ⟨69, true, (141949/1000000)⟩, ⟨36, true, (131449/1000000)⟩, ⟨47, true, (112937/1000000)⟩, ⟨146, true, (13997/125000)⟩, ⟨468, true, (101041/1000000)⟩, ⟨67, true, (97619/1000000)⟩, ⟨27, true, (166833/1000000)⟩, ⟨568, true, (84641/500000)⟩, ⟨346, true, (122637/1000000)⟩, ⟨136, true, (7331/62500)⟩, ⟨127, true, (3683/25000)⟩, ⟨279, true, (130977/1000000)⟩, ⟨129, true, (14059/125000)⟩, ⟨358, true, (98659/1000000)⟩, ⟨138, true, (101033/1000000)⟩, ⟨478, true, (10661/100000)⟩, ⟨15, true, (108177/1000000)⟩, ⟨14, true, (73659/500000)⟩, ⟨578, true, (14019/100000)⟩, ⟨347, true, (18153/125000)⟩, ⟨38, true, (12169/125000)⟩, ⟨269, true, (131171/1000000)⟩, ⟨18, true, (107463/1000000)⟩, ⟨28, true, (103309/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨159, false, (95951698077/250000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨148, false, (374713/500000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨389, false, (17569681571/31250000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨258, false, (828900544301/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨124, false, (873093/1000000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨56, false, (137296771641/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨34, false, (104517287897/125000000000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (108128797041/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 32, 33, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 78, 79, 80, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 96, 97, 98, 103, 104, 106, 107, 109, 110, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124, 126, 127, 130, 132, 133, 134, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 56, 67, 81, 15, 66, 41], ⟨167, true, (2923/31250)⟩⟩, ⟨.polynomial 41, [80, 0, 73, 76, 79, 62, 39], ⟨467, true, (47423/500000)⟩⟩, ⟨.polynomial 42, [97, 60, 21, 76, 29, 12, 40], ⟨68, true, (105671/1000000)⟩⟩, ⟨.polynomial 43, [19, 6, 95, 76, 26, 63, 52], ⟨689, true, (120683/1000000)⟩⟩, ⟨.polynomial 44, [80, 59, 21, 63, 20, 61, 35], ⟨379, true, (100023/1000000)⟩⟩, ⟨.polynomial 45, [14, 98, 88], ⟨25, true, (352833/1000000)⟩⟩, ⟨.polynomial 46, [11, 99, 77], ⟨45, true, (298937/1000000)⟩⟩, ⟨.polynomial 47, [101, 4, 14], ⟨48, true, (4683/15625)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (4683/15625)⟩, ⟨45, true, (298937/1000000)⟩, ⟨25, true, (352833/1000000)⟩, ⟨379, true, (100023/1000000)⟩, ⟨689, true, (120683/1000000)⟩, ⟨68, true, (105671/1000000)⟩, ⟨467, true, (47423/500000)⟩, ⟨167, true, (2923/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [101, 16, 69], ⟨56, true, (283619/1000000)⟩⟩, ⟨.polynomial 49, [17, 6, 9], ⟨78, true, (298307/1000000)⟩⟩, ⟨.polynomial 50, [99, 94, 12], ⟨235, true, (71599/200000)⟩⟩, ⟨.polynomial 51, [94, 24, 75], ⟨125, true, (8333/25000)⟩⟩, ⟨.polynomial 52, [95, 26, 71], ⟨259, true, (316977/1000000)⟩⟩, ⟨.polynomial 53, [93, 37, 9], ⟨289, true, (172427/500000)⟩⟩, ⟨.polynomial 54, [36, 9, 79], ⟨349, true, (338247/1000000)⟩⟩, ⟨.polynomial 55, [27, 90, 14], ⟨137, true, (37979/125000)⟩⟩]
def state6 : List Endpoint := [⟨137, true, (37979/125000)⟩, ⟨349, true, (338247/1000000)⟩, ⟨289, true, (172427/500000)⟩, ⟨259, true, (316977/1000000)⟩, ⟨125, true, (8333/25000)⟩, ⟨235, true, (71599/200000)⟩, ⟨78, true, (298307/1000000)⟩, ⟨56, true, (283619/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [22, 23, 74], ⟨148, true, (306017/1000000)⟩⟩, ⟨.polynomial 57, [15, 82, 73], ⟨469, true, (140423/500000)⟩⟩, ⟨.polynomial 58, [36, 83, 73], ⟨489, true, (29261/100000)⟩⟩, ⟨.polynomial 59, [83, 80, 18], ⟨156, true, (17471/62500)⟩⟩, ⟨.polynomial 60, [51, 30, 78], ⟨156, false, (113731/200000)⟩⟩, ⟨.polynomial 61, [42, 80, 76], ⟨589, true, (32619/100000)⟩⟩, ⟨.polynomial 62, [21, 80, 22], ⟨178, true, (281553/1000000)⟩⟩, ⟨.polynomial 63, [81, 24, 19], ⟨189, true, (33477/100000)⟩⟩]
def state7 : List Endpoint := [⟨189, true, (33477/100000)⟩, ⟨178, true, (281553/1000000)⟩, ⟨589, true, (32619/100000)⟩, ⟨156, false, (113731/200000)⟩, ⟨156, true, (17471/62500)⟩, ⟨489, true, (29261/100000)⟩, ⟨469, true, (140423/500000)⟩, ⟨148, true, (306017/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [6, 57], ⟨146, true, (28139/200000)⟩⟩, ⟨.polynomial 65, [14, 68], ⟨234, true, (116583/1000000)⟩⟩, ⟨.polynomial 66, [0], ⟨123, true, (116583/1000000)⟩⟩, ⟨.polynomial 67, [46], ⟨13, true, (108177/1000000)⟩⟩, ⟨.polynomial 68, [100], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 69, [105], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 116, 124, 126, 53, 118, 107], ⟨368, true, (46793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [83, 114, 124, 40, 57, 76], ⟨78, false, (313091/500000)⟩⟩]
def state8 : List Endpoint := [⟨78, false, (313091/500000)⟩, ⟨368, true, (46793/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (108177/1000000)⟩, ⟨123, true, (116583/1000000)⟩, ⟨234, true, (116583/1000000)⟩, ⟨146, true, (28139/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [84, 115, 125, 41, 86, 76], ⟨237, false, (303723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [85, 116, 126, 42, 56, 121, 49], ⟨378, true, (47477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [86, 117, 127, 43, 59, 116, 65], ⟨178, false, (283051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [85, 46, 129, 39, 126, 19, 103], ⟨167, true, (116449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [84, 109, 39, 40, 28, 113, 17], ⟨468, true, (3697/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [85, 110, 40, 41, 129, 53, 15], ⟨568, true, (126/625)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 111, 41, 42, 28, 4, 93], ⟨678, true, (116383/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [85, 100, 47, 132, 134, 41], ⟨357, true, (18331/125000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (18331/125000)⟩, ⟨678, true, (116383/1000000)⟩, ⟨568, true, (126/625)⟩, ⟨468, true, (3697/25000)⟩, ⟨167, true, (116449/1000000)⟩, ⟨178, false, (283051/500000)⟩, ⟨378, true, (47477/500000)⟩, ⟨237, false, (303723/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨357, true, (18331/125000)⟩, ⟨678, true, (116383/1000000)⟩, ⟨568, true, (126/625)⟩, ⟨468, true, (3697/25000)⟩, ⟨167, true, (116449/1000000)⟩, ⟨178, false, (283051/500000)⟩, ⟨237, false, (303723/500000)⟩, ⟨78, false, (313091/500000)⟩, ⟨368, true, (46793/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (108177/1000000)⟩, ⟨123, true, (116583/1000000)⟩, ⟨146, true, (28139/200000)⟩, ⟨189, true, (33477/100000)⟩, ⟨178, true, (281553/1000000)⟩, ⟨589, true, (32619/100000)⟩, ⟨156, false, (113731/200000)⟩, ⟨156, true, (17471/62500)⟩, ⟨489, true, (29261/100000)⟩, ⟨469, true, (140423/500000)⟩, ⟨148, true, (306017/1000000)⟩, ⟨137, true, (37979/125000)⟩, ⟨349, true, (338247/1000000)⟩, ⟨289, true, (172427/500000)⟩, ⟨259, true, (316977/1000000)⟩, ⟨125, true, (8333/25000)⟩, ⟨235, true, (71599/200000)⟩, ⟨78, true, (298307/1000000)⟩, ⟨56, true, (283619/1000000)⟩, ⟨48, true, (4683/15625)⟩, ⟨45, true, (298937/1000000)⟩, ⟨25, true, (352833/1000000)⟩, ⟨379, true, (100023/1000000)⟩, ⟨689, true, (120683/1000000)⟩, ⟨68, true, (105671/1000000)⟩, ⟨467, true, (47423/500000)⟩, ⟨356, true, (34399/200000)⟩, ⟨67, true, (97619/1000000)⟩, ⟨136, true, (7331/62500)⟩, ⟨358, true, (98659/1000000)⟩, ⟨138, true, (101033/1000000)⟩, ⟨15, true, (108177/1000000)⟩, ⟨14, true, (73659/500000)⟩, ⟨38, true, (12169/125000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨159, false, (95951698077/250000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨148, false, (374713/500000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨389, false, (17569681571/31250000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨258, false, (828900544301/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨124, false, (873093/1000000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨56, false, (137296771641/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 48, 52, 56, 57, 59, 60, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 132, 133, 134, 135, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [63, 75, 38, 101, 44, 40, 8], ⟨378, true, (761/8000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [64, 76, 39, 102, 31, 83, 4], ⟨478, true, (68649/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [65, 77, 40, 103, 102, 4], ⟨578, true, (151661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 5, 38, 32, 102, 79, 17], ⟨169, true, (85623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 1, 32, 105, 103, 80, 18], ⟨179, true, (118657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [12, 6, 40, 43, 36, 88, 87], ⟨456, true, (5251/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 0, 100, 102, 110, 49, 48], ⟨16, true, (3199/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [67, 1, 101, 103, 104, 33], ⟨126, true, (27731/250000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (27731/250000)⟩, ⟨16, true, (3199/31250)⟩, ⟨456, true, (5251/40000)⟩, ⟨179, true, (118657/1000000)⟩, ⟨169, true, (85623/500000)⟩, ⟨578, true, (151661/1000000)⟩, ⟨478, true, (68649/500000)⟩, ⟨378, true, (761/8000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 2, 102, 104, 103, 33], ⟨269, true, (136291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 22, 1, 105, 107, 96, 50], ⟨368, true, (18771/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [65, 88, 32, 10, 115, 42, 114], ⟨27, true, (18313/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [65, 7, 96, 50, 99, 34], ⟨346, true, (24773/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [66, 8, 97, 51, 99, 33, 31], ⟨468, true, (155841/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [67, 9, 98, 52, 53, 90, 29], ⟨568, true, (54489/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [68, 10, 99, 53, 13, 29, 84], ⟨678, true, (119023/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 93, 95, 98, 117, 44, 8], ⟨67, true, (129431/1000000)⟩⟩]
def state11 : List Endpoint := [⟨67, true, (129431/1000000)⟩, ⟨678, true, (119023/1000000)⟩, ⟨568, true, (54489/250000)⟩, ⟨468, true, (155841/1000000)⟩, ⟨346, true, (24773/200000)⟩, ⟨27, true, (18313/100000)⟩, ⟨368, true, (18771/200000)⟩, ⟨269, true, (136291/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 4,9, true⟩, [67, 88, 3, 29, 66, 65], ⟨469, false, (113527/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 88, 96, 53, 60, 10, 116], ⟨17, true, (51717/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [67, 88, 97, 16, 113, 42], ⟨279, true, (139841/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [36, 23, 94, 97, 108, 107, 7], ⟨347, true, (183707/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [68, 92, 6, 38, 123, 31, 64], ⟨36, true, (166969/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [69, 93, 7, 39, 63, 83], ⟨56, false, (104003/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [70, 94, 8, 40, 49, 34, 120], ⟨236, true, (32211/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [71, 95, 9, 41, 32, 33, 110], ⟨346, false, (80143/200000)⟩⟩]
def state12 : List Endpoint := [⟨346, false, (80143/200000)⟩, ⟨236, true, (32211/250000)⟩, ⟨56, false, (104003/200000)⟩, ⟨36, true, (166969/1000000)⟩, ⟨347, true, (183707/1000000)⟩, ⟨279, true, (139841/1000000)⟩, ⟨17, true, (51717/500000)⟩, ⟨469, false, (113527/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨346, false, (80143/200000)⟩, ⟨236, true, (32211/250000)⟩, ⟨56, false, (104003/200000)⟩, ⟨36, true, (166969/1000000)⟩, ⟨347, true, (183707/1000000)⟩, ⟨279, true, (139841/1000000)⟩, ⟨17, true, (51717/500000)⟩, ⟨67, true, (129431/1000000)⟩, ⟨678, true, (119023/1000000)⟩, ⟨568, true, (54489/250000)⟩, ⟨468, true, (155841/1000000)⟩, ⟨27, true, (18313/100000)⟩, ⟨368, true, (18771/200000)⟩, ⟨269, true, (136291/1000000)⟩, ⟨16, true, (3199/31250)⟩, ⟨179, true, (118657/1000000)⟩, ⟨169, true, (85623/500000)⟩, ⟨578, true, (151661/1000000)⟩, ⟨357, true, (18331/125000)⟩, ⟨167, true, (116449/1000000)⟩, ⟨178, false, (283051/500000)⟩, ⟨237, false, (303723/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (108177/1000000)⟩, ⟨146, true, (28139/200000)⟩, ⟨589, true, (32619/100000)⟩, ⟨156, true, (17471/62500)⟩, ⟨489, true, (29261/100000)⟩, ⟨469, true, (140423/500000)⟩, ⟨379, true, (100023/1000000)⟩, ⟨689, true, (120683/1000000)⟩, ⟨356, true, (34399/200000)⟩, ⟨136, true, (7331/62500)⟩, ⟨358, true, (98659/1000000)⟩, ⟨15, true, (108177/1000000)⟩, ⟨38, true, (12169/125000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨159, false, (95951698077/250000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨389, false, (17569681571/31250000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨258, false, (828900544301/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 24, 28, 29, 30, 33, 34, 35, 37, 40, 42, 43, 44, 57, 58, 61, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 4,9, true⟩, [40, 61, 9, 27, 70, 42, 41], ⟨469, false, (555833/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [41, 62, 10, 28, 41], ⟨156, false, (519981/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, true⟩, [42, 63, 11, 29, 41, 40], ⟨569, false, (32999/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [43, 64, 12, 30, 29, 40], ⟨689, false, (344143/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [1, 64, 66, 68, 75, 14, 32], ⟨478, true, (34807/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 64, 67, 22, 37, 17, 79], ⟨367, true, (831/8000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [26, 14, 67, 25, 79, 78, 77], ⟨456, true, (66053/500000)⟩⟩, ⟨.polynomial 70, [18, 97, 89], ⟨25, true, (36913/100000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (36913/100000)⟩, ⟨456, true, (66053/500000)⟩, ⟨367, true, (831/8000)⟩, ⟨478, true, (34807/250000)⟩, ⟨689, false, (344143/1000000)⟩, ⟨569, false, (32999/62500)⟩, ⟨156, false, (519981/1000000)⟩, ⟨469, false, (555833/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [11, 15, 2], ⟨37, true, (16011/40000)⟩⟩, ⟨.polynomial 72, [99, 16, 73], ⟨56, true, (315431/1000000)⟩⟩, ⟨.polynomial 73, [11, 93, 42], ⟨235, true, (393839/1000000)⟩⟩, ⟨.polynomial 74, [12, 91, 5], ⟨237, true, (325719/1000000)⟩⟩, ⟨.polynomial 75, [13, 25, 86], ⟨239, true, (71627/200000)⟩⟩, ⟨.polynomial 76, [98, 96, 6], ⟨245, true, (159053/500000)⟩⟩, ⟨.polynomial 77, [96, 19, 76], ⟨259, true, (325841/1000000)⟩⟩, ⟨.polynomial 78, [94, 28, 46], ⟨289, true, (174987/500000)⟩⟩]
def state14 : List Endpoint := [⟨289, true, (174987/500000)⟩, ⟨259, true, (325841/1000000)⟩, ⟨245, true, (159053/500000)⟩, ⟨239, true, (71627/200000)⟩, ⟨237, true, (325719/1000000)⟩, ⟨235, true, (393839/1000000)⟩, ⟨56, true, (315431/1000000)⟩, ⟨37, true, (16011/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [20, 46, 84], ⟨349, true, (37673/100000)⟩⟩, ⟨.polynomial 79, [35, 47, 79], ⟨359, true, (339671/1000000)⟩⟩, ⟨.polynomial 80, [51, 12, 37], ⟨137, true, (16881/50000)⟩⟩, ⟨.polynomial 81, [52, 93, 35], ⟨139, true, (190771/500000)⟩⟩, ⟨.polynomial 82, [45, 30, 81], ⟨148, true, (12173/31250)⟩⟩, ⟨.polynomial 1, [90, 89, 36], ⟨149, true, (304657/1000000)⟩⟩, ⟨.polynomial 83, [17, 90, 81], ⟨489, true, (81307/250000)⟩⟩, ⟨.polynomial 84, [90, 87, 42], ⟨156, true, (302449/1000000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (302449/1000000)⟩, ⟨489, true, (81307/250000)⟩, ⟨149, true, (304657/1000000)⟩, ⟨148, true, (12173/31250)⟩, ⟨139, true, (190771/500000)⟩, ⟨137, true, (16881/50000)⟩, ⟨359, true, (339671/1000000)⟩, ⟨349, true, (37673/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [41, 86, 83], ⟨589, true, (337661/1000000)⟩⟩, ⟨.polynomial 86, [44, 86, 33], ⟨178, true, (41059/125000)⟩⟩, ⟨.polynomial 87, [87, 42, 57], ⟨189, true, (384929/1000000)⟩⟩, ⟨.polynomial 3, [121, 116, 19, 63, 82], ⟨28, true, (14339/125000)⟩⟩, ⟨.polynomial 4, [121, 117, 0, 63, 85], ⟨18, true, (111523/1000000)⟩⟩, ⟨.polynomial 88, [123, 104, 53, 18, 84], ⟨123, true, (61163/500000)⟩⟩, ⟨.polynomial 7, [124, 64, 122, 117, 81], ⟨38, true, (24513/250000)⟩⟩, ⟨.polynomial 89, [118, 14, 18, 107, 75], ⟨234, true, (30389/250000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (30389/250000)⟩, ⟨38, true, (24513/250000)⟩, ⟨123, true, (61163/500000)⟩, ⟨18, true, (111523/1000000)⟩, ⟨28, true, (14339/125000)⟩, ⟨189, true, (384929/1000000)⟩, ⟨178, true, (41059/125000)⟩, ⟨589, true, (337661/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [2, 66, 119, 107, 83], ⟨138, true, (101901/1000000)⟩⟩, ⟨.polynomial 91, [111, 0, 109, 108, 56], ⟨358, true, (21411/200000)⟩⟩, ⟨.polynomial 92, [110, 108, 17, 46, 34], ⟨389, true, (109821/1000000)⟩⟩, ⟨.polynomial 93, [3, 106, 21, 111, 57], ⟨248, true, (66811/500000)⟩⟩, ⟨.polynomial 94, [111, 100, 68, 103, 34], ⟨357, true, (30977/200000)⟩⟩, ⟨.polynomial 95, [104, 46, 103, 101, 35], ⟨578, true, (32621/200000)⟩⟩, ⟨.polynomial 13, [131, 16, 126, 124, 85], ⟨14, true, (152237/1000000)⟩⟩, ⟨.polynomial 96, [10, 104, 127, 105, 76], ⟨15, true, (10857/100000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (10857/100000)⟩, ⟨14, true, (152237/1000000)⟩, ⟨578, true, (32621/200000)⟩, ⟨357, true, (30977/200000)⟩, ⟨248, true, (66811/500000)⟩, ⟨389, true, (109821/1000000)⟩, ⟨358, true, (21411/200000)⟩, ⟨138, true, (101901/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 17, [129, 101, 11, 49, 80], ⟨68, true, (53463/500000)⟩⟩, ⟨.polynomial 18, [128, 107, 122, 7, 89], ⟨138, true, (51561/500000)⟩⟩, ⟨.polynomial 21, [126, 101, 26, 110, 83], ⟨279, true, (140531/1000000)⟩⟩, ⟨.polynomial 23, [104, 135, 55, 3, 1, 33, 95], ⟨136, true, (24479/200000)⟩⟩, ⟨.polynomial 97, [17, 34, 19, 58, 109, 3, 84], ⟨69, true, (24961/125000)⟩⟩, ⟨.polynomial 98, [59, 11, 106, 137, 16, 77, 91], ⟨68, true, (1689/15625)⟩⟩, ⟨.polynomial 27, [25, 120, 23, 2, 24, 58, 83], ⟨346, true, (9477/62500)⟩⟩, ⟨.polynomial 30, [39, 116, 129, 8, 137, 133, 90], ⟨27, true, (184149/1000000)⟩⟩]
def state18 : List Endpoint := [⟨27, true, (184149/1000000)⟩, ⟨346, true, (9477/62500)⟩, ⟨68, true, (1689/15625)⟩, ⟨69, true, (24961/125000)⟩, ⟨136, true, (24479/200000)⟩, ⟨279, true, (140531/1000000)⟩, ⟨138, true, (51561/500000)⟩, ⟨68, true, (53463/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨27, true, (184149/1000000)⟩, ⟨346, true, (9477/62500)⟩, ⟨68, true, (1689/15625)⟩, ⟨69, true, (24961/125000)⟩, ⟨136, true, (24479/200000)⟩, ⟨279, true, (140531/1000000)⟩, ⟨138, true, (51561/500000)⟩, ⟨15, true, (10857/100000)⟩, ⟨14, true, (152237/1000000)⟩, ⟨578, true, (32621/200000)⟩, ⟨357, true, (30977/200000)⟩, ⟨248, true, (66811/500000)⟩, ⟨389, true, (109821/1000000)⟩, ⟨358, true, (21411/200000)⟩, ⟨38, true, (24513/250000)⟩, ⟨18, true, (111523/1000000)⟩, ⟨28, true, (14339/125000)⟩, ⟨189, true, (384929/1000000)⟩, ⟨178, true, (41059/125000)⟩, ⟨156, true, (302449/1000000)⟩, ⟨489, true, (81307/250000)⟩, ⟨148, true, (12173/31250)⟩, ⟨139, true, (190771/500000)⟩, ⟨137, true, (16881/50000)⟩, ⟨359, true, (339671/1000000)⟩, ⟨259, true, (325841/1000000)⟩, ⟨245, true, (159053/500000)⟩, ⟨237, true, (325719/1000000)⟩, ⟨235, true, (393839/1000000)⟩, ⟨56, true, (315431/1000000)⟩, ⟨37, true, (16011/40000)⟩, ⟨25, true, (36913/100000)⟩, ⟨367, true, (831/8000)⟩, ⟨689, false, (344143/1000000)⟩, ⟨156, false, (519981/1000000)⟩, ⟨469, false, (555833/1000000)⟩, ⟨56, false, (104003/200000)⟩, ⟨36, true, (166969/1000000)⟩, ⟨17, true, (51717/500000)⟩, ⟨67, true, (129431/1000000)⟩, ⟨678, true, (119023/1000000)⟩, ⟨568, true, (54489/250000)⟩, ⟨468, true, (155841/1000000)⟩, ⟨368, true, (18771/200000)⟩, ⟨179, true, (118657/1000000)⟩, ⟨167, true, (116449/1000000)⟩, ⟨237, false, (303723/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (108177/1000000)⟩, ⟨469, true, (140423/500000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 33, 34, 36, 37, 38, 39, 40, 42, 44, 46, 47, 50, 51, 54, 55, 56, 57, 58, 60, 63, 67, 69, 70, 71, 72, 77, 85, 86, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 99, [104, 78, 28, 38, 31, 23, 66], ⟨127, true, (24833/125000)⟩⟩, ⟨.polynomial 100, [94, 18, 75, 92, 26, 73, 54], ⟨269, true, (29043/200000)⟩⟩, ⟨.polynomial 37, [76, 8, 87, 79, 26, 74, 53], ⟨356, true, (90509/500000)⟩⟩, ⟨.polynomial 38, [0, 101, 32, 25, 40, 79, 69], ⟨169, true, (43587/250000)⟩⟩, ⟨.polynomial 41, [93, 49, 88, 36, 92, 79, 62], ⟨467, true, (101557/1000000)⟩⟩, ⟨.polynomial 101, [109, 46, 33, 7, 36, 48, 71], ⟨268, true, (55649/500000)⟩⟩, ⟨.polynomial 42, [108, 78, 13, 49, 55, 47, 64], ⟨68, true, (112237/1000000)⟩⟩, ⟨.polynomial 43, [20, 10, 106, 92, 21, 81, 73], ⟨689, true, (32331/250000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (32331/250000)⟩, ⟨68, true, (112237/1000000)⟩, ⟨268, true, (55649/500000)⟩, ⟨467, true, (101557/1000000)⟩, ⟨169, true, (43587/250000)⟩, ⟨356, true, (90509/500000)⟩, ⟨269, true, (29043/200000)⟩, ⟨127, true, (24833/125000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 102, [95, 6, 19, 93, 105, 58, 41], ⟨234, true, (75623/500000)⟩⟩, ⟨.polynomial 44, [95, 79, 15, 82, 22, 53, 62], ⟨379, true, (52251/500000)⟩⟩, ⟨.polynomial 45, [10, 110, 102], ⟨25, true, (370149/1000000)⟩⟩, ⟨.polynomial 47, [112, 4, 53], ⟨48, true, (180539/500000)⟩⟩, ⟨.polynomial 49, [51, 5, 52], ⟨78, true, (360691/1000000)⟩⟩, ⟨.polynomial 103, [108, 103, 8], ⟨247, true, (287557/1000000)⟩⟩, ⟨.polynomial 53, [8, 12, 6], ⟨289, true, (385837/1000000)⟩⟩, ⟨.polynomial 57, [10, 94, 86], ⟨469, true, (287557/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (287557/1000000)⟩, ⟨289, true, (385837/1000000)⟩, ⟨247, true, (287557/1000000)⟩, ⟨78, true, (360691/1000000)⟩, ⟨48, true, (180539/500000)⟩, ⟨25, true, (370149/1000000)⟩, ⟨379, true, (52251/500000)⟩, ⟨234, true, (75623/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [25, 89, 86], ⟨589, true, (69821/200000)⟩⟩, ⟨.polynomial 63, [89, 13, 9], ⟨189, true, (6198/15625)⟩⟩, ⟨.polynomial 64, [2, 73], ⟨146, true, (144057/1000000)⟩⟩, ⟨.polynomial 104, [93, 55], ⟨59, true, (137177/1000000)⟩⟩, ⟨.polynomial 66, [11], ⟨123, true, (75623/500000)⟩⟩, ⟨.polynomial 67, [28], ⟨13, true, (10857/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [90, 114, 122, 22, 91, 83], ⟨247, false, (596961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [91, 115, 123, 23, 37, 120, 36], ⟨378, true, (97431/1000000)⟩⟩]
def state21 : List Endpoint := [⟨378, true, (97431/1000000)⟩, ⟨247, false, (596961/1000000)⟩, ⟨13, true, (10857/100000)⟩, ⟨123, true, (75623/500000)⟩, ⟨59, true, (137177/1000000)⟩, ⟨146, true, (144057/1000000)⟩, ⟨189, true, (6198/15625)⟩, ⟨589, true, (69821/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [90, 34, 124, 54, 38, 87], ⟨78, false, (308959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [91, 35, 125, 55, 40, 31, 78], ⟨178, false, (565109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [91, 111, 29, 63, 14, 113, 46], ⟨468, true, (169903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [92, 112, 30, 64, 126, 40, 10], ⟨568, true, (27717/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [93, 113, 31, 65, 15, 4, 98], ⟨678, true, (3103/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [93, 2, 22, 130, 67, 109, 47], ⟨167, true, (62293/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 105, 69, 130, 18, 112, 3], ⟨478, true, (19337/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 106, 70, 131, 130, 3], ⟨578, true, (163771/1000000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (163771/1000000)⟩, ⟨478, true, (19337/125000)⟩, ⟨167, true, (62293/500000)⟩, ⟨678, true, (3103/25000)⟩, ⟨568, true, (27717/125000)⟩, ⟨468, true, (169903/1000000)⟩, ⟨178, false, (565109/1000000)⟩, ⟨78, false, (308959/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨578, true, (163771/1000000)⟩, ⟨478, true, (19337/125000)⟩, ⟨167, true, (62293/500000)⟩, ⟨678, true, (3103/25000)⟩, ⟨568, true, (27717/125000)⟩, ⟨178, false, (565109/1000000)⟩, ⟨78, false, (308959/500000)⟩, ⟨247, false, (596961/1000000)⟩, ⟨13, true, (10857/100000)⟩, ⟨123, true, (75623/500000)⟩, ⟨59, true, (137177/1000000)⟩, ⟨146, true, (144057/1000000)⟩, ⟨189, true, (6198/15625)⟩, ⟨589, true, (69821/200000)⟩, ⟨469, true, (287557/1000000)⟩, ⟨289, true, (385837/1000000)⟩, ⟨247, true, (287557/1000000)⟩, ⟨78, true, (360691/1000000)⟩, ⟨25, true, (370149/1000000)⟩, ⟨379, true, (52251/500000)⟩, ⟨234, true, (75623/500000)⟩, ⟨689, true, (32331/250000)⟩, ⟨68, true, (112237/1000000)⟩, ⟨268, true, (55649/500000)⟩, ⟨467, true, (101557/1000000)⟩, ⟨356, true, (90509/500000)⟩, ⟨127, true, (24833/125000)⟩, ⟨346, true, (9477/62500)⟩, ⟨69, true, (24961/125000)⟩, ⟨136, true, (24479/200000)⟩, ⟨279, true, (140531/1000000)⟩, ⟨15, true, (10857/100000)⟩, ⟨14, true, (152237/1000000)⟩, ⟨389, true, (109821/1000000)⟩, ⟨358, true, (21411/200000)⟩, ⟨38, true, (24513/250000)⟩, ⟨28, true, (14339/125000)⟩, ⟨178, true, (41059/125000)⟩, ⟨156, true, (302449/1000000)⟩, ⟨489, true, (81307/250000)⟩, ⟨148, true, (12173/31250)⟩, ⟨245, true, (159053/500000)⟩, ⟨237, true, (325719/1000000)⟩, ⟨56, true, (315431/1000000)⟩, ⟨367, true, (831/8000)⟩, ⟨156, false, (519981/1000000)⟩, ⟨469, false, (555833/1000000)⟩, ⟨17, true, (51717/500000)⟩, ⟨67, true, (129431/1000000)⟩, ⟨237, false, (303723/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 31, 33, 35, 36, 37, 39, 40, 44, 45, 46, 48, 50, 51, 52, 53, 58, 59, 61, 64, 66, 67, 70, 71, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 4, 22, 43, 97, 77, 12], ⟨169, true, (3161/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [65, 1, 18, 100, 32, 79], ⟨157, true, (93939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 2, 19, 101, 99, 79, 14], ⟨179, true, (62613/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [9, 6, 25, 51, 106, 45, 99], ⟨236, true, (13527/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [53, 48, 93, 0, 45, 92, 87], ⟨456, true, (68127/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 0, 97, 99, 101, 91, 39], ⟨368, true, (47447/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [13, 30, 95, 100, 108, 38, 53], ⟨16, true, (103853/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 86, 37, 23, 103, 93, 40], ⟨378, true, (49261/500000)⟩⟩]
def state23 : List Endpoint := [⟨378, true, (49261/500000)⟩, ⟨16, true, (103853/1000000)⟩, ⟨368, true, (47447/500000)⟩, ⟨456, true, (68127/500000)⟩, ⟨236, true, (13527/100000)⟩, ⟨179, true, (62613/500000)⟩, ⟨157, true, (93939/1000000)⟩, ⟨169, true, (3161/15625)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [66, 7, 92, 37, 94, 48, 47], ⟨468, true, (87209/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [67, 8, 93, 38, 43, 87, 22], ⟨568, true, (229487/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [68, 9, 94, 39, 2, 47, 81], ⟨678, true, (63231/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 9, 91, 94, 111, 54, 4], ⟨67, true, (135497/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [58, 84, 91, 36, 44, 5, 109], ⟨17, true, (104727/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [68, 84, 92, 14, 106, 28], ⟨279, true, (72679/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [59, 16, 90, 12, 102, 101, 41], ⟨347, true, (194421/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [60, 17, 91, 13, 100, 40], ⟨357, true, (78413/500000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (78413/500000)⟩, ⟨347, true, (194421/1000000)⟩, ⟨279, true, (72679/500000)⟩, ⟨17, true, (104727/1000000)⟩, ⟨67, true, (135497/1000000)⟩, ⟨678, true, (63231/500000)⟩, ⟨568, true, (229487/1000000)⟩, ⟨468, true, (87209/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [61, 18, 92, 14, 98, 56, 7], ⟨478, true, (32149/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [62, 19, 93, 15, 95, 7], ⟨578, true, (82791/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [72, 91, 8, 56, 119, 26, 53], ⟨36, true, (20957/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [73, 92, 9, 57, 50, 83], ⟨56, false, (101249/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [74, 93, 10, 58, 70, 71, 106], ⟨346, false, (378269/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 4,9, true⟩, [75, 94, 11, 59, 102, 77, 76], ⟨469, false, (55333/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [76, 95, 12, 60, 76], ⟨156, false, (10169/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [77, 96, 13, 61, 36, 75], ⟨689, false, (40319/125000)⟩⟩]
def state25 : List Endpoint := [⟨689, false, (40319/125000)⟩, ⟨156, false, (10169/20000)⟩, ⟨469, false, (55333/100000)⟩, ⟨346, false, (378269/1000000)⟩, ⟨56, false, (101249/200000)⟩, ⟨36, true, (20957/125000)⟩, ⟨578, true, (82791/500000)⟩, ⟨478, true, (32149/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨689, false, (40319/125000)⟩, ⟨156, false, (10169/20000)⟩, ⟨469, false, (55333/100000)⟩, ⟨346, false, (378269/1000000)⟩, ⟨56, false, (101249/200000)⟩, ⟨36, true, (20957/125000)⟩, ⟨578, true, (82791/500000)⟩, ⟨478, true, (32149/200000)⟩, ⟨357, true, (78413/500000)⟩, ⟨347, true, (194421/1000000)⟩, ⟨279, true, (72679/500000)⟩, ⟨17, true, (104727/1000000)⟩, ⟨67, true, (135497/1000000)⟩, ⟨678, true, (63231/500000)⟩, ⟨568, true, (229487/1000000)⟩, ⟨468, true, (87209/500000)⟩, ⟨16, true, (103853/1000000)⟩, ⟨368, true, (47447/500000)⟩, ⟨179, true, (62613/500000)⟩, ⟨157, true, (93939/1000000)⟩, ⟨169, true, (3161/15625)⟩, ⟨167, true, (62293/500000)⟩, ⟨178, false, (565109/1000000)⟩, ⟨123, true, (75623/500000)⟩, ⟨59, true, (137177/1000000)⟩, ⟨146, true, (144057/1000000)⟩, ⟨469, true, (287557/1000000)⟩, ⟨25, true, (370149/1000000)⟩, ⟨379, true, (52251/500000)⟩, ⟨234, true, (75623/500000)⟩, ⟨689, true, (32331/250000)⟩, ⟨68, true, (112237/1000000)⟩, ⟨268, true, (55649/500000)⟩, ⟨356, true, (90509/500000)⟩, ⟨127, true, (24833/125000)⟩, ⟨69, true, (24961/125000)⟩, ⟨15, true, (10857/100000)⟩, ⟨358, true, (21411/200000)⟩, ⟨38, true, (24513/250000)⟩, ⟨28, true, (14339/125000)⟩, ⟨178, true, (41059/125000)⟩, ⟨237, true, (325719/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 42, 43, 44, 45, 46, 47, 49, 50, 52, 55, 58, 59, 60, 61, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [46, 40, 6, 19, 27, 94, 39], ⟨27, true, (51253/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 64, 67, 7, 34, 18, 77], ⟨367, true, (21049/200000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [24, 15, 67, 23, 25, 43, 90], ⟨236, true, (144333/1000000)⟩⟩, ⟨.polynomial 70, [2, 94, 86], ⟨25, true, (97753/250000)⟩⟩, ⟨.polynomial 105, [9, 39, 80], ⟨39, true, (57543/125000)⟩⟩, ⟨.polynomial 72, [96, 17, 73], ⟨56, true, (321497/1000000)⟩⟩, ⟨.polynomial 73, [3, 90, 39], ⟨235, true, (418351/1000000)⟩⟩, ⟨.polynomial 74, [4, 88, 5], ⟨237, true, (171289/500000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (171289/500000)⟩, ⟨235, true, (418351/1000000)⟩, ⟨56, true, (321497/1000000)⟩, ⟨39, true, (57543/125000)⟩, ⟨25, true, (97753/250000)⟩, ⟨236, true, (144333/1000000)⟩, ⟨367, true, (21049/200000)⟩, ⟨27, true, (51253/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 106, [91, 42, 27], ⟨125, true, (385603/1000000)⟩⟩, ⟨.polynomial 107, [93, 41, 23], ⟨258, true, (86757/200000)⟩⟩, ⟨.polynomial 77, [93, 20, 76], ⟨259, true, (165679/500000)⟩⟩, ⟨.polynomial 0, [20, 39, 82], ⟨349, true, (391923/1000000)⟩⟩, ⟨.polynomial 79, [20, 40, 78], ⟨359, true, (44291/125000)⟩⟩, ⟨.polynomial 108, [88, 85, 32], ⟨145, true, (279939/1000000)⟩⟩, ⟨.polynomial 82, [39, 29, 79], ⟨148, true, (16459/40000)⟩⟩, ⟨.polynomial 1, [87, 86, 33], ⟨149, true, (155613/500000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (155613/500000)⟩, ⟨148, true, (16459/40000)⟩, ⟨145, true, (279939/1000000)⟩, ⟨359, true, (44291/125000)⟩, ⟨349, true, (391923/1000000)⟩, ⟨259, true, (165679/500000)⟩, ⟨258, true, (86757/200000)⟩, ⟨125, true, (385603/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 83, [23, 87, 79], ⟨489, true, (69349/200000)⟩⟩, ⟨.polynomial 85, [23, 83, 80], ⟨589, true, (175791/500000)⟩⟩, ⟨.polynomial 86, [39, 83, 31], ⟨178, true, (21503/62500)⟩⟩, ⟨.polynomial 87, [84, 39, 49], ⟨189, true, (106157/250000)⟩⟩, ⟨.polynomial 3, [115, 110, 16, 58, 79], ⟨28, true, (117457/1000000)⟩⟩, ⟨.polynomial 109, [116, 110, 115, 16, 81], ⟨13, true, (27383/250000)⟩⟩, ⟨.polynomial 7, [117, 59, 115, 110, 77], ⟨38, true, (99091/1000000)⟩⟩, ⟨.polynomial 90, [46, 60, 111, 100, 78], ⟨138, true, (21477/200000)⟩⟩]
def state28 : List Endpoint := [⟨138, true, (21477/200000)⟩, ⟨38, true, (99091/1000000)⟩, ⟨13, true, (27383/250000)⟩, ⟨28, true, (117457/1000000)⟩, ⟨189, true, (106157/250000)⟩, ⟨178, true, (21503/62500)⟩, ⟨589, true, (175791/500000)⟩, ⟨489, true, (69349/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 91, [104, 0, 102, 101, 67], ⟨358, true, (107999/1000000)⟩⟩, ⟨.polynomial 92, [103, 101, 13, 42, 28], ⟨389, true, (121183/1000000)⟩⟩, ⟨.polynomial 110, [55, 11, 113, 104, 69], ⟨248, true, (74727/500000)⟩⟩, ⟨.polynomial 111, [63, 33, 118, 97, 83], ⟨157, true, (23541/250000)⟩⟩, ⟨.polynomial 12, [119, 42, 118, 96, 32], ⟨578, true, (169649/1000000)⟩⟩, ⟨.polynomial 13, [123, 13, 118, 116, 81], ⟨14, true, (19187/125000)⟩⟩, ⟨.polynomial 112, [124, 10, 119, 112, 82], ⟨18, true, (11889/100000)⟩⟩, ⟨.polynomial 96, [0, 100, 120, 101, 75], ⟨15, true, (109563/1000000)⟩⟩]
def state29 : List Endpoint := [⟨15, true, (109563/1000000)⟩, ⟨18, true, (11889/100000)⟩, ⟨14, true, (19187/125000)⟩, ⟨578, true, (169649/1000000)⟩, ⟨157, true, (23541/250000)⟩, ⟨248, true, (74727/500000)⟩, ⟨389, true, (121183/1000000)⟩, ⟨358, true, (107999/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [97, 125, 49, 0, 8, 26, 88], ⟨136, true, (124909/1000000)⟩⟩, ⟨.polynomial 113, [50, 57, 7, 27, 109, 123, 92], ⟨689, true, (133027/1000000)⟩⟩, ⟨.polynomial 97, [14, 28, 16, 50, 103, 65, 80], ⟨69, true, (55199/250000)⟩⟩, ⟨.polynomial 27, [20, 111, 18, 2, 19, 52, 79], ⟨346, true, (20129/125000)⟩⟩, ⟨.polynomial 114, [32, 17, 26, 47, 15, 8, 92], ⟨127, true, (217971/1000000)⟩⟩, ⟨.polynomial 100, [121, 17, 104, 119, 26, 102, 83], ⟨269, true, (37569/250000)⟩⟩, ⟨.polynomial 37, [105, 14, 114, 108, 25, 103, 82], ⟨356, true, (184717/1000000)⟩⟩, ⟨.polynomial 41, [119, 60, 25, 37, 118, 107, 90], ⟨467, true, (103259/1000000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (103259/1000000)⟩, ⟨356, true, (184717/1000000)⟩, ⟨269, true, (37569/250000)⟩, ⟨127, true, (217971/1000000)⟩, ⟨346, true, (20129/125000)⟩, ⟨69, true, (55199/250000)⟩, ⟨689, true, (133027/1000000)⟩, ⟨136, true, (124909/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨467, true, (103259/1000000)⟩, ⟨356, true, (184717/1000000)⟩, ⟨269, true, (37569/250000)⟩, ⟨127, true, (217971/1000000)⟩, ⟨346, true, (20129/125000)⟩, ⟨69, true, (55199/250000)⟩, ⟨689, true, (133027/1000000)⟩, ⟨136, true, (124909/1000000)⟩, ⟨15, true, (109563/1000000)⟩, ⟨18, true, (11889/100000)⟩, ⟨14, true, (19187/125000)⟩, ⟨578, true, (169649/1000000)⟩, ⟨157, true, (23541/250000)⟩, ⟨248, true, (74727/500000)⟩, ⟨389, true, (121183/1000000)⟩, ⟨358, true, (107999/1000000)⟩, ⟨138, true, (21477/200000)⟩, ⟨38, true, (99091/1000000)⟩, ⟨13, true, (27383/250000)⟩, ⟨28, true, (117457/1000000)⟩, ⟨178, true, (21503/62500)⟩, ⟨489, true, (69349/200000)⟩, ⟨148, true, (16459/40000)⟩, ⟨125, true, (385603/1000000)⟩, ⟨237, true, (171289/500000)⟩, ⟨235, true, (418351/1000000)⟩, ⟨56, true, (321497/1000000)⟩, ⟨25, true, (97753/250000)⟩, ⟨27, true, (51253/250000)⟩, ⟨689, false, (40319/125000)⟩, ⟨156, false, (10169/20000)⟩, ⟨469, false, (55333/100000)⟩, ⟨56, false, (101249/200000)⟩, ⟨36, true, (20957/125000)⟩, ⟨279, true, (72679/500000)⟩, ⟨17, true, (104727/1000000)⟩, ⟨67, true, (135497/1000000)⟩, ⟨678, true, (63231/500000)⟩, ⟨568, true, (229487/1000000)⟩, ⟨468, true, (87209/500000)⟩, ⟨368, true, (47447/500000)⟩, ⟨179, true, (62613/500000)⟩, ⟨169, true, (3161/15625)⟩, ⟨167, true, (62293/500000)⟩, ⟨123, true, (75623/500000)⟩, ⟨469, true, (287557/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨39, false, (165677822113/200000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 31, 32, 33, 34, 36, 39, 40, 41, 42, 44, 45, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 63, 66, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [96, 68, 8, 40, 18, 38, 54], ⟨68, true, (114253/1000000)⟩⟩, ⟨.polynomial 115, [26, 69, 24, 41, 45, 39, 55], ⟨268, true, (6291/50000)⟩⟩, ⟨.polynomial 102, [83, 4, 15, 81, 93, 47, 31], ⟨234, true, (169329/1000000)⟩⟩, ⟨.polynomial 44, [83, 69, 19, 72, 18, 44, 52], ⟨379, true, (6623/62500)⟩⟩, ⟨.polynomial 47, [99, 3, 43], ⟨48, true, (381671/1000000)⟩⟩, ⟨.polynomial 49, [41, 4, 42], ⟨78, true, (94053/250000)⟩⟩, ⟨.polynomial 103, [95, 90, 6], ⟨247, true, (289259/1000000)⟩⟩, ⟨.polynomial 53, [5, 9, 13], ⟨289, true, (409123/1000000)⟩⟩]
def state31 : List Endpoint := [⟨289, true, (409123/1000000)⟩, ⟨247, true, (289259/1000000)⟩, ⟨78, true, (94053/250000)⟩, ⟨48, true, (381671/1000000)⟩, ⟨379, true, (6623/62500)⟩, ⟨234, true, (169329/1000000)⟩, ⟨268, true, (6291/50000)⟩, ⟨68, true, (114253/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 116, [86, 83, 20], ⟨145, true, (70041/250000)⟩⟩, ⟨.polynomial 57, [9, 83, 76], ⟨469, true, (289259/1000000)⟩⟩, ⟨.polynomial 59, [22, 81, 53], ⟨156, true, (1247/4000)⟩⟩, ⟨.polynomial 61, [22, 80, 77], ⟨589, true, (355649/1000000)⟩⟩, ⟨.polynomial 63, [80, 54, 18], ⟨189, true, (428331/1000000)⟩⟩, ⟨.polynomial 64, [3, 64], ⟨146, true, (144909/1000000)⟩⟩, ⟨.polynomial 104, [84, 46], ⟨59, true, (140933/1000000)⟩⟩, ⟨.polynomial 66, [12], ⟨123, true, (169329/1000000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (169329/1000000)⟩, ⟨59, true, (140933/1000000)⟩, ⟨146, true, (144909/1000000)⟩, ⟨189, true, (428331/1000000)⟩, ⟨589, true, (355649/1000000)⟩, ⟨156, true, (1247/4000)⟩, ⟨469, true, (289259/1000000)⟩, ⟨145, true, (70041/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [7], ⟨134, false, (179959/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [81, 103, 111, 45, 82, 74], ⟨247, false, (596957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,8, true⟩, [80, 19, 44, 51, 27, 34, 67], ⟨168, false, (11449/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 98, 24, 52, 14, 100, 40], ⟨468, true, (88381/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [80, 0, 19, 115, 55, 95, 40], ⟨167, true, (126919/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [53, 92, 57, 115, 117, 22], ⟨357, true, (6457/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 93, 58, 116, 17, 99, 2], ⟨478, true, (161417/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [55, 94, 59, 117, 32, 72, 4], ⟨178, false, (278191/500000)⟩⟩]
def state33 : List Endpoint := [⟨178, false, (278191/500000)⟩, ⟨478, true, (161417/1000000)⟩, ⟨357, true, (6457/40000)⟩, ⟨167, true, (126919/1000000)⟩, ⟨468, true, (88381/500000)⟩, ⟨168, false, (11449/40000)⟩, ⟨247, false, (596957/1000000)⟩, ⟨134, false, (179959/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [83, 62, 23, 50, 33, 73], ⟨168, false, (277363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [84, 63, 24, 51, 117, 97, 12], ⟨169, true, (216021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [85, 37, 20, 120, 34, 99], ⟨157, true, (4743/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 38, 21, 121, 119, 99, 14], ⟨179, true, (64293/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [10, 28, 112, 117, 125, 38, 63], ⟨16, true, (104251/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 19, 31, 118, 120, 110, 43], ⟨368, true, (11999/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 104, 64, 23, 121, 111, 44], ⟨378, true, (102307/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [84, 5, 110, 38, 112, 53, 52], ⟨468, true, (182141/1000000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (182141/1000000)⟩, ⟨378, true, (102307/1000000)⟩, ⟨368, true, (11999/125000)⟩, ⟨16, true, (104251/1000000)⟩, ⟨179, true, (64293/500000)⟩, ⟨157, true, (4743/50000)⟩, ⟨169, true, (216021/1000000)⟩, ⟨168, false, (277363/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨468, true, (182141/1000000)⟩, ⟨378, true, (102307/1000000)⟩, ⟨368, true, (11999/125000)⟩, ⟨16, true, (104251/1000000)⟩, ⟨179, true, (64293/500000)⟩, ⟨157, true, (4743/50000)⟩, ⟨169, true, (216021/1000000)⟩, ⟨168, false, (277363/1000000)⟩, ⟨178, false, (278191/500000)⟩, ⟨478, true, (161417/1000000)⟩, ⟨357, true, (6457/40000)⟩, ⟨167, true, (126919/1000000)⟩, ⟨134, false, (179959/250000)⟩, ⟨123, true, (169329/1000000)⟩, ⟨59, true, (140933/1000000)⟩, ⟨146, true, (144909/1000000)⟩, ⟨589, true, (355649/1000000)⟩, ⟨156, true, (1247/4000)⟩, ⟨469, true, (289259/1000000)⟩, ⟨289, true, (409123/1000000)⟩, ⟨379, true, (6623/62500)⟩, ⟨234, true, (169329/1000000)⟩, ⟨268, true, (6291/50000)⟩, ⟨467, true, (103259/1000000)⟩, ⟨356, true, (184717/1000000)⟩, ⟨127, true, (217971/1000000)⟩, ⟨346, true, (20129/125000)⟩, ⟨689, true, (133027/1000000)⟩, ⟨136, true, (124909/1000000)⟩, ⟨15, true, (109563/1000000)⟩, ⟨14, true, (19187/125000)⟩, ⟨358, true, (107999/1000000)⟩, ⟨38, true, (99091/1000000)⟩, ⟨28, true, (117457/1000000)⟩, ⟨178, true, (21503/62500)⟩, ⟨148, true, (16459/40000)⟩, ⟨237, true, (171289/500000)⟩, ⟨56, true, (321497/1000000)⟩, ⟨25, true, (97753/250000)⟩, ⟨156, false, (10169/20000)⟩, ⟨469, false, (55333/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 21, 22, 24, 28, 29, 30, 32, 33, 35, 36, 38, 39, 40, 42, 47, 49, 51, 52, 54, 56, 58, 59, 62, 63, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [48, 6, 73, 28, 31, 67, 16], ⟨568, true, (46441/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [49, 7, 74, 29, 2, 35, 61], ⟨678, true, (129867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 7, 71, 74, 91, 39, 5], ⟨67, true, (5467/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [43, 64, 71, 26, 33, 6, 89], ⟨17, true, (52529/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [49, 64, 72, 13, 86, 23], ⟨279, true, (148493/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [44, 16, 70, 10, 82, 81, 31], ⟨347, true, (197819/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [45, 17, 71, 11, 77, 41, 6], ⟨478, true, (83941/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [46, 18, 72, 12, 74, 6], ⟨578, true, (8513/50000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (8513/50000)⟩, ⟨478, true, (83941/500000)⟩, ⟨347, true, (197819/1000000)⟩, ⟨279, true, (148493/1000000)⟩, ⟨17, true, (52529/500000)⟩, ⟨67, true, (5467/40000)⟩, ⟨678, true, (129867/1000000)⟩, ⟨568, true, (46441/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [52, 70, 7, 25, 37, 62], ⟨56, false, (100549/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [53, 71, 8, 26, 50, 21, 84], ⟨346, false, (4607/12500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 4,9, true⟩, [54, 72, 9, 27, 80, 56, 55], ⟨469, false, (27637/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [55, 73, 10, 28, 55], ⟨156, false, (126433/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [56, 74, 11, 29, 28, 54], ⟨689, false, (19631/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [57, 47, 5, 18, 51, 104, 46], ⟨27, true, (219183/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 74, 77, 6, 38, 16, 87], ⟨367, true, (52949/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [23, 13, 77, 26, 28, 51, 100], ⟨236, true, (152533/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (152533/1000000)⟩, ⟨367, true, (52949/500000)⟩, ⟨27, true, (219183/1000000)⟩, ⟨689, false, (19631/62500)⟩, ⟨156, false, (126433/250000)⟩, ⟨469, false, (27637/50000)⟩, ⟨346, false, (4607/12500)⟩, ⟨56, false, (100549/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 70, [2, 104, 96], ⟨25, true, (405183/1000000)⟩⟩, ⟨.polynomial 72, [105, 14, 82], ⟨56, true, (12907/40000)⟩⟩, ⟨.polynomial 73, [2, 99, 42], ⟨235, true, (1721/4000)⟩⟩, ⟨.polynomial 74, [3, 97, 4], ⟨237, true, (351431/1000000)⟩⟩, ⟨.polynomial 106, [100, 45, 25], ⟨125, true, (405831/1000000)⟩⟩, ⟨.polynomial 107, [102, 43, 20], ⟨258, true, (18041/40000)⟩⟩, ⟨.polynomial 77, [102, 17, 85], ⟨259, true, (334493/1000000)⟩⟩, ⟨.polynomial 0, [17, 43, 91], ⟨349, true, (396787/1000000)⟩⟩]
def state37 : List Endpoint := [⟨349, true, (396787/1000000)⟩, ⟨259, true, (334493/1000000)⟩, ⟨258, true, (18041/40000)⟩, ⟨125, true, (405831/1000000)⟩, ⟨237, true, (351431/1000000)⟩, ⟨235, true, (1721/4000)⟩, ⟨56, true, (12907/40000)⟩, ⟨25, true, (405183/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 79, [34, 44, 87], ⟨359, true, (360393/1000000)⟩⟩, ⟨.polynomial 81, [53, 98, 31], ⟨139, true, (43393/100000)⟩⟩, ⟨.polynomial 108, [98, 95, 31], ⟨145, true, (14043/50000)⟩⟩, ⟨.polynomial 82, [42, 27, 89], ⟨148, true, (8401/20000)⟩⟩, ⟨.polynomial 1, [97, 96, 32], ⟨149, true, (157293/500000)⟩⟩, ⟨.polynomial 83, [22, 97, 89], ⟨489, true, (176941/500000)⟩⟩, ⟨.polynomial 86, [41, 92, 28], ⟨178, true, (174893/500000)⟩⟩, ⟨.polynomial 87, [93, 37, 58], ⟨189, true, (6907/15625)⟩⟩]
def state38 : List Endpoint := [⟨189, true, (6907/15625)⟩, ⟨178, true, (174893/500000)⟩, ⟨489, true, (176941/500000)⟩, ⟨149, true, (157293/500000)⟩, ⟨148, true, (8401/20000)⟩, ⟨145, true, (14043/50000)⟩, ⟨139, true, (43393/100000)⟩, ⟨359, true, (360393/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 3, [124, 119, 15, 64, 88], ⟨28, true, (29881/250000)⟩⟩, ⟨.polynomial 7, [125, 64, 123, 118, 86], ⟨38, true, (12401/125000)⟩⟩, ⟨.polynomial 90, [47, 65, 119, 108, 87], ⟨138, true, (27543/250000)⟩⟩, ⟨.polynomial 91, [112, 0, 110, 109, 47], ⟨358, true, (54327/500000)⟩⟩, ⟨.polynomial 92, [111, 109, 12, 38, 26], ⟨389, true, (12681/100000)⟩⟩, ⟨.polynomial 110, [58, 9, 121, 112, 49], ⟨248, true, (162049/1000000)⟩⟩, ⟨.polynomial 111, [67, 30, 126, 105, 92], ⟨157, true, (11867/125000)⟩⟩, ⟨.polynomial 12, [127, 38, 126, 104, 30], ⟨578, true, (171333/1000000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (171333/1000000)⟩, ⟨157, true, (11867/125000)⟩, ⟨248, true, (162049/1000000)⟩, ⟨389, true, (12681/100000)⟩, ⟨358, true, (54327/500000)⟩, ⟨138, true, (27543/250000)⟩, ⟨38, true, (12401/125000)⟩, ⟨28, true, (29881/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨578, true, (171333/1000000)⟩, ⟨157, true, (11867/125000)⟩, ⟨248, true, (162049/1000000)⟩, ⟨389, true, (12681/100000)⟩, ⟨358, true, (54327/500000)⟩, ⟨138, true, (27543/250000)⟩, ⟨38, true, (12401/125000)⟩, ⟨28, true, (29881/250000)⟩, ⟨189, true, (6907/15625)⟩, ⟨178, true, (174893/500000)⟩, ⟨489, true, (176941/500000)⟩, ⟨149, true, (157293/500000)⟩, ⟨148, true, (8401/20000)⟩, ⟨145, true, (14043/50000)⟩, ⟨139, true, (43393/100000)⟩, ⟨359, true, (360393/1000000)⟩, ⟨259, true, (334493/1000000)⟩, ⟨258, true, (18041/40000)⟩, ⟨125, true, (405831/1000000)⟩, ⟨237, true, (351431/1000000)⟩, ⟨235, true, (1721/4000)⟩, ⟨56, true, (12907/40000)⟩, ⟨25, true, (405183/1000000)⟩, ⟨27, true, (219183/1000000)⟩, ⟨689, false, (19631/62500)⟩, ⟨156, false, (126433/250000)⟩, ⟨469, false, (27637/50000)⟩, ⟨56, false, (100549/200000)⟩, ⟨478, true, (83941/500000)⟩, ⟨279, true, (148493/1000000)⟩, ⟨17, true, (52529/500000)⟩, ⟨67, true, (5467/40000)⟩, ⟨678, true, (129867/1000000)⟩, ⟨568, true, (46441/200000)⟩, ⟨468, true, (182141/1000000)⟩, ⟨368, true, (11999/125000)⟩, ⟨179, true, (64293/500000)⟩, ⟨169, true, (216021/1000000)⟩, ⟨168, false, (277363/1000000)⟩, ⟨167, true, (126919/1000000)⟩, ⟨123, true, (169329/1000000)⟩, ⟨59, true, (140933/1000000)⟩, ⟨469, true, (289259/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (97783423497/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 33, 35, 36, 37, 38, 39, 40, 42, 44, 46, 47, 51, 53, 54, 58, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 117, [92, 14, 87, 40, 52], ⟨13, true, (28911/250000)⟩⟩, ⟨.polynomial 13, [93, 12, 88, 86, 53], ⟨14, true, (7707/50000)⟩⟩, ⟨.polynomial 112, [94, 10, 89, 82, 54], ⟨18, true, (12223/100000)⟩⟩, ⟨.polynomial 96, [0, 71, 90, 72, 47], ⟨15, true, (110013/1000000)⟩⟩, ⟨.polynomial 118, [44, 92, 9, 26, 90, 0, 62], ⟨128, true, (24601/125000)⟩⟩, ⟨.polynomial 23, [69, 96, 40, 1, 10, 26, 61], ⟨136, true, (63133/500000)⟩⟩, ⟨.polynomial 113, [41, 47, 9, 27, 80, 94, 64], ⟨689, true, (67923/500000)⟩⟩, ⟨.polynomial 27, [19, 81, 17, 1, 18, 42, 51], ⟨346, true, (82569/500000)⟩⟩]
def state40 : List Endpoint := [⟨346, true, (82569/500000)⟩, ⟨689, true, (67923/500000)⟩, ⟨136, true, (63133/500000)⟩, ⟨128, true, (24601/125000)⟩, ⟨15, true, (110013/1000000)⟩, ⟨18, true, (12223/100000)⟩, ⟨14, true, (7707/50000)⟩, ⟨13, true, (28911/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 114, [30, 17, 25, 38, 15, 9, 64], ⟨127, true, (114373/500000)⟩⟩, ⟨.polynomial 100, [91, 17, 75, 4, 25, 73, 55], ⟨269, true, (152993/1000000)⟩⟩, ⟨.polynomial 37, [76, 15, 84, 79, 25, 74, 54], ⟨356, true, (186661/1000000)⟩⟩, ⟨.polynomial 119, [24, 43, 23, 78, 83, 50, 57], ⟨467, true, (105113/1000000)⟩⟩, ⟨.polynomial 42, [103, 76, 8, 47, 11, 45, 63], ⟨68, true, (291/2500)⟩⟩, ⟨.polynomial 115, [33, 77, 31, 48, 53, 46, 64], ⟨268, true, (135047/1000000)⟩⟩, ⟨.polynomial 102, [90, 4, 16, 88, 100, 56, 38], ⟨234, true, (89463/500000)⟩⟩, ⟨.polynomial 44, [90, 77, 20, 80, 19, 51, 61], ⟨379, true, (53409/500000)⟩⟩]
def state41 : List Endpoint := [⟨379, true, (53409/500000)⟩, ⟨234, true, (89463/500000)⟩, ⟨268, true, (135047/1000000)⟩, ⟨68, true, (291/2500)⟩, ⟨467, true, (105113/1000000)⟩, ⟨356, true, (186661/1000000)⟩, ⟨269, true, (152993/1000000)⟩, ⟨127, true, (114373/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 49, [47, 3, 48], ⟨78, true, (191471/500000)⟩⟩, ⟨.polynomial 103, [101, 96, 5], ⟨247, true, (291113/1000000)⟩⟩, ⟨.polynomial 53, [4, 8, 11], ⟨289, true, (211943/500000)⟩⟩, ⟨.polynomial 116, [92, 90, 20], ⟨145, true, (35117/125000)⟩⟩, ⟨.polynomial 57, [8, 90, 83], ⟨469, true, (291113/1000000)⟩⟩, ⟨.polynomial 59, [22, 88, 60], ⟨156, true, (62971/200000)⟩⟩, ⟨.polynomial 61, [22, 87, 84], ⟨589, true, (357333/1000000)⟩⟩, ⟨.polynomial 63, [87, 60, 16], ⟨189, true, (444867/1000000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (444867/1000000)⟩, ⟨589, true, (357333/1000000)⟩, ⟨156, true, (62971/200000)⟩, ⟨469, true, (291113/1000000)⟩, ⟨145, true, (35117/125000)⟩, ⟨289, true, (211943/500000)⟩, ⟨247, true, (291113/1000000)⟩, ⟨78, true, (191471/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 64, [3, 72], ⟨146, true, (72919/500000)⟩⟩, ⟨.polynomial 104, [91, 52], ⟨59, true, (141887/1000000)⟩⟩, ⟨.polynomial 66, [11], ⟨123, true, (89463/500000)⟩⟩, ⟨.polynomial 68, [7], ⟨134, false, (89883/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [88, 109, 117, 51, 89, 82], ⟨247, false, (596953/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [86, 63, 16, 119, 59, 100, 38], ⟨167, true, (31949/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [57, 97, 61, 119, 121, 19], ⟨357, true, (40727/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [58, 98, 62, 120, 28, 77, 69], ⟨178, false, (276107/500000)⟩⟩]
def state43 : List Endpoint := [⟨178, false, (276107/500000)⟩, ⟨357, true, (40727/250000)⟩, ⟨167, true, (31949/250000)⟩, ⟨247, false, (596953/1000000)⟩, ⟨134, false, (89883/125000)⟩, ⟨123, true, (89463/500000)⟩, ⟨59, true, (141887/1000000)⟩, ⟨146, true, (72919/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [88, 65, 19, 53, 29, 78], ⟨168, false, (54483/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [89, 66, 20, 54, 120, 101, 9], ⟨169, true, (1391/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [90, 34, 17, 123, 30, 103], ⟨157, true, (47579/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [91, 35, 18, 124, 122, 103, 11], ⟨179, true, (130341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [7, 24, 115, 120, 128, 34, 66], ⟨16, true, (104403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [90, 16, 27, 121, 123, 113, 40], ⟨368, true, (96589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 108, 67, 20, 124, 114, 41], ⟨378, true, (26059/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [89, 5, 113, 33, 115, 51, 49], ⟨468, true, (185111/1000000)⟩⟩]
def state44 : List Endpoint := [⟨468, true, (185111/1000000)⟩, ⟨378, true, (26059/250000)⟩, ⟨368, true, (96589/1000000)⟩, ⟨16, true, (104403/1000000)⟩, ⟨179, true, (130341/1000000)⟩, ⟨157, true, (47579/500000)⟩, ⟨169, true, (1391/6250)⟩, ⟨168, false, (54483/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨468, true, (185111/1000000)⟩, ⟨378, true, (26059/250000)⟩, ⟨368, true, (96589/1000000)⟩, ⟨16, true, (104403/1000000)⟩, ⟨179, true, (130341/1000000)⟩, ⟨157, true, (47579/500000)⟩, ⟨169, true, (1391/6250)⟩, ⟨168, false, (54483/200000)⟩, ⟨178, false, (276107/500000)⟩, ⟨357, true, (40727/250000)⟩, ⟨167, true, (31949/250000)⟩, ⟨134, false, (89883/125000)⟩, ⟨123, true, (89463/500000)⟩, ⟨59, true, (141887/1000000)⟩, ⟨146, true, (72919/500000)⟩, ⟨589, true, (357333/1000000)⟩, ⟨156, true, (62971/200000)⟩, ⟨469, true, (291113/1000000)⟩, ⟨289, true, (211943/500000)⟩, ⟨379, true, (53409/500000)⟩, ⟨234, true, (89463/500000)⟩, ⟨467, true, (105113/1000000)⟩, ⟨356, true, (186661/1000000)⟩, ⟨269, true, (152993/1000000)⟩, ⟨127, true, (114373/500000)⟩, ⟨346, true, (82569/500000)⟩, ⟨689, true, (67923/500000)⟩, ⟨136, true, (63133/500000)⟩, ⟨128, true, (24601/125000)⟩, ⟨15, true, (110013/1000000)⟩, ⟨14, true, (7707/50000)⟩, ⟨358, true, (54327/500000)⟩, ⟨38, true, (12401/125000)⟩, ⟨28, true, (29881/250000)⟩, ⟨178, true, (174893/500000)⟩, ⟨148, true, (8401/20000)⟩, ⟨237, true, (351431/1000000)⟩, ⟨56, true, (12907/40000)⟩, ⟨25, true, (405183/1000000)⟩, ⟨156, false, (126433/250000)⟩, ⟨469, false, (27637/50000)⟩, ⟨478, true, (83941/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 24, 25, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 44, 46, 47, 49, 52, 59, 61, 62, 65, 66, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [49, 6, 73, 27, 31, 68, 15], ⟨568, true, (233449/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [50, 7, 74, 28, 2, 35, 62], ⟨678, true, (26271/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 7, 72, 74, 90, 39, 5], ⟨67, true, (136917/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [43, 65, 72, 24, 33, 6, 88], ⟨17, true, (21041/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [50, 65, 73, 45, 85, 22], ⟨279, true, (1881/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [44, 15, 71, 10, 82, 81, 30], ⟨347, true, (19901/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [45, 16, 72, 11, 77, 41, 6], ⟨478, true, (170473/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [46, 17, 73, 12, 75, 6], ⟨578, true, (85773/500000)⟩⟩]
def state45 : List Endpoint := [⟨578, true, (85773/500000)⟩, ⟨478, true, (170473/1000000)⟩, ⟨347, true, (19901/100000)⟩, ⟨279, true, (1881/12500)⟩, ⟨17, true, (21041/200000)⟩, ⟨67, true, (136917/1000000)⟩, ⟨678, true, (26271/200000)⟩, ⟨568, true, (233449/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [53, 71, 7, 24, 37, 63], ⟨56, false, (501143/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [54, 72, 8, 25, 51, 20, 84], ⟨346, false, (36513/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [55, 73, 9, 26, 55], ⟨156, false, (63061/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [56, 74, 10, 27, 26, 54], ⟨689, false, (311329/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [57, 46, 4, 17, 50, 102, 45], ⟨27, true, (56863/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 74, 77, 5, 35, 15, 86], ⟨367, true, (26561/250000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [22, 12, 77, 24, 26, 50, 98], ⟨236, true, (78481/500000)⟩⟩, ⟨.polynomial 70, [2, 102, 94], ⟨25, true, (103363/250000)⟩⟩]
def state46 : List Endpoint := [⟨25, true, (103363/250000)⟩, ⟨236, true, (78481/500000)⟩, ⟨367, true, (26561/250000)⟩, ⟨27, true, (56863/250000)⟩, ⟨689, false, (311329/1000000)⟩, ⟨156, false, (63061/125000)⟩, ⟨346, false, (36513/100000)⟩, ⟨56, false, (501143/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [103, 13, 82], ⟨56, true, (322917/1000000)⟩⟩, ⟨.polynomial 73, [2, 97, 39], ⟨235, true, (436623/1000000)⟩⟩, ⟨.polynomial 74, [3, 96, 4], ⟨237, true, (178103/500000)⟩⟩, ⟨.polynomial 75, [4, 42, 92], ⟨239, true, (80591/200000)⟩⟩, ⟨.polynomial 106, [99, 44, 25], ⟨125, true, (52113/125000)⟩⟩, ⟨.polynomial 77, [100, 16, 85], ⟨259, true, (2103/6250)⟩⟩, ⟨.polynomial 0, [16, 41, 91], ⟨349, true, (99707/250000)⟩⟩, ⟨.polynomial 79, [32, 42, 87], ⟨359, true, (181363/500000)⟩⟩]
def state47 : List Endpoint := [⟨359, true, (181363/500000)⟩, ⟨349, true, (99707/250000)⟩, ⟨259, true, (2103/6250)⟩, ⟨125, true, (52113/125000)⟩, ⟨239, true, (80591/200000)⟩, ⟨237, true, (178103/500000)⟩, ⟨235, true, (436623/1000000)⟩, ⟨56, true, (322917/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 81, [51, 97, 30], ⟨139, true, (220913/500000)⟩⟩, ⟨.polynomial 108, [97, 95, 30], ⟨145, true, (140579/500000)⟩⟩, ⟨.polynomial 82, [40, 26, 89], ⟨148, true, (423949/1000000)⟩⟩, ⟨.polynomial 1, [97, 96, 31], ⟨149, true, (316341/1000000)⟩⟩, ⟨.polynomial 83, [21, 97, 89], ⟨489, true, (356473/1000000)⟩⟩, ⟨.polynomial 86, [39, 92, 27], ⟨178, true, (352151/1000000)⟩⟩, ⟨.polynomial 87, [93, 36, 56], ⟨189, true, (225703/500000)⟩⟩, ⟨.polynomial 3, [122, 117, 15, 63, 88], ⟨28, true, (60257/500000)⟩⟩]
def state48 : List Endpoint := [⟨28, true, (60257/500000)⟩, ⟨189, true, (225703/500000)⟩, ⟨178, true, (352151/1000000)⟩, ⟨489, true, (356473/1000000)⟩, ⟨149, true, (316341/1000000)⟩, ⟨148, true, (423949/1000000)⟩, ⟨145, true, (140579/500000)⟩, ⟨139, true, (220913/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 7, [123, 63, 121, 116, 86], ⟨38, true, (99289/1000000)⟩⟩, ⟨.polynomial 90, [45, 64, 117, 107, 87], ⟨138, true, (111707/1000000)⟩⟩, ⟨.polynomial 91, [111, 0, 109, 108, 45], ⟨358, true, (27259/250000)⟩⟩, ⟨.polynomial 92, [110, 108, 12, 37, 25], ⟨389, true, (12919/100000)⟩⟩, ⟨.polynomial 110, [56, 9, 119, 111, 47], ⟨248, true, (211/1250)⟩⟩, ⟨.polynomial 111, [66, 29, 124, 105, 92], ⟨157, true, (19037/200000)⟩⟩, ⟨.polynomial 12, [125, 37, 124, 104, 29], ⟨578, true, (10757/62500)⟩⟩, ⟨.polynomial 117, [129, 14, 124, 51, 90], ⟨13, true, (118997/1000000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (118997/1000000)⟩, ⟨578, true, (10757/62500)⟩, ⟨157, true, (19037/200000)⟩, ⟨248, true, (211/1250)⟩, ⟨389, true, (12919/100000)⟩, ⟨358, true, (27259/250000)⟩, ⟨138, true, (111707/1000000)⟩, ⟨38, true, (99289/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨13, true, (118997/1000000)⟩, ⟨578, true, (10757/62500)⟩, ⟨157, true, (19037/200000)⟩, ⟨248, true, (211/1250)⟩, ⟨389, true, (12919/100000)⟩, ⟨358, true, (27259/250000)⟩, ⟨138, true, (111707/1000000)⟩, ⟨38, true, (99289/1000000)⟩, ⟨28, true, (60257/500000)⟩, ⟨189, true, (225703/500000)⟩, ⟨178, true, (352151/1000000)⟩, ⟨489, true, (356473/1000000)⟩, ⟨149, true, (316341/1000000)⟩, ⟨148, true, (423949/1000000)⟩, ⟨145, true, (140579/500000)⟩, ⟨359, true, (181363/500000)⟩, ⟨259, true, (2103/6250)⟩, ⟨125, true, (52113/125000)⟩, ⟨239, true, (80591/200000)⟩, ⟨237, true, (178103/500000)⟩, ⟨235, true, (436623/1000000)⟩, ⟨56, true, (322917/1000000)⟩, ⟨25, true, (103363/250000)⟩, ⟨27, true, (56863/250000)⟩, ⟨689, false, (311329/1000000)⟩, ⟨156, false, (63061/125000)⟩, ⟨56, false, (501143/1000000)⟩, ⟨478, true, (170473/1000000)⟩, ⟨17, true, (21041/200000)⟩, ⟨67, true, (136917/1000000)⟩, ⟨678, true, (26271/200000)⟩, ⟨568, true, (233449/1000000)⟩, ⟨468, true, (185111/1000000)⟩, ⟨368, true, (96589/1000000)⟩, ⟨179, true, (130341/1000000)⟩, ⟨169, true, (1391/6250)⟩, ⟨168, false, (54483/200000)⟩, ⟨167, true, (31949/250000)⟩, ⟨123, true, (89463/500000)⟩, ⟨59, true, (141887/1000000)⟩, ⟨469, true, (291113/1000000)⟩, ⟨379, true, (53409/500000)⟩, ⟨128, true, (24601/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 31, 33, 36, 37, 38, 39, 40, 42, 44, 46, 47, 50, 52, 53, 57, 59, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 13, [91, 12, 86, 84, 52], ⟨14, true, (154477/1000000)⟩⟩, ⟨.polynomial 112, [92, 10, 87, 43, 53], ⟨18, true, (124261/1000000)⟩⟩, ⟨.polynomial 96, [0, 70, 88, 71, 46], ⟨15, true, (110287/1000000)⟩⟩, ⟨.polynomial 118, [41, 90, 9, 25, 88, 0, 61], ⟨128, true, (41241/200000)⟩⟩, ⟨.polynomial 120, [23, 43, 45, 26, 22, 92, 62], ⟨279, true, (75453/500000)⟩⟩, ⟨.polynomial 23, [69, 95, 38, 2, 11, 26, 61], ⟨136, true, (15871/125000)⟩⟩, ⟨.polynomial 27, [19, 80, 17, 0, 18, 39, 50], ⟨346, true, (83509/500000)⟩⟩, ⟨.polynomial 100, [88, 16, 73, 3, 23, 71, 53], ⟨269, true, (78709/500000)⟩⟩]
def state50 : List Endpoint := [⟨269, true, (78709/500000)⟩, ⟨346, true, (83509/500000)⟩, ⟨136, true, (15871/125000)⟩, ⟨279, true, (75453/500000)⟩, ⟨128, true, (41241/200000)⟩, ⟨15, true, (110287/1000000)⟩, ⟨18, true, (124261/1000000)⟩, ⟨14, true, (154477/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 37, [74, 14, 82, 77, 23, 72, 52], ⟨356, true, (46899/250000)⟩⟩, ⟨.polynomial 119, [23, 39, 22, 76, 81, 46, 55], ⟨467, true, (53099/500000)⟩⟩, ⟨.polynomial 42, [100, 74, 7, 43, 10, 41, 61], ⟨68, true, (117563/1000000)⟩⟩, ⟨.polynomial 115, [31, 75, 28, 44, 49, 42, 62], ⟨268, true, (7001/50000)⟩⟩, ⟨.polynomial 102, [88, 4, 15, 86, 97, 52, 36], ⟨234, true, (23051/125000)⟩⟩, ⟨.polynomial 121, [82, 87, 19, 79, 18, 48, 64], ⟨689, true, (34243/250000)⟩⟩, ⟨.polynomial 44, [89, 76, 20, 79, 19, 48, 60], ⟨379, true, (107279/1000000)⟩⟩, ⟨.polynomial 49, [44, 4, 45], ⟨78, true, (77167/200000)⟩⟩]
def state51 : List Endpoint := [⟨78, true, (77167/200000)⟩, ⟨379, true, (107279/1000000)⟩, ⟨689, true, (34243/250000)⟩, ⟨234, true, (23051/125000)⟩, ⟨268, true, (7001/50000)⟩, ⟨68, true, (117563/1000000)⟩, ⟨467, true, (53099/500000)⟩, ⟨356, true, (46899/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 103, [99, 95, 6], ⟨247, true, (146099/500000)⟩⟩, ⟨.polynomial 53, [5, 9, 3], ⟨289, true, (43441/100000)⟩⟩, ⟨.polynomial 116, [91, 89, 20], ⟨145, true, (56237/200000)⟩⟩, ⟨.polynomial 57, [9, 89, 82], ⟨469, true, (146099/500000)⟩⟩, ⟨.polynomial 59, [22, 87, 57], ⟨156, true, (315981/1000000)⟩⟩, ⟨.polynomial 61, [22, 86, 83], ⟨589, true, (11191/31250)⟩⟩, ⟨.polynomial 63, [86, 57, 8], ⟨189, true, (113133/250000)⟩⟩, ⟨.polynomial 64, [3, 71], ⟨146, true, (73191/500000)⟩⟩]
def state52 : List Endpoint := [⟨146, true, (73191/500000)⟩, ⟨189, true, (113133/250000)⟩, ⟨589, true, (11191/31250)⟩, ⟨156, true, (315981/1000000)⟩, ⟨469, true, (146099/500000)⟩, ⟨145, true, (56237/200000)⟩, ⟨289, true, (43441/100000)⟩, ⟨247, true, (146099/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 104, [90, 50], ⟨59, true, (35581/250000)⟩⟩, ⟨.polynomial 66, [12], ⟨123, true, (23051/125000)⟩⟩, ⟨.polynomial 68, [7], ⟨134, false, (143763/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [87, 107, 115, 50, 88, 81], ⟨247, false, (74619/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [85, 60, 17, 117, 56, 99, 38], ⟨167, true, (64087/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [55, 96, 58, 117, 119, 20], ⟨357, true, (81801/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [56, 97, 59, 118, 28, 76, 66], ⟨178, false, (550027/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [87, 62, 20, 52, 29, 77], ⟨168, false, (270291/1000000)⟩⟩]
def state53 : List Endpoint := [⟨168, false, (270291/1000000)⟩, ⟨178, false, (550027/1000000)⟩, ⟨357, true, (81801/500000)⟩, ⟨167, true, (64087/500000)⟩, ⟨247, false, (74619/125000)⟩, ⟨134, false, (143763/200000)⟩, ⟨123, true, (23051/125000)⟩, ⟨59, true, (35581/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [88, 63, 21, 53, 118, 100, 9], ⟨169, true, (112741/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [89, 34, 17, 121, 30, 102], ⟨157, true, (9531/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [90, 35, 18, 122, 120, 102, 11], ⟨179, true, (65577/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [7, 25, 114, 118, 126, 34, 63], ⟨16, true, (104479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [89, 16, 28, 119, 121, 112, 40], ⟨368, true, (48421/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [90, 107, 32, 20, 122, 113, 41], ⟨378, true, (6567/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [88, 5, 112, 32, 114, 51, 49], ⟨468, true, (186383/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [89, 6, 113, 33, 44, 108, 17], ⟨568, true, (117053/500000)⟩⟩]
def state54 : List Endpoint := [⟨568, true, (117053/500000)⟩, ⟨468, true, (186383/1000000)⟩, ⟨378, true, (6567/62500)⟩, ⟨368, true, (48421/500000)⟩, ⟨16, true, (104479/1000000)⟩, ⟨179, true, (65577/500000)⟩, ⟨157, true, (9531/100000)⟩, ⟨169, true, (112741/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨568, true, (117053/500000)⟩, ⟨468, true, (186383/1000000)⟩, ⟨378, true, (6567/62500)⟩, ⟨368, true, (48421/500000)⟩, ⟨16, true, (104479/1000000)⟩, ⟨179, true, (65577/500000)⟩, ⟨157, true, (9531/100000)⟩, ⟨169, true, (112741/500000)⟩, ⟨168, false, (270291/1000000)⟩, ⟨178, false, (550027/1000000)⟩, ⟨357, true, (81801/500000)⟩, ⟨167, true, (64087/500000)⟩, ⟨134, false, (143763/200000)⟩, ⟨123, true, (23051/125000)⟩, ⟨59, true, (35581/250000)⟩, ⟨146, true, (73191/500000)⟩, ⟨589, true, (11191/31250)⟩, ⟨156, true, (315981/1000000)⟩, ⟨469, true, (146099/500000)⟩, ⟨289, true, (43441/100000)⟩, ⟨379, true, (107279/1000000)⟩, ⟨689, true, (34243/250000)⟩, ⟨234, true, (23051/125000)⟩, ⟨356, true, (46899/250000)⟩, ⟨269, true, (78709/500000)⟩, ⟨346, true, (83509/500000)⟩, ⟨136, true, (15871/125000)⟩, ⟨128, true, (41241/200000)⟩, ⟨15, true, (110287/1000000)⟩, ⟨18, true, (124261/1000000)⟩, ⟨14, true, (154477/1000000)⟩, ⟨13, true, (118997/1000000)⟩, ⟨358, true, (27259/250000)⟩, ⟨38, true, (99289/1000000)⟩, ⟨28, true, (60257/500000)⟩, ⟨178, true, (352151/1000000)⟩, ⟨148, true, (423949/1000000)⟩, ⟨237, true, (178103/500000)⟩, ⟨56, true, (322917/1000000)⟩, ⟨25, true, (103363/250000)⟩, ⟨156, false, (63061/125000)⟩, ⟨478, true, (170473/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 25, 26, 27, 31, 32, 33, 34, 36, 37, 38, 39, 40, 45, 47, 48, 50, 53, 59, 61, 62, 65, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [49, 7, 72, 26, 2, 35, 60], ⟨678, true, (131997/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 7, 70, 72, 88, 39, 5], ⟨67, true, (5479/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [48, 62, 70, 43, 32, 31, 86], ⟨17, true, (105483/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [49, 63, 71, 44, 83, 22], ⟨279, true, (151897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [44, 15, 69, 10, 80, 79, 29], ⟨347, true, (99781/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [45, 16, 70, 11, 75, 41, 6], ⟨478, true, (171651/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [46, 17, 71, 12, 73, 6], ⟨578, true, (172163/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [52, 69, 7, 24, 95, 38, 40], ⟨36, true, (85701/500000)⟩⟩]
def state55 : List Endpoint := [⟨36, true, (85701/500000)⟩, ⟨578, true, (172163/1000000)⟩, ⟨478, true, (171651/1000000)⟩, ⟨347, true, (99781/500000)⟩, ⟨279, true, (151897/1000000)⟩, ⟨17, true, (105483/1000000)⟩, ⟨67, true, (5479/40000)⟩, ⟨678, true, (131997/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [53, 70, 8, 25, 36, 63], ⟨56, false, (250143/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [54, 71, 9, 26, 51, 21, 83], ⟨346, false, (363903/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [55, 72, 10, 27, 55], ⟨156, false, (503831/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [56, 73, 11, 28, 27, 54], ⟨689, false, (310307/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [57, 47, 5, 18, 51, 101, 46], ⟨27, true, (231963/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 73, 76, 6, 36, 16, 85], ⟨367, true, (53203/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [23, 13, 76, 25, 27, 51, 97], ⟨236, true, (159439/1000000)⟩⟩, ⟨.polynomial 70, [2, 101, 93], ⟨25, true, (417963/1000000)⟩⟩]
def state56 : List Endpoint := [⟨25, true, (417963/1000000)⟩, ⟨236, true, (159439/1000000)⟩, ⟨367, true, (53203/500000)⟩, ⟨27, true, (231963/1000000)⟩, ⟨689, false, (310307/1000000)⟩, ⟨156, false, (503831/1000000)⟩, ⟨346, false, (363903/1000000)⟩, ⟨56, false, (250143/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 71, [8, 14, 2], ⟨37, true, (414783/1000000)⟩⟩, ⟨.polynomial 72, [103, 15, 82], ⟨56, true, (12919/40000)⟩⟩, ⟨.polynomial 74, [3, 95, 4], ⟨237, true, (71769/200000)⟩⟩, ⟨.polynomial 75, [4, 43, 91], ⟨239, true, (409857/1000000)⟩⟩, ⟨.polynomial 77, [98, 16, 83], ⟨259, true, (337897/1000000)⟩⟩, ⟨.polynomial 0, [16, 41, 89], ⟨349, true, (399841/1000000)⟩⟩, ⟨.polynomial 79, [32, 42, 85], ⟨359, true, (363881/1000000)⟩⟩, ⟨.polynomial 81, [49, 95, 30], ⟨139, true, (8909/20000)⟩⟩]
def state57 : List Endpoint := [⟨139, true, (8909/20000)⟩, ⟨359, true, (363881/1000000)⟩, ⟨349, true, (399841/1000000)⟩, ⟨259, true, (337897/1000000)⟩, ⟨239, true, (409857/1000000)⟩, ⟨237, true, (71769/200000)⟩, ⟨56, true, (12919/40000)⟩, ⟨37, true, (414783/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 108, [95, 93, 30], ⟨145, true, (28131/100000)⟩⟩, ⟨.polynomial 82, [40, 26, 87], ⟨148, true, (85153/200000)⟩⟩, ⟨.polynomial 1, [95, 94, 31], ⟨149, true, (158577/500000)⟩⟩, ⟨.polynomial 83, [21, 95, 87], ⟨489, true, (357651/1000000)⟩⟩, ⟨.polynomial 86, [39, 90, 27], ⟨178, true, (353171/1000000)⟩⟩, ⟨.polynomial 87, [91, 36, 50], ⟨189, true, (227727/500000)⟩⟩, ⟨.polynomial 3, [120, 115, 14, 63, 87], ⟨28, true, (15133/125000)⟩⟩, ⟨.polynomial 122, [15, 115, 120, 45, 89], ⟨15, true, (55453/500000)⟩⟩]
def state58 : List Endpoint := [⟨15, true, (55453/500000)⟩, ⟨28, true, (15133/125000)⟩, ⟨189, true, (227727/500000)⟩, ⟨178, true, (353171/1000000)⟩, ⟨489, true, (357651/1000000)⟩, ⟨149, true, (158577/500000)⟩, ⟨148, true, (85153/200000)⟩, ⟨145, true, (28131/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨15, true, (55453/500000)⟩, ⟨28, true, (15133/125000)⟩, ⟨189, true, (227727/500000)⟩, ⟨178, true, (353171/1000000)⟩, ⟨489, true, (357651/1000000)⟩, ⟨149, true, (158577/500000)⟩, ⟨148, true, (85153/200000)⟩, ⟨145, true, (28131/100000)⟩, ⟨139, true, (8909/20000)⟩, ⟨359, true, (363881/1000000)⟩, ⟨349, true, (399841/1000000)⟩, ⟨259, true, (337897/1000000)⟩, ⟨239, true, (409857/1000000)⟩, ⟨237, true, (71769/200000)⟩, ⟨56, true, (12919/40000)⟩, ⟨37, true, (414783/1000000)⟩, ⟨25, true, (417963/1000000)⟩, ⟨689, false, (310307/1000000)⟩, ⟨156, false, (503831/1000000)⟩, ⟨346, false, (363903/1000000)⟩, ⟨56, false, (250143/500000)⟩, ⟨578, true, (172163/1000000)⟩, ⟨478, true, (171651/1000000)⟩, ⟨17, true, (105483/1000000)⟩, ⟨67, true, (5479/40000)⟩, ⟨678, true, (131997/1000000)⟩, ⟨568, true, (117053/500000)⟩, ⟨468, true, (186383/1000000)⟩, ⟨368, true, (48421/500000)⟩, ⟨179, true, (65577/500000)⟩, ⟨169, true, (112741/500000)⟩, ⟨168, false, (270291/1000000)⟩, ⟨167, true, (64087/500000)⟩, ⟨134, false, (143763/200000)⟩, ⟨123, true, (23051/125000)⟩, ⟨59, true, (35581/250000)⟩, ⟨469, true, (146099/500000)⟩, ⟨379, true, (107279/1000000)⟩, ⟨234, true, (23051/125000)⟩, ⟨356, true, (46899/250000)⟩, ⟨128, true, (41241/200000)⟩, ⟨358, true, (27259/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25, 26, 29, 30, 31, 32, 33, 35, 37, 39, 40, 43, 44, 45, 46, 50, 52, 54, 55, 59, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 7, [90, 41, 88, 83, 54], ⟨38, true, (12417/125000)⟩⟩, ⟨.polynomial 90, [35, 42, 84, 74, 55], ⟨138, true, (112593/1000000)⟩⟩, ⟨.polynomial 91, [78, 0, 76, 75, 35], ⟨358, true, (109227/1000000)⟩⟩, ⟨.polynomial 92, [77, 75, 13, 31, 22], ⟨389, true, (130173/1000000)⟩⟩, ⟨.polynomial 110, [42, 10, 86, 78, 37], ⟨248, true, (172557/1000000)⟩⟩, ⟨.polynomial 123, [93, 70, 91, 44, 25], ⟨357, true, (163883/1000000)⟩⟩, ⟨.polynomial 111, [6, 27, 92, 73, 61], ⟨157, true, (47719/500000)⟩⟩, ⟨.polynomial 12, [93, 33, 92, 72, 27], ⟨578, true, (172529/1000000)⟩⟩]
def state59 : List Endpoint := [⟨578, true, (172529/1000000)⟩, ⟨157, true, (47719/500000)⟩, ⟨357, true, (163883/1000000)⟩, ⟨248, true, (172557/1000000)⟩, ⟨389, true, (130173/1000000)⟩, ⟨358, true, (109227/1000000)⟩, ⟨138, true, (112593/1000000)⟩, ⟨38, true, (12417/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 117, [97, 16, 92, 42, 59], ⟨13, true, (120743/1000000)⟩⟩, ⟨.polynomial 13, [98, 14, 93, 91, 60], ⟨14, true, (19329/125000)⟩⟩, ⟨.polynomial 112, [99, 12, 94, 50, 61], ⟨18, true, (126839/1000000)⟩⟩, ⟨.polynomial 118, [45, 96, 9, 27, 94, 11, 68], ⟨128, true, (211613/1000000)⟩⟩, ⟨.polynomial 120, [25, 47, 49, 28, 24, 98, 69], ⟨279, true, (30603/200000)⟩⟩, ⟨.polynomial 23, [75, 101, 41, 13, 11, 27, 68], ⟨136, true, (63701/500000)⟩⟩, ⟨.polynomial 27, [20, 86, 18, 0, 19, 42, 57], ⟨346, true, (33587/200000)⟩⟩, ⟨.polynomial 100, [94, 17, 79, 3, 26, 77, 60], ⟨269, true, (31969/200000)⟩⟩]
def state60 : List Endpoint := [⟨269, true, (31969/200000)⟩, ⟨346, true, (33587/200000)⟩, ⟨136, true, (63701/500000)⟩, ⟨279, true, (30603/200000)⟩, ⟨128, true, (211613/1000000)⟩, ⟨18, true, (126839/1000000)⟩, ⟨14, true, (19329/125000)⟩, ⟨13, true, (120743/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 37, [80, 14, 88, 83, 25, 78, 59], ⟨356, true, (18811/100000)⟩⟩, ⟨.polynomial 119, [24, 42, 23, 82, 87, 49, 62], ⟨467, true, (26671/250000)⟩⟩, ⟨.polynomial 42, [106, 80, 18, 46, 9, 44, 68], ⟨68, true, (118219/1000000)⟩⟩, ⟨.polynomial 102, [93, 3, 14, 91, 102, 55, 36], ⟨234, true, (93597/500000)⟩⟩, ⟨.polynomial 121, [87, 92, 18, 84, 17, 50, 70], ⟨689, true, (137667/1000000)⟩⟩, ⟨.polynomial 44, [94, 81, 19, 84, 18, 50, 66], ⟨379, true, (21503/200000)⟩⟩, ⟨.polynomial 49, [46, 3, 47], ⟨78, true, (387191/1000000)⟩⟩, ⟨.polynomial 103, [104, 100, 5], ⟨247, true, (73171/250000)⟩⟩]
def state61 : List Endpoint := [⟨247, true, (73171/250000)⟩, ⟨78, true, (387191/1000000)⟩, ⟨379, true, (21503/200000)⟩, ⟨689, true, (137667/1000000)⟩, ⟨234, true, (93597/500000)⟩, ⟨68, true, (118219/1000000)⟩, ⟨467, true, (26671/250000)⟩, ⟨356, true, (18811/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 52, [102, 11, 87], ⟨259, true, (67803/200000)⟩⟩, ⟨.polynomial 116, [96, 94, 18], ⟨145, true, (140719/500000)⟩⟩, ⟨.polynomial 57, [8, 94, 87], ⟨469, true, (73171/250000)⟩⟩, ⟨.polynomial 59, [20, 92, 59], ⟨156, true, (79153/250000)⟩⟩, ⟨.polynomial 61, [20, 91, 88], ⟨589, true, (358529/1000000)⟩⟩, ⟨.polynomial 63, [91, 59, 8], ⟨189, true, (456149/1000000)⟩⟩, ⟨.polynomial 64, [3, 77], ⟨146, true, (1173/8000)⟩⟩, ⟨.polynomial 104, [95, 51], ⟨59, true, (71279/500000)⟩⟩]
def state62 : List Endpoint := [⟨59, true, (71279/500000)⟩, ⟨146, true, (1173/8000)⟩, ⟨189, true, (456149/1000000)⟩, ⟨589, true, (358529/1000000)⟩, ⟨156, true, (79153/250000)⟩, ⟨469, true, (73171/250000)⟩, ⟨145, true, (140719/500000)⟩, ⟨259, true, (67803/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [12], ⟨123, true, (93597/500000)⟩⟩, ⟨.polynomial 68, [7], ⟨134, false, (359281/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [91, 28, 120, 49, 93, 14, 87], ⟨247, false, (298397/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [91, 62, 16, 122, 58, 104, 38], ⟨167, true, (12839/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [56, 101, 60, 122, 124, 19], ⟨357, true, (81989/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [57, 102, 61, 123, 26, 82, 68], ⟨178, false, (8573/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [93, 64, 19, 52, 27, 83], ⟨168, false, (268831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [94, 65, 20, 53, 123, 105, 9], ⟨169, true, (226839/1000000)⟩⟩]
def state63 : List Endpoint := [⟨169, true, (226839/1000000)⟩, ⟨168, false, (268831/1000000)⟩, ⟨178, false, (8573/15625)⟩, ⟨357, true, (81989/500000)⟩, ⟨167, true, (12839/100000)⟩, ⟨247, false, (298397/500000)⟩, ⟨134, false, (359281/500000)⟩, ⟨123, true, (93597/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨169, true, (226839/1000000)⟩, ⟨168, false, (268831/1000000)⟩, ⟨178, false, (8573/15625)⟩, ⟨357, true, (81989/500000)⟩, ⟨167, true, (12839/100000)⟩, ⟨247, false, (298397/500000)⟩, ⟨134, false, (359281/500000)⟩, ⟨123, true, (93597/500000)⟩, ⟨59, true, (71279/500000)⟩, ⟨146, true, (1173/8000)⟩, ⟨189, true, (456149/1000000)⟩, ⟨589, true, (358529/1000000)⟩, ⟨156, true, (79153/250000)⟩, ⟨469, true, (73171/250000)⟩, ⟨259, true, (67803/200000)⟩, ⟨247, true, (73171/250000)⟩, ⟨78, true, (387191/1000000)⟩, ⟨379, true, (21503/200000)⟩, ⟨689, true, (137667/1000000)⟩, ⟨234, true, (93597/500000)⟩, ⟨467, true, (26671/250000)⟩, ⟨356, true, (18811/100000)⟩, ⟨269, true, (31969/200000)⟩, ⟨346, true, (33587/200000)⟩, ⟨136, true, (63701/500000)⟩, ⟨279, true, (30603/200000)⟩, ⟨128, true, (211613/1000000)⟩, ⟨18, true, (126839/1000000)⟩, ⟨14, true, (19329/125000)⟩, ⟨13, true, (120743/1000000)⟩, ⟨578, true, (172529/1000000)⟩, ⟨389, true, (130173/1000000)⟩, ⟨358, true, (109227/1000000)⟩, ⟨38, true, (12417/125000)⟩, ⟨15, true, (55453/500000)⟩, ⟨28, true, (15133/125000)⟩, ⟨178, true, (353171/1000000)⟩, ⟨489, true, (357651/1000000)⟩, ⟨148, true, (85153/200000)⟩, ⟨237, true, (71769/200000)⟩, ⟨56, true, (12919/40000)⟩, ⟨25, true, (417963/1000000)⟩, ⟨156, false, (503831/1000000)⟩, ⟨478, true, (171651/1000000)⟩, ⟨17, true, (105483/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 37, 39, 40, 41, 43, 44, 46, 53, 54, 56, 58, 62, 63, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [58, 30, 16, 89, 34, 70], ⟨157, true, (23871/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [59, 31, 17, 90, 88, 70, 11], ⟨179, true, (65769/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [7, 22, 82, 86, 94, 30, 46], ⟨16, true, (104549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [58, 16, 25, 87, 89, 80, 34], ⟨368, true, (48473/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 75, 29, 19, 90, 81, 35], ⟨378, true, (105421/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 5, 80, 29, 82, 43, 42], ⟨468, true, (187013/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [58, 6, 81, 30, 38, 76, 17], ⟨568, true, (23447/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [59, 7, 82, 31, 2, 43, 70], ⟨678, true, (132273/1000000)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (132273/1000000)⟩, ⟨568, true, (23447/100000)⟩, ⟨468, true, (187013/1000000)⟩, ⟨378, true, (105421/1000000)⟩, ⟨368, true, (48473/500000)⟩, ⟨16, true, (104549/1000000)⟩, ⟨179, true, (65769/500000)⟩, ⟨157, true, (23871/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 7, 80, 82, 98, 48, 5], ⟨67, true, (68499/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [58, 72, 80, 52, 37, 36, 96], ⟨17, true, (105851/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [52, 14, 78, 9, 89, 88, 33], ⟨347, true, (199849/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [53, 15, 79, 10, 84, 49, 5], ⟨478, true, (2153/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [54, 16, 80, 11, 82, 5], ⟨578, true, (86269/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [61, 78, 6, 25, 104, 42, 46], ⟨36, true, (42983/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [62, 79, 7, 26, 48, 72], ⟨56, false, (499679/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [63, 80, 8, 27, 60, 21, 92], ⟨346, false, (181579/500000)⟩⟩]
def state65 : List Endpoint := [⟨346, false, (181579/500000)⟩, ⟨56, false, (499679/1000000)⟩, ⟨36, true, (42983/250000)⟩, ⟨578, true, (86269/500000)⟩, ⟨478, true, (2153/12500)⟩, ⟨347, true, (199849/1000000)⟩, ⟨17, true, (105851/1000000)⟩, ⟨67, true, (68499/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [64, 81, 9, 28, 64], ⟨156, false, (503467/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [65, 82, 10, 29, 28, 63], ⟨689, false, (38717/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [66, 54, 5, 17, 59, 110, 53], ⟨27, true, (234343/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 82, 85, 6, 40, 15, 94], ⟨367, true, (10649/100000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [22, 12, 85, 24, 27, 59, 106], ⟨236, true, (2512/15625)⟩⟩, ⟨.polynomial 70, [2, 110, 102], ⟨25, true, (420343/1000000)⟩⟩, ⟨.polynomial 71, [8, 13, 2], ⟨37, true, (20771/50000)⟩⟩, ⟨.polynomial 72, [112, 14, 91], ⟨56, true, (161499/500000)⟩⟩]
def state66 : List Endpoint := [⟨56, true, (161499/500000)⟩, ⟨37, true, (20771/50000)⟩, ⟨25, true, (420343/1000000)⟩, ⟨236, true, (2512/15625)⟩, ⟨367, true, (10649/100000)⟩, ⟨27, true, (234343/1000000)⟩, ⟨689, false, (38717/125000)⟩, ⟨156, false, (503467/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 74, [3, 104, 4], ⟨237, true, (180129/500000)⟩⟩, ⟨.polynomial 75, [4, 47, 100], ⟨239, true, (413613/1000000)⟩⟩, ⟨.polynomial 0, [15, 43, 97], ⟨349, true, (100091/250000)⟩⟩, ⟨.polynomial 79, [30, 44, 93], ⟨359, true, (364493/1000000)⟩⟩, ⟨.polynomial 81, [52, 103, 28], ⟨139, true, (447241/1000000)⟩⟩, ⟨.polynomial 108, [103, 101, 28], ⟨145, true, (70371/250000)⟩⟩, ⟨.polynomial 82, [39, 24, 95], ⟨148, true, (213319/500000)⟩⟩, ⟨.polynomial 1, [103, 102, 29], ⟨149, true, (158769/500000)⟩⟩]
def state67 : List Endpoint := [⟨149, true, (158769/500000)⟩, ⟨148, true, (213319/500000)⟩, ⟨145, true, (70371/250000)⟩, ⟨139, true, (447241/1000000)⟩, ⟨359, true, (364493/1000000)⟩, ⟨349, true, (100091/250000)⟩, ⟨239, true, (413613/1000000)⟩, ⟨237, true, (180129/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨149, true, (158769/500000)⟩, ⟨148, true, (213319/500000)⟩, ⟨145, true, (70371/250000)⟩, ⟨139, true, (447241/1000000)⟩, ⟨359, true, (364493/1000000)⟩, ⟨349, true, (100091/250000)⟩, ⟨239, true, (413613/1000000)⟩, ⟨237, true, (180129/500000)⟩, ⟨56, true, (161499/500000)⟩, ⟨37, true, (20771/50000)⟩, ⟨25, true, (420343/1000000)⟩, ⟨689, false, (38717/125000)⟩, ⟨156, false, (503467/1000000)⟩, ⟨346, false, (181579/500000)⟩, ⟨56, false, (499679/1000000)⟩, ⟨578, true, (86269/500000)⟩, ⟨478, true, (2153/12500)⟩, ⟨17, true, (105851/1000000)⟩, ⟨67, true, (68499/500000)⟩, ⟨678, true, (132273/1000000)⟩, ⟨568, true, (23447/100000)⟩, ⟨468, true, (187013/1000000)⟩, ⟨368, true, (48473/500000)⟩, ⟨179, true, (65769/500000)⟩, ⟨169, true, (226839/1000000)⟩, ⟨168, false, (268831/1000000)⟩, ⟨167, true, (12839/100000)⟩, ⟨134, false, (359281/500000)⟩, ⟨123, true, (93597/500000)⟩, ⟨59, true, (71279/500000)⟩, ⟨469, true, (73171/250000)⟩, ⟨259, true, (67803/200000)⟩, ⟨379, true, (21503/200000)⟩, ⟨689, true, (137667/1000000)⟩, ⟨234, true, (93597/500000)⟩, ⟨356, true, (18811/100000)⟩, ⟨128, true, (211613/1000000)⟩, ⟨358, true, (109227/1000000)⟩, ⟨38, true, (12417/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 28, 30, 32, 33, 36, 38, 39, 40, 45, 46, 49, 50, 51, 53, 58, 64, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 83, [16, 65, 57], ⟨489, true, (2239/6250)⟩⟩, ⟨.polynomial 86, [27, 60, 20], ⟨178, true, (353663/1000000)⟩⟩, ⟨.polynomial 87, [61, 26, 35], ⟨189, true, (228753/500000)⟩⟩, ⟨.polynomial 3, [90, 85, 13, 41, 57], ⟨28, true, (30339/250000)⟩⟩, ⟨.polynomial 122, [14, 85, 90, 33, 59], ⟨15, true, (1741/15625)⟩⟩, ⟨.polynomial 7, [92, 42, 90, 85, 56], ⟨38, true, (621/6250)⟩⟩, ⟨.polynomial 90, [34, 43, 86, 76, 57], ⟨138, true, (22609/200000)⟩⟩, ⟨.polynomial 91, [80, 0, 78, 77, 34], ⟨358, true, (109343/1000000)⟩⟩]
def state68 : List Endpoint := [⟨358, true, (109343/1000000)⟩, ⟨138, true, (22609/200000)⟩, ⟨38, true, (621/6250)⟩, ⟨15, true, (1741/15625)⟩, ⟨28, true, (30339/250000)⟩, ⟨189, true, (228753/500000)⟩, ⟨178, true, (353663/1000000)⟩, ⟨489, true, (2239/6250)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 92, [79, 77, 13, 30, 21], ⟨389, true, (65347/500000)⟩⟩, ⟨.polynomial 110, [43, 10, 88, 80, 36], ⟨248, true, (5453/31250)⟩⟩, ⟨.polynomial 123, [95, 72, 93, 45, 24], ⟨357, true, (164177/1000000)⟩⟩, ⟨.polynomial 111, [6, 26, 94, 75, 63], ⟨157, true, (95587/1000000)⟩⟩, ⟨.polynomial 12, [95, 32, 94, 74, 26], ⟨578, true, (86403/500000)⟩⟩, ⟨.polynomial 117, [99, 16, 94, 41, 61], ⟨13, true, (6081/50000)⟩⟩, ⟨.polynomial 13, [100, 14, 95, 93, 62], ⟨14, true, (77353/500000)⟩⟩, ⟨.polynomial 112, [101, 12, 96, 51, 63], ⟨18, true, (128269/1000000)⟩⟩]
def state69 : List Endpoint := [⟨18, true, (128269/1000000)⟩, ⟨14, true, (77353/500000)⟩, ⟨13, true, (6081/50000)⟩, ⟨578, true, (86403/500000)⟩, ⟨157, true, (95587/1000000)⟩, ⟨357, true, (164177/1000000)⟩, ⟨248, true, (5453/31250)⟩, ⟨389, true, (65347/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 118, [44, 98, 9, 26, 96, 11, 70], ⟨128, true, (107199/500000)⟩⟩, ⟨.polynomial 120, [24, 46, 49, 27, 23, 100, 71], ⟨279, true, (30829/200000)⟩⟩, ⟨.polynomial 23, [77, 103, 40, 13, 11, 26, 70], ⟨136, true, (63821/500000)⟩⟩, ⟨.polynomial 27, [20, 88, 18, 0, 19, 41, 59], ⟨346, true, (42097/250000)⟩⟩, ⟨.polynomial 100, [96, 17, 81, 3, 51, 79, 62], ⟨269, true, (32227/200000)⟩⟩, ⟨.polynomial 37, [82, 14, 90, 85, 25, 80, 61], ⟨356, true, (1507/8000)⟩⟩, ⟨.polynomial 119, [24, 41, 23, 84, 89, 48, 64], ⟨467, true, (106927/1000000)⟩⟩, ⟨.polynomial 42, [108, 82, 18, 45, 9, 43, 70], ⟨68, true, (59287/500000)⟩⟩]
def state70 : List Endpoint := [⟨68, true, (59287/500000)⟩, ⟨467, true, (106927/1000000)⟩, ⟨356, true, (1507/8000)⟩, ⟨269, true, (32227/200000)⟩, ⟨346, true, (42097/250000)⟩, ⟨136, true, (63821/500000)⟩, ⟨279, true, (30829/200000)⟩, ⟨128, true, (107199/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 102, [95, 3, 14, 93, 104, 54, 35], ⟨234, true, (37731/200000)⟩⟩, ⟨.polynomial 121, [89, 94, 18, 86, 17, 49, 72], ⟨689, true, (138011/1000000)⟩⟩, ⟨.polynomial 44, [96, 83, 19, 86, 18, 49, 68], ⟨379, true, (21527/200000)⟩⟩, ⟨.polynomial 49, [45, 3, 46], ⟨78, true, (77569/200000)⟩⟩, ⟨.polynomial 103, [106, 102, 5], ⟨247, true, (292927/1000000)⟩⟩, ⟨.polynomial 52, [104, 11, 89], ⟨259, true, (68029/200000)⟩⟩, ⟨.polynomial 116, [98, 96, 18], ⟨145, true, (281587/1000000)⟩⟩, ⟨.polynomial 57, [8, 96, 89], ⟨469, true, (292927/1000000)⟩⟩]
def state71 : List Endpoint := [⟨469, true, (292927/1000000)⟩, ⟨145, true, (281587/1000000)⟩, ⟨259, true, (68029/200000)⟩, ⟨247, true, (292927/1000000)⟩, ⟨78, true, (77569/200000)⟩, ⟨379, true, (21527/200000)⟩, ⟨689, true, (138011/1000000)⟩, ⟨234, true, (37731/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [20, 94, 58], ⟨156, true, (316977/1000000)⟩⟩, ⟨.polynomial 61, [20, 93, 90], ⟨589, true, (179403/500000)⟩⟩, ⟨.polynomial 63, [93, 58, 8], ⟨189, true, (9157/20000)⟩⟩, ⟨.polynomial 64, [3, 79], ⟨146, true, (146747/1000000)⟩⟩, ⟨.polynomial 104, [97, 50], ⟨59, true, (142723/1000000)⟩⟩, ⟨.polynomial 66, [12], ⟨123, true, (37731/200000)⟩⟩, ⟨.polynomial 68, [7], ⟨134, false, (718413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [93, 28, 122, 48, 95, 14, 89], ⟨247, false, (298319/500000)⟩⟩]
def state72 : List Endpoint := [⟨247, false, (298319/500000)⟩, ⟨134, false, (718413/1000000)⟩, ⟨123, true, (37731/200000)⟩, ⟨59, true, (142723/1000000)⟩, ⟨146, true, (146747/1000000)⟩, ⟨189, true, (9157/20000)⟩, ⟨589, true, (179403/500000)⟩, ⟨156, true, (316977/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨247, false, (298319/500000)⟩, ⟨134, false, (718413/1000000)⟩, ⟨123, true, (37731/200000)⟩, ⟨59, true, (142723/1000000)⟩, ⟨146, true, (146747/1000000)⟩, ⟨189, true, (9157/20000)⟩, ⟨589, true, (179403/500000)⟩, ⟨156, true, (316977/1000000)⟩, ⟨469, true, (292927/1000000)⟩, ⟨259, true, (68029/200000)⟩, ⟨247, true, (292927/1000000)⟩, ⟨78, true, (77569/200000)⟩, ⟨379, true, (21527/200000)⟩, ⟨689, true, (138011/1000000)⟩, ⟨234, true, (37731/200000)⟩, ⟨68, true, (59287/500000)⟩, ⟨467, true, (106927/1000000)⟩, ⟨356, true, (1507/8000)⟩, ⟨269, true, (32227/200000)⟩, ⟨346, true, (42097/250000)⟩, ⟨136, true, (63821/500000)⟩, ⟨279, true, (30829/200000)⟩, ⟨128, true, (107199/500000)⟩, ⟨18, true, (128269/1000000)⟩, ⟨14, true, (77353/500000)⟩, ⟨13, true, (6081/50000)⟩, ⟨578, true, (86403/500000)⟩, ⟨389, true, (65347/500000)⟩, ⟨358, true, (109343/1000000)⟩, ⟨38, true, (621/6250)⟩, ⟨15, true, (1741/15625)⟩, ⟨28, true, (30339/250000)⟩, ⟨178, true, (353663/1000000)⟩, ⟨489, true, (2239/6250)⟩, ⟨148, true, (213319/500000)⟩, ⟨237, true, (180129/500000)⟩, ⟨56, true, (161499/500000)⟩, ⟨25, true, (420343/1000000)⟩, ⟨156, false, (503467/1000000)⟩, ⟨56, false, (499679/1000000)⟩, ⟨478, true, (2153/12500)⟩, ⟨17, true, (105851/1000000)⟩, ⟨67, true, (68499/500000)⟩, ⟨568, true, (23447/100000)⟩, ⟨468, true, (187013/1000000)⟩, ⟨168, false, (268831/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 34, 35, 36, 38, 39, 41, 47, 48, 50, 52, 54, 56, 57, 58, 60, 61, 65, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [60, 44, 15, 91, 41, 73, 32], ⟨167, true, (128553/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [40, 70, 43, 91, 93, 18], ⟨357, true, (164227/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [41, 71, 44, 92, 25, 51, 47], ⟨178, false, (547791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [62, 46, 18, 39, 26, 52], ⟨168, false, (268029/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 47, 19, 40, 92, 74, 9], ⟨169, true, (9099/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [64, 31, 16, 95, 35, 76], ⟨157, true, (95621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 32, 17, 96, 94, 76, 11], ⟨179, true, (131719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [7, 23, 88, 92, 100, 31, 48], ⟨16, true, (104621/1000000)⟩⟩]
def state73 : List Endpoint := [⟨16, true, (104621/1000000)⟩, ⟨179, true, (131719/1000000)⟩, ⟨157, true, (95621/1000000)⟩, ⟨169, true, (9099/40000)⟩, ⟨168, false, (268029/1000000)⟩, ⟨178, false, (547791/1000000)⟩, ⟨357, true, (164227/1000000)⟩, ⟨167, true, (128553/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 16, 26, 93, 95, 86, 35], ⟨368, true, (48501/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 81, 30, 19, 96, 87, 36], ⟨378, true, (21121/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [63, 5, 86, 30, 88, 44, 43], ⟨468, true, (46833/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [64, 6, 87, 31, 39, 82, 17], ⟨568, true, (3667/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [65, 7, 88, 32, 2, 44, 76], ⟨678, true, (33103/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 7, 86, 88, 104, 49, 5], ⟨67, true, (17127/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [64, 78, 86, 54, 38, 37, 102], ⟨17, true, (106053/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [53, 14, 84, 9, 95, 94, 34], ⟨347, true, (100001/500000)⟩⟩]
def state74 : List Endpoint := [⟨347, true, (100001/500000)⟩, ⟨17, true, (106053/1000000)⟩, ⟨67, true, (17127/125000)⟩, ⟨678, true, (33103/250000)⟩, ⟨568, true, (3667/15625)⟩, ⟨468, true, (46833/250000)⟩, ⟨378, true, (21121/200000)⟩, ⟨368, true, (48501/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [54, 15, 85, 10, 90, 50, 5], ⟨478, true, (34509/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [66, 83, 5, 24, 109, 42, 46], ⟨36, true, (861/5000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [67, 84, 6, 25, 48, 77], ⟨56, false, (249637/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [68, 85, 7, 26, 65, 20, 97], ⟨346, false, (181363/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [69, 86, 8, 27, 69], ⟨156, false, (503249/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [70, 87, 9, 28, 27, 68], ⟨689, false, (154701/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [71, 54, 48, 16, 59, 115, 53], ⟨27, true, (117793/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [71, 87, 90, 49, 40, 14, 99], ⟨367, true, (53267/500000)⟩⟩]
def state75 : List Endpoint := [⟨367, true, (53267/500000)⟩, ⟨27, true, (117793/500000)⟩, ⟨689, false, (154701/500000)⟩, ⟨156, false, (503249/1000000)⟩, ⟨346, false, (181363/500000)⟩, ⟨56, false, (249637/500000)⟩, ⟨36, true, (861/5000)⟩, ⟨478, true, (34509/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [21, 11, 90, 23, 26, 59, 111], ⟨236, true, (80747/500000)⟩⟩, ⟨.polynomial 70, [2, 115, 107], ⟨25, true, (210793/500000)⟩⟩, ⟨.polynomial 71, [8, 12, 2], ⟨37, true, (1663/4000)⟩⟩, ⟨.polynomial 72, [117, 13, 96], ⟨56, true, (40377/125000)⟩⟩, ⟨.polynomial 74, [3, 109, 4], ⟨237, true, (90257/250000)⟩⟩, ⟨.polynomial 75, [4, 47, 105], ⟨239, true, (415629/1000000)⟩⟩, ⟨.polynomial 0, [14, 42, 102], ⟨349, true, (400637/1000000)⟩⟩, ⟨.polynomial 79, [29, 43, 98], ⟨359, true, (182431/500000)⟩⟩]
def state76 : List Endpoint := [⟨359, true, (182431/500000)⟩, ⟨349, true, (400637/1000000)⟩, ⟨239, true, (415629/1000000)⟩, ⟨237, true, (90257/250000)⟩, ⟨56, true, (40377/125000)⟩, ⟨37, true, (1663/4000)⟩, ⟨25, true, (210793/500000)⟩, ⟨236, true, (80747/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨359, true, (182431/500000)⟩, ⟨349, true, (400637/1000000)⟩, ⟨239, true, (415629/1000000)⟩, ⟨237, true, (90257/250000)⟩, ⟨56, true, (40377/125000)⟩, ⟨37, true, (1663/4000)⟩, ⟨25, true, (210793/500000)⟩, ⟨689, false, (154701/500000)⟩, ⟨156, false, (503249/1000000)⟩, ⟨346, false, (181363/500000)⟩, ⟨56, false, (249637/500000)⟩, ⟨478, true, (34509/200000)⟩, ⟨17, true, (106053/1000000)⟩, ⟨67, true, (17127/125000)⟩, ⟨678, true, (33103/250000)⟩, ⟨568, true, (3667/15625)⟩, ⟨468, true, (46833/250000)⟩, ⟨368, true, (48501/500000)⟩, ⟨179, true, (131719/1000000)⟩, ⟨157, true, (95621/1000000)⟩, ⟨169, true, (9099/40000)⟩, ⟨168, false, (268029/1000000)⟩, ⟨167, true, (128553/1000000)⟩, ⟨134, false, (718413/1000000)⟩, ⟨123, true, (37731/200000)⟩, ⟨59, true, (142723/1000000)⟩, ⟨146, true, (146747/1000000)⟩, ⟨469, true, (292927/1000000)⟩, ⟨259, true, (68029/200000)⟩, ⟨379, true, (21527/200000)⟩, ⟨689, true, (138011/1000000)⟩, ⟨234, true, (37731/200000)⟩, ⟨356, true, (1507/8000)⟩, ⟨136, true, (63821/500000)⟩, ⟨128, true, (107199/500000)⟩, ⟨578, true, (86403/500000)⟩, ⟨358, true, (109343/1000000)⟩, ⟨38, true, (621/6250)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨149, false, (510509/1000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 31, 33, 34, 35, 36, 40, 41, 44, 45, 46, 49, 52, 54, 58, 60, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 81, [33, 68, 20], ⟨139, true, (448117/1000000)⟩⟩, ⟨.polynomial 108, [68, 66, 20], ⟨145, true, (281621/1000000)⟩⟩, ⟨.polynomial 82, [28, 18, 60], ⟨148, true, (427079/1000000)⟩⟩, ⟨.polynomial 1, [68, 67, 21], ⟨149, true, (317719/1000000)⟩⟩, ⟨.polynomial 83, [15, 68, 60], ⟨489, true, (71709/200000)⟩⟩, ⟨.polynomial 86, [27, 63, 19], ⟨178, true, (70793/200000)⟩⟩, ⟨.polynomial 87, [64, 26, 36], ⟨189, true, (229243/500000)⟩⟩, ⟨.polynomial 3, [93, 88, 13, 44, 60], ⟨28, true, (121509/1000000)⟩⟩]
def state77 : List Endpoint := [⟨28, true, (121509/1000000)⟩, ⟨189, true, (229243/500000)⟩, ⟨178, true, (70793/200000)⟩, ⟨489, true, (71709/200000)⟩, ⟨149, true, (317719/1000000)⟩, ⟨148, true, (427079/1000000)⟩, ⟨145, true, (281621/1000000)⟩, ⟨139, true, (448117/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 122, [14, 88, 93, 33, 62], ⟨15, true, (55851/500000)⟩⟩, ⟨.polynomial 7, [95, 45, 93, 88, 59], ⟨38, true, (49687/500000)⟩⟩, ⟨.polynomial 90, [34, 46, 89, 79, 60], ⟨138, true, (56643/500000)⟩⟩, ⟨.polynomial 91, [83, 0, 81, 80, 34], ⟨358, true, (109407/1000000)⟩⟩, ⟨.polynomial 92, [82, 80, 13, 29, 21], ⟨389, true, (16373/125000)⟩⟩, ⟨.polynomial 110, [44, 10, 91, 83, 36], ⟨248, true, (43879/250000)⟩⟩, ⟨.polynomial 123, [98, 75, 96, 46, 24], ⟨357, true, (4109/25000)⟩⟩, ⟨.polynomial 111, [6, 50, 97, 78, 66], ⟨157, true, (23919/250000)⟩⟩]
def state78 : List Endpoint := [⟨157, true, (23919/250000)⟩, ⟨357, true, (4109/25000)⟩, ⟨248, true, (43879/250000)⟩, ⟨389, true, (16373/125000)⟩, ⟨358, true, (109407/1000000)⟩, ⟨138, true, (56643/500000)⟩, ⟨38, true, (49687/500000)⟩, ⟨15, true, (55851/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 12, [98, 31, 97, 77, 26], ⟨578, true, (172987/1000000)⟩⟩, ⟨.polynomial 117, [102, 16, 97, 41, 64], ⟨13, true, (30517/250000)⟩⟩, ⟨.polynomial 13, [103, 14, 98, 96, 65], ⟨14, true, (154741/1000000)⟩⟩, ⟨.polynomial 112, [104, 12, 99, 53, 66], ⟨18, true, (128991/1000000)⟩⟩, ⟨.polynomial 118, [44, 101, 9, 26, 99, 11, 73], ⟨128, true, (215861/1000000)⟩⟩, ⟨.polynomial 120, [24, 46, 50, 27, 23, 103, 74], ⟨279, true, (154763/1000000)⟩⟩, ⟨.polynomial 23, [80, 106, 39, 13, 11, 26, 73], ⟨136, true, (127771/1000000)⟩⟩, ⟨.polynomial 27, [20, 91, 18, 0, 19, 40, 62], ⟨346, true, (84311/500000)⟩⟩]
def state79 : List Endpoint := [⟨346, true, (84311/500000)⟩, ⟨136, true, (127771/1000000)⟩, ⟨279, true, (154763/1000000)⟩, ⟨128, true, (215861/1000000)⟩, ⟨18, true, (128991/1000000)⟩, ⟨14, true, (154741/1000000)⟩, ⟨13, true, (30517/250000)⟩, ⟨578, true, (172987/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 100, [99, 17, 84, 3, 52, 82, 65], ⟨269, true, (161863/1000000)⟩⟩, ⟨.polynomial 37, [85, 14, 93, 88, 25, 83, 64], ⟨356, true, (188523/1000000)⟩⟩, ⟨.polynomial 119, [24, 40, 23, 87, 92, 48, 67], ⟨467, true, (13383/125000)⟩⟩, ⟨.polynomial 42, [111, 85, 18, 44, 9, 42, 73], ⟨68, true, (59381/500000)⟩⟩, ⟨.polynomial 102, [98, 3, 14, 96, 107, 55, 35], ⟨234, true, (189457/1000000)⟩⟩, ⟨.polynomial 121, [92, 97, 18, 89, 17, 49, 75], ⟨689, true, (138183/1000000)⟩⟩, ⟨.polynomial 44, [99, 86, 19, 89, 18, 48, 71], ⟨379, true, (6731/62500)⟩⟩, ⟨.polynomial 49, [44, 3, 45], ⟨78, true, (38819/100000)⟩⟩]
def state80 : List Endpoint := [⟨78, true, (38819/100000)⟩, ⟨379, true, (6731/62500)⟩, ⟨689, true, (138183/1000000)⟩, ⟨234, true, (189457/1000000)⟩, ⟨68, true, (59381/500000)⟩, ⟨467, true, (13383/125000)⟩, ⟨356, true, (188523/1000000)⟩, ⟨269, true, (161863/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 103, [109, 105, 5], ⟨247, true, (36633/125000)⟩⟩, ⟨.polynomial 52, [107, 11, 92], ⟨259, true, (340763/1000000)⟩⟩, ⟨.polynomial 116, [101, 99, 18], ⟨145, true, (70419/250000)⟩⟩, ⟨.polynomial 57, [8, 99, 92], ⟨469, true, (36633/125000)⟩⟩, ⟨.polynomial 59, [20, 97, 58], ⟨156, true, (317229/1000000)⟩⟩, ⟨.polynomial 61, [20, 96, 93], ⟨589, true, (358987/1000000)⟩⟩, ⟨.polynomial 63, [96, 58, 8], ⟨189, true, (229329/500000)⟩⟩, ⟨.polynomial 64, [3, 82], ⟨146, true, (29363/200000)⟩⟩]
def state81 : List Endpoint := [⟨146, true, (29363/200000)⟩, ⟨189, true, (229329/500000)⟩, ⟨589, true, (358987/1000000)⟩, ⟨156, true, (317229/1000000)⟩, ⟨469, true, (36633/125000)⟩, ⟨145, true, (70419/250000)⟩, ⟨259, true, (340763/1000000)⟩, ⟨247, true, (36633/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨146, true, (29363/200000)⟩, ⟨189, true, (229329/500000)⟩, ⟨589, true, (358987/1000000)⟩, ⟨156, true, (317229/1000000)⟩, ⟨469, true, (36633/125000)⟩, ⟨145, true, (70419/250000)⟩, ⟨259, true, (340763/1000000)⟩, ⟨247, true, (36633/125000)⟩, ⟨78, true, (38819/100000)⟩, ⟨379, true, (6731/62500)⟩, ⟨689, true, (138183/1000000)⟩, ⟨234, true, (189457/1000000)⟩, ⟨68, true, (59381/500000)⟩, ⟨467, true, (13383/125000)⟩, ⟨356, true, (188523/1000000)⟩, ⟨269, true, (161863/1000000)⟩, ⟨346, true, (84311/500000)⟩, ⟨136, true, (127771/1000000)⟩, ⟨279, true, (154763/1000000)⟩, ⟨128, true, (215861/1000000)⟩, ⟨18, true, (128991/1000000)⟩, ⟨14, true, (154741/1000000)⟩, ⟨13, true, (30517/250000)⟩, ⟨578, true, (172987/1000000)⟩, ⟨357, true, (4109/25000)⟩, ⟨389, true, (16373/125000)⟩, ⟨358, true, (109407/1000000)⟩, ⟨38, true, (49687/500000)⟩, ⟨15, true, (55851/500000)⟩, ⟨28, true, (121509/1000000)⟩, ⟨178, true, (70793/200000)⟩, ⟨489, true, (71709/200000)⟩, ⟨148, true, (427079/1000000)⟩, ⟨237, true, (90257/250000)⟩, ⟨56, true, (40377/125000)⟩, ⟨37, true, (1663/4000)⟩, ⟨25, true, (210793/500000)⟩, ⟨156, false, (503249/1000000)⟩, ⟨56, false, (249637/500000)⟩, ⟨478, true, (34509/200000)⟩, ⟨17, true, (106053/1000000)⟩, ⟨67, true, (17127/125000)⟩, ⟨568, true, (3667/15625)⟩, ⟨468, true, (46833/250000)⟩, ⟨168, false, (268029/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨489, false, (345437817553/500000000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (489491/1000000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 32, 34, 35, 37, 43, 44, 45, 46, 48, 50, 51, 52, 53, 55, 56, 61, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 104, [66, 38], ⟨59, true, (71417/500000)⟩⟩, ⟨.polynomial 66, [12], ⟨123, true, (189457/1000000)⟩⟩, ⟨.polynomial 68, [7], ⟨134, false, (179581/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [62, 27, 91, 38, 64, 14, 58], ⟨247, false, (596553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [62, 47, 16, 93, 44, 75, 34], ⟨167, true, (128647/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [43, 72, 46, 93, 95, 19], ⟨357, true, (164387/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [44, 73, 47, 94, 26, 54, 50], ⟨178, false, (273639/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [64, 49, 19, 41, 27, 55], ⟨168, false, (13379/50000)⟩⟩]
def state82 : List Endpoint := [⟨168, false, (13379/50000)⟩, ⟨178, false, (273639/500000)⟩, ⟨357, true, (164387/1000000)⟩, ⟨167, true, (128647/1000000)⟩, ⟨247, false, (596553/1000000)⟩, ⟨134, false, (179581/250000)⟩, ⟨123, true, (189457/1000000)⟩, ⟨59, true, (71417/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [65, 50, 20, 42, 94, 76, 9], ⟨169, true, (227781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [66, 32, 17, 97, 37, 78], ⟨157, true, (95699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 33, 18, 98, 96, 78, 11], ⟨179, true, (26361/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [7, 24, 90, 94, 102, 32, 51], ⟨16, true, (5233/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [66, 16, 27, 95, 97, 88, 37], ⟨368, true, (12129/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 83, 31, 20, 98, 89, 38], ⟨378, true, (26427/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 5, 88, 31, 90, 46, 45], ⟨468, true, (93749/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [66, 6, 89, 32, 41, 84, 17], ⟨568, true, (234811/1000000)⟩⟩]
def state83 : List Endpoint := [⟨568, true, (234811/1000000)⟩, ⟨468, true, (93749/500000)⟩, ⟨378, true, (26427/250000)⟩, ⟨368, true, (12129/125000)⟩, ⟨16, true, (5233/50000)⟩, ⟨179, true, (26361/200000)⟩, ⟨157, true, (95699/1000000)⟩, ⟨169, true, (227781/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [67, 7, 90, 33, 2, 46, 78], ⟨678, true, (132493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 7, 88, 90, 106, 51, 5], ⟨67, true, (68513/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [67, 80, 88, 57, 39, 38, 104], ⟨17, true, (21231/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [56, 14, 86, 9, 97, 96, 35], ⟨347, true, (100043/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [57, 15, 87, 10, 92, 52, 5], ⟨478, true, (172707/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [69, 85, 5, 24, 111, 43, 48], ⟨36, true, (86169/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [70, 86, 6, 25, 50, 79], ⟨56, false, (499049/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [71, 87, 7, 26, 68, 20, 99], ⟨346, false, (72487/200000)⟩⟩]
def state84 : List Endpoint := [⟨346, false, (72487/200000)⟩, ⟨56, false, (499049/1000000)⟩, ⟨36, true, (86169/500000)⟩, ⟨478, true, (172707/1000000)⟩, ⟨347, true, (100043/500000)⟩, ⟨17, true, (21231/200000)⟩, ⟨67, true, (68513/500000)⟩, ⟨678, true, (132493/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [72, 88, 8, 27, 26, 70], ⟨689, false, (309173/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [73, 55, 48, 15, 61, 116, 54], ⟨27, true, (47251/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [73, 88, 91, 49, 40, 13, 100], ⟨367, true, (53279/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 10, 91, 22, 25, 60, 112], ⟨236, true, (80949/500000)⟩⟩, ⟨.polynomial 70, [2, 116, 108], ⟨25, true, (84451/200000)⟩⟩, ⟨.polynomial 71, [7, 11, 2], ⟨37, true, (207961/500000)⟩⟩, ⟨.polynomial 72, [118, 12, 97], ⟨56, true, (161513/500000)⟩⟩, ⟨.polynomial 74, [3, 110, 4], ⟨237, true, (22591/62500)⟩⟩]
def state85 : List Endpoint := [⟨237, true, (22591/62500)⟩, ⟨56, true, (161513/500000)⟩, ⟨37, true, (207961/500000)⟩, ⟨25, true, (84451/200000)⟩, ⟨236, true, (80949/500000)⟩, ⟨367, true, (53279/500000)⟩, ⟨27, true, (47251/200000)⟩, ⟨689, false, (309173/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨237, true, (22591/62500)⟩, ⟨56, true, (161513/500000)⟩, ⟨37, true, (207961/500000)⟩, ⟨25, true, (84451/200000)⟩, ⟨236, true, (80949/500000)⟩, ⟨689, false, (309173/1000000)⟩, ⟨346, false, (72487/200000)⟩, ⟨56, false, (499049/1000000)⟩, ⟨478, true, (172707/1000000)⟩, ⟨347, true, (100043/500000)⟩, ⟨17, true, (21231/200000)⟩, ⟨67, true, (68513/500000)⟩, ⟨678, true, (132493/1000000)⟩, ⟨568, true, (234811/1000000)⟩, ⟨468, true, (93749/500000)⟩, ⟨368, true, (12129/125000)⟩, ⟨179, true, (26361/200000)⟩, ⟨157, true, (95699/1000000)⟩, ⟨169, true, (227781/1000000)⟩, ⟨168, false, (13379/50000)⟩, ⟨357, true, (164387/1000000)⟩, ⟨167, true, (128647/1000000)⟩, ⟨134, false, (179581/250000)⟩, ⟨123, true, (189457/1000000)⟩, ⟨59, true, (71417/500000)⟩, ⟨146, true, (29363/200000)⟩, ⟨469, true, (36633/125000)⟩, ⟨259, true, (340763/1000000)⟩, ⟨379, true, (6731/62500)⟩, ⟨689, true, (138183/1000000)⟩, ⟨234, true, (189457/1000000)⟩, ⟨356, true, (188523/1000000)⟩, ⟨269, true, (161863/1000000)⟩, ⟨136, true, (127771/1000000)⟩, ⟨128, true, (215861/1000000)⟩, ⟨578, true, (172987/1000000)⟩, ⟨358, true, (109407/1000000)⟩, ⟨38, true, (49687/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (62047/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (489491/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 36, 38, 41, 42, 43, 46, 47, 49, 51, 55, 58, 59, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 75, [4, 32, 66], ⟨239, true, (416761/1000000)⟩⟩, ⟨.polynomial 0, [10, 29, 63], ⟨349, true, (200391/500000)⟩⟩, ⟨.polynomial 79, [22, 30, 59], ⟨359, true, (365083/1000000)⟩⟩, ⟨.polynomial 81, [36, 69, 21], ⟨139, true, (56069/125000)⟩⟩, ⟨.polynomial 108, [69, 67, 21], ⟨145, true, (281699/1000000)⟩⟩, ⟨.polynomial 82, [30, 19, 61], ⟨148, true, (427313/1000000)⟩⟩, ⟨.polynomial 1, [69, 68, 22], ⟨149, true, (63561/200000)⟩⟩, ⟨.polynomial 83, [15, 69, 61], ⟨489, true, (358707/1000000)⟩⟩]
def state86 : List Endpoint := [⟨489, true, (358707/1000000)⟩, ⟨149, true, (63561/200000)⟩, ⟨148, true, (427313/1000000)⟩, ⟨145, true, (281699/1000000)⟩, ⟨139, true, (56069/125000)⟩, ⟨359, true, (365083/1000000)⟩, ⟨349, true, (200391/500000)⟩, ⟨239, true, (416761/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 86, [29, 64, 20], ⟨178, true, (17707/50000)⟩⟩, ⟨.polynomial 87, [65, 27, 38], ⟨189, true, (114741/250000)⟩⟩, ⟨.polynomial 3, [93, 88, 13, 47, 61], ⟨28, true, (15199/125000)⟩⟩, ⟨.polynomial 122, [14, 88, 93, 35, 63], ⟨15, true, (111857/1000000)⟩⟩, ⟨.polynomial 90, [35, 48, 88, 79, 60], ⟨138, true, (113419/1000000)⟩⟩, ⟨.polynomial 91, [82, 0, 81, 80, 35], ⟨358, true, (27361/250000)⟩⟩, ⟨.polynomial 92, [82, 80, 12, 29, 20], ⟨389, true, (131161/1000000)⟩⟩, ⟨.polynomial 110, [45, 9, 90, 83, 37], ⟨248, true, (44019/250000)⟩⟩]
def state87 : List Endpoint := [⟨248, true, (44019/250000)⟩, ⟨389, true, (131161/1000000)⟩, ⟨358, true, (27361/250000)⟩, ⟨138, true, (113419/1000000)⟩, ⟨15, true, (111857/1000000)⟩, ⟨28, true, (15199/125000)⟩, ⟨189, true, (114741/250000)⟩, ⟨178, true, (17707/50000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 123, [97, 75, 95, 47, 23], ⟨357, true, (82231/500000)⟩⟩, ⟨.polynomial 111, [5, 52, 96, 78, 66], ⟨157, true, (9573/100000)⟩⟩, ⟨.polynomial 12, [97, 31, 96, 77, 25], ⟨578, true, (5409/31250)⟩⟩, ⟨.polynomial 117, [101, 15, 96, 42, 64], ⟨13, true, (24461/200000)⟩⟩, ⟨.polynomial 13, [102, 13, 97, 95, 65], ⟨14, true, (154757/1000000)⟩⟩, ⟨.polynomial 112, [103, 11, 98, 55, 66], ⟨18, true, (129363/1000000)⟩⟩, ⟨.polynomial 118, [45, 100, 9, 25, 98, 10, 73], ⟨128, true, (27083/125000)⟩⟩, ⟨.polynomial 120, [23, 47, 51, 26, 22, 102, 74], ⟨279, true, (15511/100000)⟩⟩]
def state88 : List Endpoint := [⟨279, true, (15511/100000)⟩, ⟨128, true, (27083/125000)⟩, ⟨18, true, (129363/1000000)⟩, ⟨14, true, (154757/1000000)⟩, ⟨13, true, (24461/200000)⟩, ⟨578, true, (5409/31250)⟩, ⟨157, true, (9573/100000)⟩, ⟨357, true, (82231/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 23, [80, 105, 39, 12, 11, 25, 73], ⟨136, true, (63921/500000)⟩⟩, ⟨.polynomial 100, [97, 15, 83, 2, 52, 81, 66], ⟨269, true, (32451/200000)⟩⟩, ⟨.polynomial 37, [84, 13, 92, 87, 23, 82, 65], ⟨356, true, (94303/500000)⟩⟩, ⟨.polynomial 119, [22, 39, 21, 86, 91, 48, 68], ⟨467, true, (107141/1000000)⟩⟩, ⟨.polynomial 42, [109, 84, 16, 43, 8, 41, 72], ⟨68, true, (7429/62500)⟩⟩, ⟨.polynomial 102, [97, 3, 13, 95, 105, 55, 34], ⟨234, true, (7597/40000)⟩⟩, ⟨.polynomial 121, [91, 96, 17, 88, 16, 48, 74], ⟨689, true, (69137/500000)⟩⟩, ⟨.polynomial 44, [98, 85, 18, 88, 17, 47, 72], ⟨379, true, (6733/62500)⟩⟩]
def state89 : List Endpoint := [⟨379, true, (6733/62500)⟩, ⟨689, true, (69137/500000)⟩, ⟨234, true, (7597/40000)⟩, ⟨68, true, (7429/62500)⟩, ⟨467, true, (107141/1000000)⟩, ⟨356, true, (94303/500000)⟩, ⟨269, true, (32451/200000)⟩, ⟨136, true, (63921/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨379, true, (6733/62500)⟩, ⟨689, true, (69137/500000)⟩, ⟨234, true, (7597/40000)⟩, ⟨68, true, (7429/62500)⟩, ⟨467, true, (107141/1000000)⟩, ⟨356, true, (94303/500000)⟩, ⟨269, true, (32451/200000)⟩, ⟨136, true, (63921/500000)⟩, ⟨279, true, (15511/100000)⟩, ⟨18, true, (129363/1000000)⟩, ⟨14, true, (154757/1000000)⟩, ⟨578, true, (5409/31250)⟩, ⟨157, true, (9573/100000)⟩, ⟨357, true, (82231/500000)⟩, ⟨389, true, (131161/1000000)⟩, ⟨358, true, (27361/250000)⟩, ⟨15, true, (111857/1000000)⟩, ⟨28, true, (15199/125000)⟩, ⟨178, true, (17707/50000)⟩, ⟨489, true, (358707/1000000)⟩, ⟨148, true, (427313/1000000)⟩, ⟨237, true, (22591/62500)⟩, ⟨56, true, (161513/500000)⟩, ⟨37, true, (207961/500000)⟩, ⟨25, true, (84451/200000)⟩, ⟨56, false, (499049/1000000)⟩, ⟨17, true, (21231/200000)⟩, ⟨67, true, (68513/500000)⟩, ⟨678, true, (132493/1000000)⟩, ⟨568, true, (234811/1000000)⟩, ⟨468, true, (93749/500000)⟩, ⟨169, true, (227781/1000000)⟩, ⟨168, false, (13379/50000)⟩, ⟨167, true, (128647/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨158, false, (12983381821/15625000000)⟩, ⟨145, false, (510509/1000000)⟩, ⟨139, false, (137564306141/200000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨249, false, (437953/500000)⟩, ⟨245, false, (689851939373/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨48, false, (374713/500000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 24, 26, 32, 33, 34, 35, 39, 42, 43, 44, 45, 46, 50, 51, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 115] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 49, [27, 3, 28], ⟨78, true, (388383/1000000)⟩⟩, ⟨.polynomial 103, [69, 65, 5], ⟨247, true, (293141/1000000)⟩⟩, ⟨.polynomial 57, [6, 60, 53], ⟨469, true, (293141/1000000)⟩⟩, ⟨.polynomial 59, [15, 58, 36], ⟨156, true, (317377/1000000)⟩⟩, ⟨.polynomial 61, [15, 57, 54], ⟨589, true, (22443/62500)⟩⟩, ⟨.polynomial 63, [57, 36, 6], ⟨189, true, (91811/200000)⟩⟩, ⟨.polynomial 104, [60, 31], ⟨59, true, (28579/200000)⟩⟩, ⟨.polynomial 66, [9], ⟨123, true, (7597/40000)⟩⟩]
def state90 : List Endpoint := [⟨123, true, (7597/40000)⟩, ⟨59, true, (28579/200000)⟩, ⟨189, true, (91811/200000)⟩, ⟨589, true, (22443/62500)⟩, ⟨156, true, (317377/1000000)⟩, ⟨469, true, (293141/1000000)⟩, ⟨247, true, (293141/1000000)⟩, ⟨78, true, (388383/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,4, true⟩, [55, 21, 79, 31, 57, 10, 51], ⟨247, false, (596503/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [55, 39, 12, 81, 35, 68, 27], ⟨167, true, (128697/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [35, 65, 37, 81, 83, 15], ⟨357, true, (164477/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [36, 66, 38, 82, 20, 48, 43], ⟨178, false, (546997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [57, 41, 15, 34, 82, 68, 6], ⟨169, true, (227931/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [58, 24, 12, 84, 29, 70], ⟨157, true, (95743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [59, 25, 13, 85, 84, 70, 8], ⟨179, true, (131847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [6, 19, 79, 83, 89, 25, 41], ⟨16, true, (104679/1000000)⟩⟩]
def state91 : List Endpoint := [⟨16, true, (104679/1000000)⟩, ⟨179, true, (131847/1000000)⟩, ⟨157, true, (95743/1000000)⟩, ⟨169, true, (227931/1000000)⟩, ⟨178, false, (546997/1000000)⟩, ⟨357, true, (164477/1000000)⟩, ⟨167, true, (128697/1000000)⟩, ⟨247, false, (596503/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [58, 13, 22, 84, 85, 79, 30], ⟨368, true, (97051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 75, 25, 15, 86, 80, 31], ⟨378, true, (105771/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 5, 79, 25, 81, 38, 37], ⟨468, true, (187587/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [58, 6, 80, 26, 34, 76, 14], ⟨568, true, (234881/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [59, 7, 81, 27, 2, 38, 70], ⟨678, true, (6627/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 7, 80, 81, 93, 43, 5], ⟨67, true, (137031/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [59, 74, 2, 18, 38, 67], ⟨56, false, (249461/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [60, 41, 34, 9, 47, 97, 40], ⟨27, true, (11831/50000)⟩⟩]
def state92 : List Endpoint := [⟨27, true, (11831/50000)⟩, ⟨56, false, (249461/500000)⟩, ⟨67, true, (137031/1000000)⟩, ⟨678, true, (6627/50000)⟩, ⟨568, true, (234881/1000000)⟩, ⟨468, true, (187587/1000000)⟩, ⟨378, true, (105771/1000000)⟩, ⟨368, true, (97051/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨27, true, (11831/50000)⟩, ⟨56, false, (249461/500000)⟩, ⟨67, true, (137031/1000000)⟩, ⟨678, true, (6627/50000)⟩, ⟨568, true, (234881/1000000)⟩, ⟨468, true, (187587/1000000)⟩, ⟨368, true, (97051/1000000)⟩, ⟨179, true, (131847/1000000)⟩, ⟨169, true, (227931/1000000)⟩, ⟨178, false, (546997/1000000)⟩, ⟨357, true, (164477/1000000)⟩, ⟨167, true, (128697/1000000)⟩, ⟨123, true, (7597/40000)⟩, ⟨59, true, (28579/200000)⟩, ⟨379, true, (6733/62500)⟩, ⟨356, true, (94303/500000)⟩, ⟨269, true, (32451/200000)⟩, ⟨136, true, (63921/500000)⟩, ⟨578, true, (5409/31250)⟩, ⟨358, true, (27361/250000)⟩, ⟨237, true, (22591/62500)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨589, false, (341423996493/500000000000)⟩, ⟨135, false, (437953/500000)⟩, ⟨129, false, (485135822781/1000000000000)⟩, ⟨235, false, (187953/250000)⟩, ⟨58, false, (219083745809/250000000000)⟩, ⟨35, false, (437953/500000)⟩, ⟨29, false, (469824045849/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 14, 16, 17, 24, 29, 30, 31, 35, 39, 45, 58, 59, 60, 64, 65, 68, 69, 71, 72, 74, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [23, 30, 32, 18, 15, 6, 38], ⟨367, true, (26643/250000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [10, 4, 32, 12, 13, 21, 46], ⟨236, true, (10133/62500)⟩⟩, ⟨.polynomial 70, [2, 49, 44], ⟨25, true, (21131/50000)⟩⟩, ⟨.polynomial 74, [1, 44, 2], ⟨237, true, (3617/10000)⟩⟩, ⟨.polynomial 75, [2, 20, 42], ⟨239, true, (417383/1000000)⟩⟩, ⟨.polynomial 79, [15, 19, 37], ⟨359, true, (73041/200000)⟩⟩, ⟨.polynomial 81, [23, 44, 14], ⟨139, true, (448773/1000000)⟩⟩, ⟨.polynomial 1, [44, 43, 14], ⟨149, true, (317847/1000000)⟩⟩]
def state93 : List Endpoint := [⟨149, true, (317847/1000000)⟩, ⟨139, true, (448773/1000000)⟩, ⟨359, true, (73041/200000)⟩, ⟨239, true, (417383/1000000)⟩, ⟨237, true, (3617/10000)⟩, ⟨25, true, (21131/50000)⟩, ⟨236, true, (10133/62500)⟩, ⟨367, true, (26643/250000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 122, [5, 54, 58, 21, 37], ⟨15, true, (111941/1000000)⟩⟩, ⟨.polynomial 90, [21, 28, 54, 48, 35], ⟨138, true, (14187/125000)⟩⟩, ⟨.polynomial 111, [1, 28, 57, 45, 37], ⟨157, true, (95759/1000000)⟩⟩, ⟨.polynomial 117, [61, 4, 57, 23, 36], ⟨13, true, (122437/1000000)⟩⟩, ⟨.polynomial 120, [8, 25, 26, 9, 7, 59, 40], ⟨279, true, (155301/1000000)⟩⟩, ⟨.polynomial 37, [46, 3, 51, 48, 7, 44, 35], ⟨356, true, (94327/500000)⟩⟩, ⟨.polynomial 42, [63, 45, 5, 20, 2, 18, 38], ⟨68, true, (118921/1000000)⟩⟩, ⟨.polynomial 47, [63, 0, 20], ⟨48, true, (99877/250000)⟩⟩]
def state94 : List Endpoint := [⟨48, true, (99877/250000)⟩, ⟨68, true, (118921/1000000)⟩, ⟨356, true, (94327/500000)⟩, ⟨279, true, (155301/1000000)⟩, ⟨13, true, (122437/1000000)⟩, ⟨157, true, (95759/1000000)⟩, ⟨138, true, (14187/125000)⟩, ⟨15, true, (111941/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨48, true, (99877/250000)⟩, ⟨356, true, (94327/500000)⟩, ⟨279, true, (155301/1000000)⟩, ⟨157, true, (95759/1000000)⟩, ⟨149, true, (317847/1000000)⟩, ⟨236, true, (10133/62500)⟩, ⟨56, false, (249461/500000)⟩, ⟨67, true, (137031/1000000)⟩, ⟨167, true, (128697/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 2, 3, 5, 8, 14, 17, 18, 27, 37, 47, 48, 50, 51, 53, 54, 56, 59, 60, 61, 62, 63, 65, 66, 67] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 50, [5, 17, 1], ⟨235, true, (221891/500000)⟩⟩, ⟨.polynomial 59, [4, 13, 9], ⟨156, true, (19841/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [8, 14, 9, 23, 24, 3], ⟨357, true, (10283/62500)⟩⟩]
def state95 : List Endpoint := [⟨357, true, (10283/62500)⟩, ⟨156, true, (19841/62500)⟩, ⟨235, true, (221891/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-99877/250000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-221891/500000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor7 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-317847/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-19841/62500),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-10283/62500),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-155301/1000000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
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
  · have he := hb (⟨48, true, (99877/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((99877/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (221891/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((221891/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (317847/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((317847/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (19841/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((19841/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (10283/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((10283/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (155301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((155301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((125377/1000000),(286227/500000)), ((64961/500000),(106787/250000)), ((572903/1000000),(2719/3125)), ((126999/250000),(841191/1000000)), ((262203/500000),(2719/3125)), ((126999/250000),(841191/1000000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((373101/500000),1), ((125369/1000000),(69121/250000)), ((64961/500000),(477311/1000000)), ((823381/1000000),1)]

def box0 : Box := [((123701/1000000),(575297/1000000)), ((62047/500000),(108031/250000)), ((141969/250000),(437953/500000)), ((251877/500000),(873093/1000000)), ((102961/200000),(437953/500000)), ((489491/1000000),(873093/1000000)), ((321221/1000000),(338821/500000)), ((138437/500000),(612551/1000000)), ((68627/250000),(357029/500000)), ((145607/250000),(876333/1000000)), ((735617/1000000),1), ((123701/1000000),(70011/250000)), ((62047/500000),(97039/200000)), ((161303/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(123701/1000000)⟩, ⟨1,3,true,(251877/500000)⟩, ⟨2,11,true,(123701/1000000)⟩, ⟨3,1,false,(108031/250000)⟩, ⟨3,2,true,(141969/250000)⟩, ⟨4,12,false,(97039/200000)⟩, ⟨5,10,true,(735617/1000000)⟩, ⟨6,4,true,(102961/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123701/1000000),(575297/1000000)), ((62047/500000),(108031/250000)), ((141969/250000),(437953/500000)), ((251877/500000),(873093/1000000)), ((102961/200000),(437953/500000)), ((489491/1000000),(212573/250000)), ((321221/1000000),(338821/500000)), ((138437/500000),(301841/500000)), ((55879/200000),(355689/500000)), ((145607/250000),(876299/1000000)), ((735617/1000000),1), ((123701/1000000),(70001/250000)), ((62047/500000),(97039/200000)), ((809107/1000000),1)]
def cutGroup1 : List Cut := [⟨7,11,false,(70001/250000)⟩, ⟨8,5,false,(212573/250000)⟩, ⟨8,13,true,(809107/1000000)⟩, ⟨9,7,false,(301841/500000)⟩, ⟨10,9,false,(876299/1000000)⟩, ⟨11,8,false,(356691/500000)⟩, ⟨12,8,false,(355689/500000)⟩, ⟨13,8,true,(55879/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123701/1000000),(575297/1000000)), ((62047/500000),(108031/250000)), ((141969/250000),(436003/500000)), ((251877/500000),(212573/250000)), ((102961/200000),(436003/500000)), ((251877/500000),(212573/250000)), ((325271/1000000),(674729/1000000)), ((140201/500000),(301841/500000)), ((55879/200000),(355689/500000)), ((146619/250000),(876299/1000000)), ((735617/1000000),1), ((123701/1000000),(70001/250000)), ((62047/500000),(97039/200000)), ((809107/1000000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(146619/250000)⟩, ⟨15,6,true,(325271/1000000)⟩, ⟨16,6,false,(674729/1000000)⟩, ⟨17,7,true,(140201/500000)⟩, ⟨18,3,false,(212573/250000)⟩, ⟨18,5,true,(251877/500000)⟩, ⟨19,2,false,(436003/500000)⟩, ⟨20,4,false,(436003/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124997/1000000),(286699/500000)), ((128223/1000000),(108031/250000)), ((141969/250000),(436003/500000)), ((50517/100000),(212573/250000)), ((102961/200000),(436003/500000)), ((251877/500000),(212573/250000)), ((325271/1000000),(674729/1000000)), ((140201/500000),(301841/500000)), ((55879/200000),(355689/500000)), ((146619/250000),(876299/1000000)), ((735617/1000000),1), ((31259/250000),(70001/250000)), ((128223/1000000),(97039/200000)), ((809107/1000000),1)]
def cutGroup3 : List Cut := [⟨21,12,true,(63997/500000)⟩, ⟨22,1,true,(63997/500000)⟩, ⟨23,0,false,(286699/500000)⟩, ⟨0,0,true,(124997/1000000)⟩, ⟨24,1,true,(128223/1000000)⟩, ⟨1,3,true,(50517/100000)⟩, ⟨25,12,true,(128223/1000000)⟩, ⟨2,11,true,(31259/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124997/1000000),(286699/500000)), ((128223/1000000),(6691/15625)), ((114401/200000),(87177/100000)), ((50517/100000),(212573/250000)), ((261083/500000),(436003/500000)), ((251877/500000),(212573/250000)), ((325271/1000000),(674729/1000000)), ((140201/500000),(301841/500000)), ((55879/200000),(355689/500000)), ((146619/250000),(876299/1000000)), ((186079/250000),1), ((31259/250000),(138487/500000)), ((128223/1000000),(480139/1000000)), ((809107/1000000),1)]
def cutGroup4 : List Cut := [⟨3,1,false,(6691/15625)⟩, ⟨3,2,true,(114401/200000)⟩, ⟨4,12,false,(480139/1000000)⟩, ⟨5,2,false,(87177/100000)⟩, ⟨5,10,true,(186079/250000)⟩, ⟨6,4,true,(129967/250000)⟩, ⟨7,4,true,(261083/500000)⟩, ⟨7,11,false,(138487/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124997/1000000),(286699/500000)), ((128223/1000000),(6691/15625)), ((114401/200000),(87177/100000)), ((50517/100000),(212573/250000)), ((261083/500000),(436003/500000)), ((251877/500000),(845613/1000000)), ((325271/1000000),(674729/1000000)), ((140201/500000),(30051/50000)), ((70881/250000),(707449/1000000)), ((119431/200000),(218741/250000)), ((186079/250000),1), ((31259/250000),(138487/500000)), ((128223/1000000),(480139/1000000)), ((410891/500000),1)]
def cutGroup5 : List Cut := [⟨8,5,false,(845613/1000000)⟩, ⟨8,13,true,(410891/500000)⟩, ⟨9,7,false,(30051/50000)⟩, ⟨10,9,false,(218741/250000)⟩, ⟨11,8,false,(708489/1000000)⟩, ⟨12,8,false,(707449/1000000)⟩, ⟨13,8,true,(70881/250000)⟩, ⟨14,9,true,(119431/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31269/250000),(286699/500000)), ((128223/1000000),(6691/15625)), ((114401/200000),(87177/100000)), ((50517/100000),(845613/1000000)), ((261083/500000),(87177/100000)), ((50517/100000),(845613/1000000)), ((66337/200000),(167239/250000)), ((288327/1000000),(30051/50000)), ((70881/250000),(707449/1000000)), ((119431/200000),(218741/250000)), ((186079/250000),1), ((31269/250000),(138487/500000)), ((128223/1000000),(480139/1000000)), ((410891/500000),1)]
def cutGroup6 : List Cut := [⟨15,6,true,(66337/200000)⟩, ⟨16,6,false,(167239/250000)⟩, ⟨17,7,true,(288327/1000000)⟩, ⟨18,3,false,(845613/1000000)⟩, ⟨18,5,true,(50517/100000)⟩, ⟨26,4,false,(87177/100000)⟩, ⟨27,0,true,(31269/250000)⟩, ⟨28,11,true,(31269/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1567/12500),(572871/1000000)), ((129121/1000000),(6691/15625)), ((114401/200000),(87093/100000)), ((126999/250000),(845613/1000000)), ((261083/500000),(87093/100000)), ((50517/100000),(845613/1000000)), ((66337/200000),(167239/250000)), ((288327/1000000),(30051/50000)), ((70881/250000),(707449/1000000)), ((119431/200000),(218741/250000)), ((186079/250000),1), ((31269/250000),(138487/500000)), ((12907/100000),(480139/1000000)), ((410891/500000),1)]
def cutGroup7 : List Cut := [⟨19,2,false,(87093/100000)⟩, ⟨20,4,false,(87093/100000)⟩, ⟨21,12,true,(12907/100000)⟩, ⟨22,1,true,(12907/100000)⟩, ⟨23,0,false,(572871/1000000)⟩, ⟨0,0,true,(1567/12500)⟩, ⟨24,1,true,(129121/1000000)⟩, ⟨1,3,true,(126999/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((1567/12500),(572871/1000000)), ((129121/1000000),(106787/250000)), ((572903/1000000),(435439/500000)), ((126999/250000),(845613/1000000)), ((52269/100000),(87093/100000)), ((50517/100000),(845613/1000000)), ((66337/200000),(167239/250000)), ((288327/1000000),(30051/50000)), ((70881/250000),(707449/1000000)), ((119431/200000),(218741/250000)), ((373101/500000),1), ((125369/1000000),(138487/500000)), ((129121/1000000),(477311/1000000)), ((410891/500000),1)]
def cutGroup8 : List Cut := [⟨25,12,true,(129121/1000000)⟩, ⟨2,11,true,(125369/1000000)⟩, ⟨3,1,false,(106787/250000)⟩, ⟨3,2,true,(572903/1000000)⟩, ⟨4,12,false,(477311/1000000)⟩, ⟨5,2,false,(435439/500000)⟩, ⟨5,10,true,(373101/500000)⟩, ⟨6,4,true,(52269/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((1567/12500),(572871/1000000)), ((129121/1000000),(106787/250000)), ((572903/1000000),(435439/500000)), ((126999/250000),(845613/1000000)), ((262203/500000),(87093/100000)), ((50517/100000),(841191/1000000)), ((66337/200000),(167239/250000)), ((288327/1000000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((119431/200000),(874631/1000000)), ((373101/500000),1), ((125369/1000000),(69121/250000)), ((129121/1000000),(477311/1000000)), ((823381/1000000),1)]
def cutGroup9 : List Cut := [⟨7,4,true,(262203/500000)⟩, ⟨7,11,false,(69121/250000)⟩, ⟨8,5,false,(841191/1000000)⟩, ⟨8,13,true,(823381/1000000)⟩, ⟨9,7,false,(598669/1000000)⟩, ⟨10,9,false,(874631/1000000)⟩, ⟨11,8,false,(704673/1000000)⟩, ⟨13,8,true,(142211/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((125377/1000000),(572871/1000000)), ((129121/1000000),(106787/250000)), ((572903/1000000),(435439/500000)), ((126999/250000),(841191/1000000)), ((262203/500000),(435439/500000)), ((126999/250000),(841191/1000000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((373101/500000),1), ((125369/1000000),(69121/250000)), ((129121/1000000),(477311/1000000)), ((823381/1000000),1)]
def cutGroup10 : List Cut := [⟨14,9,true,(598973/1000000)⟩, ⟨15,6,true,(84023/250000)⟩, ⟨16,6,false,(664403/1000000)⟩, ⟨17,7,true,(145817/500000)⟩, ⟨18,3,false,(841191/1000000)⟩, ⟨18,5,true,(126999/250000)⟩, ⟨26,4,false,(435439/500000)⟩, ⟨27,0,true,(125377/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,2,false,(2719/3125)⟩, ⟨20,4,false,(2719/3125)⟩, ⟨21,12,true,(64961/500000)⟩, ⟨22,1,true,(64961/500000)⟩, ⟨23,0,false,(286227/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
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
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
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
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  exact coordinate_bounds p hbox hs hstate95


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmmpmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmm
