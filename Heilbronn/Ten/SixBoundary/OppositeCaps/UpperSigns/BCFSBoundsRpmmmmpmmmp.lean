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

/-! The scalar contradiction of the BC/FS route BoundsRpmmmmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true] ++ base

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨469, false, (41996827603/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (385621867137/627500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (41996827603/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((41996827603/63001000000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,1,8) false (52541211601/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52541211601/63001000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,6) false (385621867137/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((385621867137/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [[(1,[135, 389]), (-1,[358, 139]), (-1,[359, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 74, 66], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [85, 76, 83, 81, 22], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [86, 74, 85, 81, 21], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [83, 69, 82, 77, 18], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [82, 73, 80, 79, 19], ⟨14, true, (29603/250000)⟩⟩, ⟨.polynomial 5, [77, 73, 76, 74, 18], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [67, 61, 64, 63, 17], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [91, 54, 87, 70, 19], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨14, true, (29603/250000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨568, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 51, 58, 56, 14], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [60, 49, 58, 54, 13], ⟨346, true, (11851/125000)⟩⟩, ⟨.polynomial 10, [1, 52, 56, 53, 15], ⟨389, true, (124763/1000000)⟩⟩, ⟨.polynomial 11, [6, 47, 87, 49, 28], ⟨148, true, (32193/250000)⟩⟩, ⟨.polynomial 12, [6, 48, 84, 50, 29], ⟨158, true, (73633/250000)⟩⟩, ⟨.polynomial 13, [11, 41, 81, 61, 17], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 14, [83, 47, 82, 2, 14], ⟨14, true, (130169/1000000)⟩⟩, ⟨.polynomial 15, [89, 39, 81, 45, 14], ⟨16, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (102863/1000000)⟩, ⟨14, true, (130169/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, true, (73633/250000)⟩, ⟨148, true, (32193/250000)⟩, ⟨389, true, (124763/1000000)⟩, ⟨346, true, (11851/125000)⟩, ⟨358, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 39, 9, 47, 18], ⟨279, true, (115117/1000000)⟩⟩, ⟨.polynomial 17, [79, 90, 51, 100, 77, 3, 34], ⟨127, true, (138411/1000000)⟩⟩, ⟨.polynomial 18, [44, 10, 58, 90, 64, 84, 31], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 19, [93, 8, 85, 65, 91, 59, 37], ⟨568, true, (30101/200000)⟩⟩, ⟨.polynomial 20, [103, 54, 76, 5, 93, 82, 23], ⟨27, true, (134687/1000000)⟩⟩, ⟨.polynomial 21, [7, 53, 90, 58, 93, 55, 22], ⟨47, true, (119759/1000000)⟩⟩, ⟨.polynomial 22, [70, 54, 65, 59, 13, 56, 23], ⟨347, true, (60163/500000)⟩⟩, ⟨.polynomial 23, [101, 47, 59, 7, 99, 53, 38], ⟨146, true, (64663/500000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (64663/500000)⟩, ⟨347, true, (60163/500000)⟩, ⟨47, true, (119759/1000000)⟩, ⟨27, true, (134687/1000000)⟩, ⟨568, true, (30101/200000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨127, true, (138411/1000000)⟩, ⟨279, true, (115117/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [5, 92, 98, 66, 20, 52, 43], ⟨169, true, (57/500)⟩⟩, ⟨.polynomial 25, [16, 92, 97, 66, 17, 52, 44], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [13, 66, 69, 52, 17, 1, 31], ⟨689, true, (134751/1000000)⟩⟩, ⟨.polynomial 27, [6, 100, 83], ⟨25, true, (320687/1000000)⟩⟩, ⟨.polynomial 28, [24, 95, 69], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 29, [7, 102, 66], ⟨45, true, (305759/1000000)⟩⟩, ⟨.polynomial 30, [14, 96, 54], ⟨18, true, (288863/1000000)⟩⟩, ⟨.polynomial 31, [96, 88, 12], ⟨235, true, (320179/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (320179/1000000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨45, true, (305759/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (320687/1000000)⟩, ⟨689, true, (134751/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 14, 61], ⟨125, true, (324411/1000000)⟩⟩, ⟨.polynomial 33, [90, 86, 13], ⟨258, true, (67301/200000)⟩⟩, ⟨.polynomial 34, [90, 17, 59], ⟨259, true, (301117/1000000)⟩⟩, ⟨.polynomial 35, [12, 74, 66], ⟨349, true, (153163/500000)⟩⟩, ⟨.polynomial 36, [81, 76, 11], ⟨139, true, (3/10)⟩⟩, ⟨.polynomial 37, [63, 53], ⟨59, true, (111399/1000000)⟩⟩, ⟨.polynomial 38, [76], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 39, [87], ⟨345, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (111399/1000000)⟩, ⟨139, true, (3/10)⟩, ⟨349, true, (153163/500000)⟩, ⟨259, true, (301117/1000000)⟩, ⟨258, true, (67301/200000)⟩, ⟨125, true, (324411/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [62, 101, 117, 121, 61, 57], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [62, 97, 114, 20, 125, 60], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [63, 98, 115, 21, 39, 57], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [64, 99, 116, 22, 65, 54], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 100, 117, 23, 124, 12], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 101, 118, 24, 117, 11], ⟨578, true, (69447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [66, 36, 123, 42, 116, 90, 80], ⟨167, true, (113609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 28, 121, 43, 115, 10, 75], ⟨169, true, (15889/100000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (15889/100000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨578, true, (69447/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨169, true, (15889/100000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨578, true, (69447/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (111399/1000000)⟩, ⟨349, true, (153163/500000)⟩, ⟨259, true, (301117/1000000)⟩, ⟨125, true, (324411/1000000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨45, true, (305759/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (320687/1000000)⟩, ⟨689, true, (134751/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨146, true, (64663/500000)⟩, ⟨47, true, (119759/1000000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨14, true, (130169/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 26, 29, 33, 34, 39, 40, 44, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 96, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 120, 121, 122, 124, 125, 128, 130, 132] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [43, 3, 86, 16, 88, 68, 58], ⟨478, true, (122007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 64, 84, 28, 89, 69, 0], ⟨468, true, (125329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 65, 85, 29, 87, 27, 4], ⟨568, true, (203307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [45, 62, 89, 24, 87, 58, 54], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [11, 54, 87, 90, 92, 62, 2], ⟨478, true, (127011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [46, 2, 87, 92, 46], ⟨56, false, (145047/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [47, 3, 88, 93, 30, 20], ⟨16, true, (10339/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [47, 54, 89, 0, 22, 67, 65], ⟨456, true, (142249/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (142249/1000000)⟩, ⟨16, true, (10339/100000)⟩, ⟨56, false, (145047/250000)⟩, ⟨478, true, (127011/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (203307/1000000)⟩, ⟨468, true, (125329/1000000)⟩, ⟨478, true, (122007/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 27, 90, 91, 100, 89, 88], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [46, 1, 83, 87, 88, 22], ⟨126, true, (100929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 2, 84, 88, 85, 22], ⟨269, true, (33531/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [48, 3, 85, 89, 46, 68], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 32, 2, 90, 92, 80, 76], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [47, 60, 84, 3, 90, 69, 8], ⟨467, true, (117857/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 32, 3, 85, 105, 28, 98], ⟨16, true, (122971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [47, 68, 81, 37, 107, 32, 106], ⟨26, true, (58579/500000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (58579/500000)⟩, ⟨16, true, (122971/1000000)⟩, ⟨467, true, (117857/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (33531/250000)⟩, ⟨126, true, (100929/1000000)⟩, ⟨236, true, (120619/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 68, 81, 19, 108, 33, 107], ⟨27, true, (6619/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [48, 17, 79, 83, 86, 28], ⟨346, true, (98491/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [49, 18, 80, 84, 50, 69], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 71, 75, 78, 108, 106, 4], ⟨67, true, (25579/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 72, 76, 79, 18, 17, 67], ⟨678, true, (58023/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 67, 75, 7, 44, 6, 105], ⟨17, true, (102947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [10, 68, 76, 8, 97, 11], ⟨279, true, (122697/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 24, 73, 75, 93, 92, 5], ⟨347, true, (37827/250000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (37827/250000)⟩, ⟨279, true, (122697/1000000)⟩, ⟨17, true, (102947/1000000)⟩, ⟨678, true, (58023/500000)⟩, ⟨67, true, (25579/200000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨346, true, (98491/1000000)⟩, ⟨27, true, (6619/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (37827/250000)⟩, ⟨279, true, (122697/1000000)⟩, ⟨17, true, (102947/1000000)⟩, ⟨678, true, (58023/500000)⟩, ⟨67, true, (25579/200000)⟩, ⟨27, true, (6619/40000)⟩, ⟨26, true, (58579/500000)⟩, ⟨16, true, (122971/1000000)⟩, ⟨467, true, (117857/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (33531/250000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨456, true, (142249/1000000)⟩, ⟨56, false, (145047/250000)⟩, ⟨478, true, (127011/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (203307/1000000)⟩, ⟨468, true, (125329/1000000)⟩, ⟨169, true, (15889/100000)⟩, ⟨167, true, (113609/1000000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (111399/1000000)⟩, ⟨45, true, (305759/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 33, 34, 39, 48, 49, 50, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 104, 106, 108, 109, 110, 113, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [5, 78, 69], ⟨25, true, (14059/40000)⟩⟩, ⟨.polynomial 41, [80, 76, 19], ⟨48, true, (311329/1000000)⟩⟩, ⟨.polynomial 42, [80, 6, 53], ⟨56, true, (62779/200000)⟩⟩, ⟨.polynomial 43, [10, 78, 51], ⟨18, true, (308971/1000000)⟩⟩, ⟨.polynomial 44, [16, 72, 66], ⟨237, true, (306619/1000000)⟩⟩, ⟨.polynomial 45, [17, 16, 66], ⟨239, true, (347743/1000000)⟩⟩, ⟨.polynomial 46, [79, 76, 19], ⟨245, true, (328249/1000000)⟩⟩, ⟨.polynomial 47, [80, 75, 15], ⟨247, true, (303857/1000000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (303857/1000000)⟩, ⟨245, true, (328249/1000000)⟩, ⟨239, true, (347743/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨18, true, (308971/1000000)⟩, ⟨56, true, (62779/200000)⟩, ⟨48, true, (311329/1000000)⟩, ⟨25, true, (14059/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [77, 9, 57], ⟨259, true, (308697/1000000)⟩⟩, ⟨.polynomial 49, [9, 69, 63], ⟨349, true, (84327/250000)⟩⟩, ⟨.polynomial 50, [31, 70, 59], ⟨359, true, (322693/1000000)⟩⟩, ⟨.polynomial 51, [74, 73, 31], ⟨137, true, (299609/1000000)⟩⟩, ⟨.polynomial 52, [75, 21, 60], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 53, [76, 74, 32], ⟨139, true, (34489/100000)⟩⟩, ⟨.polynomial 54, [69, 68, 30], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [23, 69, 62], ⟨469, true, (303857/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (303857/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (34489/100000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (299609/1000000)⟩, ⟨359, true, (322693/1000000)⟩, ⟨349, true, (84327/250000)⟩, ⟨259, true, (308697/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [69, 67, 36], ⟨156, true, (299609/1000000)⟩⟩, ⟨.polynomial 1, [99, 45, 98, 97, 63], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [100, 95, 17, 48, 62], ⟨28, true, (112613/1000000)⟩⟩, ⟨.polynomial 3, [99, 94, 49, 16, 61], ⟨36, true, (54223/500000)⟩⟩, ⟨.polynomial 5, [97, 96, 46, 16, 60], ⟨15, true, (22581/200000)⟩⟩, ⟨.polynomial 57, [95, 92, 15, 93, 56], ⟨234, true, (110533/1000000)⟩⟩, ⟨.polynomial 6, [95, 13, 93, 92, 60], ⟨269, true, (67573/500000)⟩⟩, ⟨.polynomial 7, [105, 52, 103, 97, 62], ⟨38, true, (6229/62500)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (6229/62500)⟩, ⟨269, true, (67573/500000)⟩, ⟨234, true, (110533/1000000)⟩, ⟨15, true, (22581/200000)⟩, ⟨36, true, (54223/500000)⟩, ⟨28, true, (112613/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (299609/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [91, 11, 89, 88, 49], ⟨358, true, (14069/100000)⟩⟩, ⟨.polynomial 58, [3, 82, 18, 90, 49], ⟨248, true, (26671/200000)⟩⟩, ⟨.polynomial 59, [92, 83, 91, 85, 50], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 60, [92, 83, 17, 84, 51], ⟨489, true, (130779/1000000)⟩⟩, ⟨.polynomial 61, [92, 85, 3, 87, 60], ⟨345, true, (123663/1000000)⟩⟩, ⟨.polynomial 14, [25, 14, 105, 2, 60], ⟨14, true, (164971/1000000)⟩⟩, ⟨.polynomial 16, [101, 77, 7, 84, 40], ⟨279, true, (3839/31250)⟩⟩, ⟨.polynomial 18, [81, 7, 92, 108, 20, 106, 71], ⟨356, true, (349/2500)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (349/2500)⟩, ⟨279, true, (3839/31250)⟩, ⟨14, true, (164971/1000000)⟩, ⟨345, true, (123663/1000000)⟩, ⟨489, true, (130779/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (26671/200000)⟩, ⟨358, true, (14069/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [96, 38, 11, 44, 14, 102, 76], ⟨126, true, (119769/1000000)⟩⟩, ⟨.polynomial 63, [90, 45, 8, 106, 98, 103, 57], ⟨268, true, (53841/500000)⟩⟩, ⟨.polynomial 64, [8, 95, 6, 46, 105, 43, 69], ⟨346, true, (121409/1000000)⟩⟩, ⟨.polynomial 21, [14, 50, 31, 93, 112, 90, 67], ⟨47, true, (128217/1000000)⟩⟩, ⟨.polynomial 23, [63, 84, 93, 43, 34, 19, 78], ⟨146, true, (15191/100000)⟩⟩, ⟨.polynomial 65, [10, 98, 24, 21, 102, 56, 62], ⟨689, true, (10873/62500)⟩⟩, ⟨.polynomial 28, [18, 42, 100], ⟨37, true, (329341/1000000)⟩⟩, ⟨.polynomial 29, [3, 117, 97], ⟨45, true, (314217/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (314217/1000000)⟩, ⟨37, true, (329341/1000000)⟩, ⟨689, true, (10873/62500)⟩, ⟨146, true, (15191/100000)⟩, ⟨47, true, (128217/1000000)⟩, ⟨346, true, (121409/1000000)⟩, ⟨268, true, (53841/500000)⟩, ⟨126, true, (119769/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [52, 110, 8], ⟨235, true, (353219/1000000)⟩⟩, ⟨.polynomial 33, [111, 7, 58], ⟨258, true, (403989/1000000)⟩⟩, ⟨.polynomial 34, [111, 11, 91], ⟨259, true, (19303/62500)⟩⟩, ⟨.polynomial 37, [93, 57], ⟨59, true, (60383/500000)⟩⟩, ⟨.polynomial 66, [39, 66], ⟨234, true, (63841/500000)⟩⟩, ⟨.polynomial 67, [24], ⟨13, true, (22581/200000)⟩⟩, ⟨.polynomial 39, [17], ⟨135, false, (876337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [93, 116, 125, 52, 28, 89], ⟨78, false, (156261/250000)⟩⟩]
def state14 : List Endpoint := [⟨78, false, (156261/250000)⟩, ⟨135, false, (876337/1000000)⟩, ⟨13, true, (22581/200000)⟩, ⟨234, true, (63841/500000)⟩, ⟨59, true, (60383/500000)⟩, ⟨259, true, (19303/62500)⟩, ⟨258, true, (403989/1000000)⟩, ⟨235, true, (353219/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨78, false, (156261/250000)⟩, ⟨135, false, (876337/1000000)⟩, ⟨13, true, (22581/200000)⟩, ⟨234, true, (63841/500000)⟩, ⟨59, true, (60383/500000)⟩, ⟨259, true, (19303/62500)⟩, ⟨258, true, (403989/1000000)⟩, ⟨235, true, (353219/1000000)⟩, ⟨45, true, (314217/1000000)⟩, ⟨37, true, (329341/1000000)⟩, ⟨689, true, (10873/62500)⟩, ⟨146, true, (15191/100000)⟩, ⟨47, true, (128217/1000000)⟩, ⟨346, true, (121409/1000000)⟩, ⟨268, true, (53841/500000)⟩, ⟨126, true, (119769/1000000)⟩, ⟨356, true, (349/2500)⟩, ⟨14, true, (164971/1000000)⟩, ⟨345, true, (123663/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨36, true, (54223/500000)⟩, ⟨156, true, (299609/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (34489/100000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (299609/1000000)⟩, ⟨247, true, (303857/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨18, true, (308971/1000000)⟩, ⟨56, true, (62779/200000)⟩, ⟨48, true, (311329/1000000)⟩, ⟨25, true, (14059/40000)⟩, ⟨17, true, (102947/1000000)⟩, ⟨678, true, (58023/500000)⟩, ⟨67, true, (25579/200000)⟩, ⟨27, true, (6619/40000)⟩, ⟨16, true, (122971/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨56, false, (145047/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 28, 31, 33, 34, 35, 36, 40, 43, 44, 45, 46, 47, 50, 51, 52, 53, 55, 58, 62, 71, 72, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 81, 89, 37, 91, 7], ⟨357, true, (70573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [60, 82, 90, 38, 89, 7], ⟨578, true, (147989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [60, 15, 92, 24, 36, 29, 70], ⟨167, true, (117331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 19, 34, 25, 90, 28, 68], ⟨169, true, (22901/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 3, 93, 13, 36, 82, 74], ⟨478, true, (64079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 80, 41, 27, 37, 83, 0], ⟨468, true, (65711/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [47, 81, 42, 28, 94, 26, 4], ⟨568, true, (223931/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 78, 96, 19, 94, 31, 72], ⟨179, true, (15181/125000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨568, true, (223931/1000000)⟩, ⟨468, true, (65711/500000)⟩, ⟨478, true, (64079/500000)⟩, ⟨169, true, (22901/125000)⟩, ⟨167, true, (117331/1000000)⟩, ⟨578, true, (147989/1000000)⟩, ⟨357, true, (70573/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 72, 44, 97, 40, 78, 2], ⟨478, true, (26831/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [64, 2, 95, 40, 64], ⟨56, false, (139891/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [64, 71, 96, 48, 18, 82, 80], ⟨456, true, (71647/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 46, 97, 47, 104, 40, 96], ⟨236, true, (7799/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 1, 94, 96, 95, 17], ⟨269, true, (67583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 24, 28, 97, 98, 91, 39], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [63, 75, 28, 29, 42, 82, 5], ⟨467, true, (122423/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [63, 25, 2, 29, 107, 45, 102], ⟨16, true, (25261/200000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (25261/200000)⟩, ⟨467, true, (122423/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨236, true, (7799/62500)⟩, ⟨456, true, (71647/500000)⟩, ⟨56, false, (139891/250000)⟩, ⟨478, true, (26831/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 39, 92, 32, 109, 49, 108], ⟨26, true, (12043/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 83, 44, 16, 110, 50, 109], ⟨27, true, (181369/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [65, 14, 92, 94, 19, 83], ⟨156, false, (627573/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 85, 87, 90, 109, 50, 3], ⟨67, true, (16759/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [66, 86, 88, 91, 14, 13, 81], ⟨678, true, (120363/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [60, 81, 88, 6, 38, 5, 108], ⟨17, true, (54299/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [61, 82, 89, 7, 105, 9], ⟨279, true, (122851/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 20, 87, 89, 41, 102, 36], ⟨347, true, (166733/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (166733/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨17, true, (54299/500000)⟩, ⟨678, true, (120363/1000000)⟩, ⟨67, true, (16759/125000)⟩, ⟨156, false, (627573/1000000)⟩, ⟨27, true, (181369/1000000)⟩, ⟨26, true, (12043/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, true, (166733/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨17, true, (54299/500000)⟩, ⟨678, true, (120363/1000000)⟩, ⟨67, true, (16759/125000)⟩, ⟨27, true, (181369/1000000)⟩, ⟨26, true, (12043/100000)⟩, ⟨16, true, (25261/200000)⟩, ⟨467, true, (122423/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨236, true, (7799/62500)⟩, ⟨456, true, (71647/500000)⟩, ⟨56, false, (139891/250000)⟩, ⟨478, true, (26831/200000)⟩, ⟨179, true, (15181/125000)⟩, ⟨568, true, (223931/1000000)⟩, ⟨468, true, (65711/500000)⟩, ⟨169, true, (22901/125000)⟩, ⟨167, true, (117331/1000000)⟩, ⟨357, true, (70573/500000)⟩, ⟨13, true, (22581/200000)⟩, ⟨234, true, (63841/500000)⟩, ⟨59, true, (60383/500000)⟩, ⟨45, true, (314217/1000000)⟩, ⟨356, true, (349/2500)⟩, ⟨345, true, (123663/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 26, 27, 28, 32, 40, 42, 43, 44, 45, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [5, 76, 68], ⟨25, true, (367369/1000000)⟩⟩, ⟨.polynomial 41, [78, 74, 18], ⟨48, true, (158711/500000)⟩⟩, ⟨.polynomial 42, [78, 6, 53], ⟨56, true, (40009/125000)⟩⟩, ⟨.polynomial 43, [10, 76, 51], ⟨18, true, (62461/200000)⟩⟩, ⟨.polynomial 68, [15, 73, 29], ⟨235, true, (44673/125000)⟩⟩, ⟨.polynomial 44, [16, 72, 67], ⟨237, true, (4856/15625)⟩⟩, ⟨.polynomial 46, [77, 75, 18], ⟨245, true, (164647/500000)⟩⟩, ⟨.polynomial 47, [78, 74, 15], ⟨247, true, (308423/1000000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (308423/1000000)⟩, ⟨245, true, (164647/500000)⟩, ⟨237, true, (4856/15625)⟩, ⟨235, true, (44673/125000)⟩, ⟨18, true, (62461/200000)⟩, ⟨56, true, (40009/125000)⟩, ⟨48, true, (158711/500000)⟩, ⟨25, true, (367369/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [8, 68, 62], ⟨349, true, (352733/1000000)⟩⟩, ⟨.polynomial 50, [29, 69, 58], ⟨359, true, (163573/500000)⟩⟩, ⟨.polynomial 51, [73, 72, 29], ⟨137, true, (303331/1000000)⟩⟩, ⟨.polynomial 52, [74, 20, 59], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 53, [75, 73, 30], ⟨139, true, (46151/125000)⟩⟩, ⟨.polynomial 54, [68, 67, 28], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 55, [22, 68, 61], ⟨469, true, (308423/1000000)⟩⟩, ⟨.polynomial 56, [68, 66, 34], ⟨156, true, (303331/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (303331/1000000)⟩, ⟨469, true, (308423/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (46151/125000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (303331/1000000)⟩, ⟨359, true, (163573/500000)⟩, ⟨349, true, (352733/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [96, 91, 15, 45, 60], ⟨28, true, (115409/1000000)⟩⟩, ⟨.polynomial 3, [95, 90, 46, 14, 60], ⟨36, true, (110031/1000000)⟩⟩, ⟨.polynomial 5, [93, 92, 41, 14, 60], ⟨15, true, (58333/500000)⟩⟩, ⟨.polynomial 7, [99, 47, 97, 91, 60], ⟨38, true, (10309/100000)⟩⟩, ⟨.polynomial 8, [46, 8, 85, 84, 53], ⟨358, true, (70557/500000)⟩⟩, ⟨.polynomial 58, [43, 78, 14, 86, 53], ⟨248, true, (34721/250000)⟩⟩, ⟨.polynomial 60, [87, 78, 13, 79, 54], ⟨489, true, (135467/1000000)⟩⟩, ⟨.polynomial 69, [101, 80, 47, 2, 66], ⟨345, true, (1941/15625)⟩⟩]
def state20 : List Endpoint := [⟨345, true, (1941/15625)⟩, ⟨489, true, (135467/1000000)⟩, ⟨248, true, (34721/250000)⟩, ⟨358, true, (70557/500000)⟩, ⟨38, true, (10309/100000)⟩, ⟨15, true, (58333/500000)⟩, ⟨36, true, (110031/1000000)⟩, ⟨28, true, (115409/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 70, [100, 40, 99, 75, 37], ⟨578, true, (1907/12500)⟩⟩, ⟨.polynomial 14, [21, 11, 99, 52, 59], ⟨14, true, (16797/100000)⟩⟩, ⟨.polynomial 18, [76, 6, 87, 101, 16, 99, 68], ⟨356, true, (141163/1000000)⟩⟩, ⟨.polynomial 62, [91, 33, 8, 38, 48, 96, 71], ⟨126, true, (15493/125000)⟩⟩, ⟨.polynomial 64, [6, 89, 5, 39, 98, 37, 66], ⟨346, true, (62471/500000)⟩⟩, ⟨.polynomial 21, [10, 43, 25, 87, 104, 84, 64], ⟨47, true, (32537/250000)⟩⟩, ⟨.polynomial 23, [54, 78, 87, 37, 28, 14, 73], ⟨146, true, (9787/62500)⟩⟩, ⟨.polynomial 71, [111, 47, 26, 104, 30, 40, 75], ⟨268, true, (6863/62500)⟩⟩]
def state21 : List Endpoint := [⟨268, true, (6863/62500)⟩, ⟨146, true, (9787/62500)⟩, ⟨47, true, (32537/250000)⟩, ⟨346, true, (62471/500000)⟩, ⟨126, true, (15493/125000)⟩, ⟨356, true, (141163/1000000)⟩, ⟨14, true, (16797/100000)⟩, ⟨578, true, (1907/12500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [59, 93, 20, 17, 97, 50, 65], ⟨689, true, (44973/250000)⟩⟩, ⟨.polynomial 28, [15, 37, 95], ⟨37, true, (337103/1000000)⟩⟩, ⟨.polynomial 29, [4, 110, 92], ⟨45, true, (79037/250000)⟩⟩, ⟨.polynomial 31, [46, 104, 8], ⟨235, true, (358947/1000000)⟩⟩, ⟨.polynomial 37, [86, 49], ⟨59, true, (126391/1000000)⟩⟩, ⟨.polynomial 67, [18], ⟨13, true, (58333/500000)⟩⟩, ⟨.polynomial 39, [14], ⟨135, false, (13684/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [85, 107, 115, 44, 22, 82], ⟨78, false, (624667/1000000)⟩⟩]
def state22 : List Endpoint := [⟨78, false, (624667/1000000)⟩, ⟨135, false, (13684/15625)⟩, ⟨13, true, (58333/500000)⟩, ⟨59, true, (126391/1000000)⟩, ⟨235, true, (358947/1000000)⟩, ⟨45, true, (79037/250000)⟩, ⟨37, true, (337103/1000000)⟩, ⟨689, true, (44973/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [86, 108, 116, 45, 118, 4], ⟨357, true, (70959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [86, 12, 118, 23, 43, 30, 96], ⟨167, true, (118627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 15, 39, 24, 116, 29, 94], ⟨169, true, (193863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 2, 119, 9, 117, 30, 95], ⟨179, true, (61153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [75, 106, 48, 26, 42, 109, 58], ⟨468, true, (26693/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [76, 107, 49, 27, 120, 24, 20], ⟨568, true, (225037/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 97, 50, 122, 44, 103, 1], ⟨478, true, (2141/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [90, 1, 120, 44, 90], ⟨56, false, (279229/500000)⟩⟩]
def state23 : List Endpoint := [⟨56, false, (279229/500000)⟩, ⟨478, true, (2141/15625)⟩, ⟨568, true, (225037/1000000)⟩, ⟨468, true, (26693/200000)⟩, ⟨179, true, (61153/500000)⟩, ⟨169, true, (193863/1000000)⟩, ⟨167, true, (118627/1000000)⟩, ⟨357, true, (70959/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨56, false, (279229/500000)⟩, ⟨478, true, (2141/15625)⟩, ⟨568, true, (225037/1000000)⟩, ⟨468, true, (26693/200000)⟩, ⟨179, true, (61153/500000)⟩, ⟨169, true, (193863/1000000)⟩, ⟨167, true, (118627/1000000)⟩, ⟨357, true, (70959/500000)⟩, ⟨78, false, (624667/1000000)⟩, ⟨135, false, (13684/15625)⟩, ⟨13, true, (58333/500000)⟩, ⟨59, true, (126391/1000000)⟩, ⟨45, true, (79037/250000)⟩, ⟨689, true, (44973/250000)⟩, ⟨268, true, (6863/62500)⟩, ⟨146, true, (9787/62500)⟩, ⟨346, true, (62471/500000)⟩, ⟨126, true, (15493/125000)⟩, ⟨356, true, (141163/1000000)⟩, ⟨14, true, (16797/100000)⟩, ⟨345, true, (1941/15625)⟩, ⟨248, true, (34721/250000)⟩, ⟨358, true, (70557/500000)⟩, ⟨38, true, (10309/100000)⟩, ⟨15, true, (58333/500000)⟩, ⟨156, true, (303331/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (303331/1000000)⟩, ⟨247, true, (308423/1000000)⟩, ⟨245, true, (164647/500000)⟩, ⟨237, true, (4856/15625)⟩, ⟨18, true, (62461/200000)⟩, ⟨56, true, (40009/125000)⟩, ⟨25, true, (367369/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨678, true, (120363/1000000)⟩, ⟨67, true, (16759/125000)⟩, ⟨269, true, (67583/500000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 21, 22, 24, 26, 27, 28, 29, 32, 36, 37, 40, 41, 42, 44, 45, 47, 49, 51, 52, 58, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 35, 82, 36, 89, 30, 81], ⟨236, true, (125423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 16, 18, 81, 82, 75, 27], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [50, 59, 16, 19, 31, 70, 68], ⟨456, true, (899/6250)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [51, 60, 17, 20, 31, 67, 4], ⟨467, true, (24713/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [51, 17, 41, 18, 92, 35, 87], ⟨16, true, (126819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 30, 77, 23, 94, 38, 93], ⟨26, true, (24427/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 68, 33, 13, 95, 39, 94], ⟨27, true, (188029/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [53, 12, 77, 79, 16, 68], ⟨156, false, (627163/1000000)⟩⟩]
def state24 : List Endpoint := [⟨156, false, (627163/1000000)⟩, ⟨27, true, (188029/1000000)⟩, ⟨26, true, (24427/200000)⟩, ⟨16, true, (126819/1000000)⟩, ⟨467, true, (24713/200000)⟩, ⟨456, true, (899/6250)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (125423/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 70, 72, 75, 94, 40, 3], ⟨67, true, (135153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 71, 73, 76, 12, 11, 66], ⟨678, true, (15109/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [49, 66, 73, 6, 29, 5, 93], ⟨17, true, (54559/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 17, 71, 73, 31, 86, 27], ⟨347, true, (33769/200000)⟩⟩, ⟨.polynomial 40, [5, 97, 89], ⟨25, true, (374029/1000000)⟩⟩, ⟨.polynomial 41, [99, 95, 16], ⟨48, true, (63893/200000)⟩⟩, ⟨.polynomial 42, [99, 5, 74], ⟨56, true, (321153/1000000)⟩⟩, ⟨.polynomial 43, [10, 97, 72], ⟨18, true, (312819/1000000)⟩⟩]
def state25 : List Endpoint := [⟨18, true, (312819/1000000)⟩, ⟨56, true, (321153/1000000)⟩, ⟨48, true, (63893/200000)⟩, ⟨25, true, (374029/1000000)⟩, ⟨347, true, (33769/200000)⟩, ⟨17, true, (54559/500000)⟩, ⟨678, true, (15109/125000)⟩, ⟨67, true, (135153/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 68, [15, 94, 34], ⟨235, true, (179793/500000)⟩⟩, ⟨.polynomial 44, [16, 93, 88], ⟨237, true, (311423/1000000)⟩⟩, ⟨.polynomial 45, [17, 55, 88], ⟨239, true, (353589/1000000)⟩⟩, ⟨.polynomial 46, [99, 97, 16], ⟨245, true, (4123/12500)⟩⟩, ⟨.polynomial 47, [100, 96, 16], ⟨247, true, (61913/200000)⟩⟩, ⟨.polynomial 49, [9, 90, 84], ⟨349, true, (70969/200000)⟩⟩, ⟨.polynomial 50, [29, 91, 80], ⟨359, true, (163959/500000)⟩⟩, ⟨.polynomial 51, [95, 94, 29], ⟨137, true, (304627/1000000)⟩⟩]
def state26 : List Endpoint := [⟨137, true, (304627/1000000)⟩, ⟨359, true, (163959/500000)⟩, ⟨349, true, (70969/200000)⟩, ⟨247, true, (61913/200000)⟩, ⟨245, true, (4123/12500)⟩, ⟨239, true, (353589/1000000)⟩, ⟨237, true, (311423/1000000)⟩, ⟨235, true, (179793/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 52, [96, 22, 81], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 53, [97, 95, 30], ⟨139, true, (379863/1000000)⟩⟩, ⟨.polynomial 54, [90, 89, 30], ⟨149, true, (154153/500000)⟩⟩, ⟨.polynomial 56, [89, 87, 33], ⟨156, true, (304627/1000000)⟩⟩, ⟨.polynomial 2, [117, 112, 15, 51, 81], ⟨28, true, (29407/250000)⟩⟩, ⟨.polynomial 3, [116, 111, 52, 14, 81], ⟨36, true, (111409/1000000)⟩⟩, ⟨.polynomial 72, [54, 112, 15, 14, 82], ⟨16, true, (126997/1000000)⟩⟩, ⟨.polynomial 5, [115, 114, 42, 15, 82], ⟨15, true, (23749/200000)⟩⟩]
def state27 : List Endpoint := [⟨15, true, (23749/200000)⟩, ⟨16, true, (126997/1000000)⟩, ⟨36, true, (111409/1000000)⟩, ⟨28, true, (29407/250000)⟩, ⟨156, true, (304627/1000000)⟩, ⟨149, true, (154153/500000)⟩, ⟨139, true, (379863/1000000)⟩, ⟨138, true, (301051/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨15, true, (23749/200000)⟩, ⟨16, true, (126997/1000000)⟩, ⟨36, true, (111409/1000000)⟩, ⟨28, true, (29407/250000)⟩, ⟨156, true, (304627/1000000)⟩, ⟨149, true, (154153/500000)⟩, ⟨139, true, (379863/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨137, true, (304627/1000000)⟩, ⟨359, true, (163959/500000)⟩, ⟨349, true, (70969/200000)⟩, ⟨247, true, (61913/200000)⟩, ⟨245, true, (4123/12500)⟩, ⟨239, true, (353589/1000000)⟩, ⟨237, true, (311423/1000000)⟩, ⟨235, true, (179793/500000)⟩, ⟨18, true, (312819/1000000)⟩, ⟨56, true, (321153/1000000)⟩, ⟨48, true, (63893/200000)⟩, ⟨25, true, (374029/1000000)⟩, ⟨17, true, (54559/500000)⟩, ⟨678, true, (15109/125000)⟩, ⟨67, true, (135153/1000000)⟩, ⟨27, true, (188029/1000000)⟩, ⟨26, true, (24427/200000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (125423/1000000)⟩, ⟨56, false, (279229/500000)⟩, ⟨478, true, (2141/15625)⟩, ⟨568, true, (225037/1000000)⟩, ⟨13, true, (58333/500000)⟩, ⟨45, true, (79037/250000)⟩, ⟨345, true, (1941/15625)⟩, ⟨248, true, (34721/250000)⟩, ⟨358, true, (70557/500000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 30, 31, 32, 33, 34, 42, 44, 52, 53, 54, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [80, 78, 13, 33, 46], ⟨234, true, (2026/15625)⟩⟩, ⟨.polynomial 7, [89, 35, 87, 81, 50], ⟨38, true, (103143/1000000)⟩⟩, ⟨.polynomial 8, [34, 9, 75, 74, 43], ⟨358, true, (70693/500000)⟩⟩, ⟨.polynomial 58, [2, 68, 15, 76, 43], ⟨248, true, (139653/1000000)⟩⟩, ⟨.polynomial 60, [77, 68, 14, 69, 44], ⟨489, true, (136109/1000000)⟩⟩, ⟨.polynomial 69, [91, 70, 36, 2, 56], ⟨345, true, (124633/1000000)⟩⟩, ⟨.polynomial 70, [90, 35, 89, 65, 33], ⟨578, true, (153047/1000000)⟩⟩, ⟨.polynomial 14, [23, 12, 89, 44, 49], ⟨14, true, (42147/250000)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (42147/250000)⟩, ⟨578, true, (153047/1000000)⟩, ⟨345, true, (124633/1000000)⟩, ⟨489, true, (136109/1000000)⟩, ⟨248, true, (139653/1000000)⟩, ⟨358, true, (70693/500000)⟩, ⟨38, true, (103143/1000000)⟩, ⟨234, true, (2026/15625)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 18, [66, 6, 77, 91, 17, 89, 58], ⟨356, true, (141261/1000000)⟩⟩, ⟨.polynomial 62, [81, 33, 9, 35, 39, 86, 61], ⟨126, true, (31519/250000)⟩⟩, ⟨.polynomial 64, [6, 79, 5, 36, 88, 35, 56], ⟨346, true, (12539/100000)⟩⟩, ⟨.polynomial 21, [11, 39, 27, 77, 94, 74, 54], ⟨47, true, (130943/1000000)⟩⟩, ⟨.polynomial 23, [43, 68, 77, 13, 30, 16, 63], ⟨146, true, (3161/20000)⟩⟩, ⟨.polynomial 71, [101, 42, 28, 94, 32, 38, 65], ⟨268, true, (111127/1000000)⟩⟩, ⟨.polynomial 29, [2, 98, 80], ⟨45, true, (316943/1000000)⟩⟩, ⟨.polynomial 30, [16, 96, 71], ⟨18, true, (312997/1000000)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (312997/1000000)⟩, ⟨45, true, (316943/1000000)⟩, ⟨268, true, (111127/1000000)⟩, ⟨146, true, (3161/20000)⟩, ⟨47, true, (130943/1000000)⟩, ⟨346, true, (12539/100000)⟩, ⟨126, true, (31519/250000)⟩, ⟨356, true, (141261/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [42, 93, 7], ⟨235, true, (89921/250000)⟩⟩, ⟨.polynomial 37, [75, 44], ⟨59, true, (126693/1000000)⟩⟩, ⟨.polynomial 67, [18], ⟨13, true, (23749/200000)⟩⟩, ⟨.polynomial 39, [13], ⟨135, false, (875367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [74, 96, 104, 43, 23, 71], ⟨78, false, (39023/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 97, 105, 44, 107, 4], ⟨357, true, (71009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [75, 11, 107, 24, 42, 30, 85], ⟨167, true, (14857/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 14, 40, 25, 105, 29, 83], ⟨169, true, (49527/250000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (49527/250000)⟩, ⟨167, true, (14857/125000)⟩, ⟨357, true, (71009/500000)⟩, ⟨78, false, (39023/62500)⟩, ⟨135, false, (875367/1000000)⟩, ⟨13, true, (23749/200000)⟩, ⟨59, true, (126693/1000000)⟩, ⟨235, true, (89921/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [63, 94, 46, 26, 42, 97, 52], ⟨468, true, (134367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [64, 95, 47, 27, 108, 22, 18], ⟨568, true, (56333/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 85, 48, 110, 44, 91, 1], ⟨478, true, (68801/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [78, 1, 108, 44, 78], ⟨56, false, (558163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [79, 2, 109, 45, 28, 12], ⟨16, true, (127283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 50, 110, 51, 117, 43, 109], ⟨236, true, (62767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 17, 20, 109, 110, 103, 37], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [78, 87, 17, 21, 43, 98, 96], ⟨456, true, (28839/200000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (28839/200000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (62767/500000)⟩, ⟨16, true, (127283/1000000)⟩, ⟨56, false, (558163/1000000)⟩, ⟨478, true, (68801/500000)⟩, ⟨568, true, (56333/250000)⟩, ⟨468, true, (134367/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨456, true, (28839/200000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (62767/500000)⟩, ⟨16, true, (127283/1000000)⟩, ⟨56, false, (558163/1000000)⟩, ⟨478, true, (68801/500000)⟩, ⟨568, true, (56333/250000)⟩, ⟨468, true, (134367/1000000)⟩, ⟨169, true, (49527/250000)⟩, ⟨167, true, (14857/125000)⟩, ⟨357, true, (71009/500000)⟩, ⟨135, false, (875367/1000000)⟩, ⟨13, true, (23749/200000)⟩, ⟨59, true, (126693/1000000)⟩, ⟨45, true, (316943/1000000)⟩, ⟨268, true, (111127/1000000)⟩, ⟨346, true, (12539/100000)⟩, ⟨126, true, (31519/250000)⟩, ⟨356, true, (141261/1000000)⟩, ⟨14, true, (42147/250000)⟩, ⟨345, true, (124633/1000000)⟩, ⟨248, true, (139653/1000000)⟩, ⟨358, true, (70693/500000)⟩, ⟨38, true, (103143/1000000)⟩, ⟨15, true, (23749/200000)⟩, ⟨156, true, (304627/1000000)⟩, ⟨137, true, (304627/1000000)⟩, ⟨247, true, (61913/200000)⟩, ⟨56, true, (321153/1000000)⟩, ⟨25, true, (374029/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52541211601/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 21, 22, 23, 24, 26, 28, 29, 30, 32, 36, 40, 43, 49, 51, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [40, 49, 15, 17, 27, 56, 5], ⟨467, true, (30973/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 26, 64, 19, 81, 30, 80], ⟨26, true, (15357/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 56, 28, 12, 82, 31, 81], ⟨27, true, (190797/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [41, 11, 64, 66, 14, 56], ⟨156, false, (39179/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 58, 60, 63, 81, 32, 7], ⟨67, true, (135403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [42, 59, 61, 64, 12, 11, 54], ⟨678, true, (24213/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [38, 54, 61, 5, 25, 9, 80], ⟨17, true, (54639/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 16, 59, 61, 27, 73, 23], ⟨347, true, (8461/50000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (8461/50000)⟩, ⟨17, true, (54639/500000)⟩, ⟨678, true, (24213/200000)⟩, ⟨67, true, (135403/1000000)⟩, ⟨156, false, (39179/62500)⟩, ⟨27, true, (190797/1000000)⟩, ⟨26, true, (15357/125000)⟩, ⟨467, true, (30973/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 40, [5, 84, 76], ⟨25, true, (376797/1000000)⟩⟩, ⟨.polynomial 41, [86, 82, 16], ⟨48, true, (320367/1000000)⟩⟩, ⟨.polynomial 42, [86, 5, 62], ⟨56, true, (321403/1000000)⟩⟩, ⟨.polynomial 43, [14, 84, 60], ⟨18, true, (313283/1000000)⟩⟩, ⟨.polynomial 44, [14, 79, 74], ⟨237, true, (155767/500000)⟩⟩, ⟨.polynomial 45, [15, 44, 74], ⟨239, true, (3537/10000)⟩⟩, ⟨.polynomial 46, [85, 83, 14], ⟨245, true, (66039/200000)⟩⟩, ⟨.polynomial 49, [7, 75, 70], ⟨349, true, (17761/50000)⟩⟩]
def state33 : List Endpoint := [⟨349, true, (17761/50000)⟩, ⟨245, true, (66039/200000)⟩, ⟨239, true, (3537/10000)⟩, ⟨237, true, (155767/500000)⟩, ⟨18, true, (313283/1000000)⟩, ⟨56, true, (321403/1000000)⟩, ⟨48, true, (320367/1000000)⟩, ⟨25, true, (376797/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [26, 76, 66], ⟨359, true, (164009/500000)⟩⟩, ⟨.polynomial 51, [80, 79, 26], ⟨137, true, (38107/125000)⟩⟩, ⟨.polynomial 52, [81, 19, 67], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 53, [82, 80, 27], ⟨139, true, (96027/250000)⟩⟩, ⟨.polynomial 56, [74, 72, 29], ⟨156, true, (38107/125000)⟩⟩, ⟨.polynomial 2, [101, 96, 12, 44, 66], ⟨28, true, (14747/125000)⟩⟩, ⟨.polynomial 3, [100, 95, 45, 11, 66], ⟨36, true, (55729/500000)⟩⟩, ⟨.polynomial 72, [47, 96, 12, 11, 67], ⟨16, true, (127477/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (127477/1000000)⟩, ⟨36, true, (55729/500000)⟩, ⟨28, true, (14747/125000)⟩, ⟨156, true, (38107/125000)⟩, ⟨139, true, (96027/250000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (38107/125000)⟩, ⟨359, true, (164009/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [99, 98, 37, 12, 67], ⟨15, true, (2973/25000)⟩⟩, ⟨.polynomial 57, [97, 95, 11, 46, 64], ⟨234, true, (16249/125000)⟩⟩, ⟨.polynomial 7, [106, 48, 104, 98, 68], ⟨38, true, (12897/125000)⟩⟩, ⟨.polynomial 8, [47, 8, 92, 91, 62], ⟨358, true, (141561/1000000)⟩⟩, ⟨.polynomial 58, [2, 86, 13, 93, 62], ⟨248, true, (6993/50000)⟩⟩, ⟨.polynomial 60, [94, 86, 13, 87, 63], ⟨489, true, (136223/1000000)⟩⟩, ⟨.polynomial 69, [108, 88, 44, 2, 74], ⟨345, true, (4993/40000)⟩⟩, ⟨.polynomial 70, [107, 37, 106, 83, 35], ⟨578, true, (153177/1000000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (153177/1000000)⟩, ⟨345, true, (4993/40000)⟩, ⟨489, true, (136223/1000000)⟩, ⟨248, true, (6993/50000)⟩, ⟨358, true, (141561/1000000)⟩, ⟨38, true, (12897/125000)⟩, ⟨234, true, (16249/125000)⟩, ⟨15, true, (2973/25000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨578, true, (153177/1000000)⟩, ⟨345, true, (4993/40000)⟩, ⟨489, true, (136223/1000000)⟩, ⟨248, true, (6993/50000)⟩, ⟨358, true, (141561/1000000)⟩, ⟨38, true, (12897/125000)⟩, ⟨15, true, (2973/25000)⟩, ⟨16, true, (127477/1000000)⟩, ⟨36, true, (55729/500000)⟩, ⟨28, true, (14747/125000)⟩, ⟨156, true, (38107/125000)⟩, ⟨139, true, (96027/250000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (38107/125000)⟩, ⟨359, true, (164009/500000)⟩, ⟨237, true, (155767/500000)⟩, ⟨18, true, (313283/1000000)⟩, ⟨56, true, (321403/1000000)⟩, ⟨48, true, (320367/1000000)⟩, ⟨25, true, (376797/1000000)⟩, ⟨17, true, (54639/500000)⟩, ⟨678, true, (24213/200000)⟩, ⟨67, true, (135403/1000000)⟩, ⟨27, true, (190797/1000000)⟩, ⟨26, true, (15357/125000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (62767/500000)⟩, ⟨56, false, (558163/1000000)⟩, ⟨478, true, (68801/500000)⟩, ⟨13, true, (23749/200000)⟩, ⟨45, true, (316943/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 33, 34, 36, 37, 44, 46, 62, 65, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [46, 5, 55, 68, 14, 66, 39], ⟨356, true, (141283/1000000)⟩⟩, ⟨.polynomial 62, [59, 25, 7, 27, 30, 63, 42], ⟨126, true, (126907/1000000)⟩⟩, ⟨.polynomial 64, [5, 57, 4, 28, 65, 27, 38], ⟨346, true, (25093/200000)⟩⟩, ⟨.polynomial 21, [9, 31, 19, 56, 71, 54, 37], ⟨47, true, (26221/200000)⟩⟩, ⟨.polynomial 23, [34, 48, 56, 11, 22, 14, 44], ⟨146, true, (79291/500000)⟩⟩, ⟨.polynomial 29, [1, 74, 58], ⟨45, true, (63421/200000)⟩⟩, ⟨.polynomial 30, [13, 72, 50], ⟨18, true, (313477/1000000)⟩⟩, ⟨.polynomial 31, [33, 69, 6], ⟨235, true, (359817/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (359817/1000000)⟩, ⟨18, true, (313477/1000000)⟩, ⟨45, true, (63421/200000)⟩, ⟨146, true, (79291/500000)⟩, ⟨47, true, (26221/200000)⟩, ⟨346, true, (25093/200000)⟩, ⟨126, true, (126907/1000000)⟩, ⟨356, true, (141283/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 37, [54, 35], ⟨59, true, (126773/1000000)⟩⟩, ⟨.polynomial 39, [10], ⟨135, false, (35007/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [53, 71, 79, 33, 19, 50], ⟨78, false, (624321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [54, 72, 80, 34, 82, 3], ⟨357, true, (35509/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [54, 9, 82, 20, 32, 25, 63], ⟨167, true, (118907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 12, 30, 21, 80, 24, 61], ⟨169, true, (99873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [46, 70, 36, 22, 32, 73, 42], ⟨468, true, (134607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [47, 71, 37, 23, 83, 19, 15], ⟨568, true, (112737/500000)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (112737/500000)⟩, ⟨468, true, (134607/1000000)⟩, ⟨169, true, (99873/500000)⟩, ⟨167, true, (118907/1000000)⟩, ⟨357, true, (35509/250000)⟩, ⟨78, false, (624321/1000000)⟩, ⟨135, false, (35007/40000)⟩, ⟨59, true, (126773/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 63, 38, 85, 34, 68, 1], ⟨478, true, (27563/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [57, 1, 83, 34, 57], ⟨56, false, (558021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [58, 2, 84, 35, 24, 11], ⟨16, true, (127567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 40, 85, 41, 92, 34, 84], ⟨236, true, (125553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 15, 18, 84, 85, 79, 32], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 70, 34, 9, 94, 40, 93], ⟨27, true, (191857/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 71, 73, 75, 92, 39, 3], ⟨67, true, (135489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 72, 74, 76, 8, 7, 67], ⟨678, true, (121127/1000000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (121127/1000000)⟩, ⟨67, true, (135489/1000000)⟩, ⟨27, true, (191857/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (125553/1000000)⟩, ⟨16, true, (127567/1000000)⟩, ⟨56, false, (558021/1000000)⟩, ⟨478, true, (27563/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨678, true, (121127/1000000)⟩, ⟨67, true, (135489/1000000)⟩, ⟨27, true, (191857/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (125553/1000000)⟩, ⟨16, true, (127567/1000000)⟩, ⟨56, false, (558021/1000000)⟩, ⟨478, true, (27563/200000)⟩, ⟨568, true, (112737/500000)⟩, ⟨468, true, (134607/1000000)⟩, ⟨169, true, (99873/500000)⟩, ⟨167, true, (118907/1000000)⟩, ⟨357, true, (35509/250000)⟩, ⟨59, true, (126773/1000000)⟩, ⟨45, true, (63421/200000)⟩, ⟨345, true, (4993/40000)⟩, ⟨358, true, (141561/1000000)⟩, ⟨38, true, (12897/125000)⟩, ⟨15, true, (2973/25000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 25, 28, 29, 30, 55, 56, 57, 58, 59, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 40, [2, 52, 46], ⟨25, true, (377857/1000000)⟩⟩, ⟨.polynomial 41, [54, 50, 10], ⟨48, true, (320607/1000000)⟩⟩, ⟨.polynomial 42, [54, 3, 34], ⟨56, true, (321489/1000000)⟩⟩, ⟨.polynomial 43, [8, 52, 32], ⟨18, true, (313567/1000000)⟩⟩, ⟨.polynomial 44, [8, 49, 45], ⟨237, true, (311553/1000000)⟩⟩, ⟨.polynomial 50, [17, 44, 35], ⟨359, true, (82009/250000)⟩⟩, ⟨.polynomial 51, [48, 47, 17], ⟨137, true, (304907/1000000)⟩⟩, ⟨.polynomial 52, [49, 10, 36], ⟨138, true, (301077/1000000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (301077/1000000)⟩, ⟨137, true, (304907/1000000)⟩, ⟨359, true, (82009/250000)⟩, ⟨237, true, (311553/1000000)⟩, ⟨18, true, (313567/1000000)⟩, ⟨56, true, (321489/1000000)⟩, ⟨48, true, (320607/1000000)⟩, ⟨25, true, (377857/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [50, 48, 18], ⟨139, true, (192873/500000)⟩⟩, ⟨.polynomial 2, [65, 60, 8, 26, 36], ⟨28, true, (23623/200000)⟩⟩, ⟨.polynomial 3, [64, 59, 27, 7, 36], ⟨36, true, (2787/25000)⟩⟩, ⟨.polynomial 72, [29, 60, 8, 7, 37], ⟨16, true, (127631/1000000)⟩⟩, ⟨.polynomial 5, [63, 62, 25, 8, 37], ⟨15, true, (118989/1000000)⟩⟩, ⟨.polynomial 7, [69, 29, 67, 61, 37], ⟨38, true, (51599/500000)⟩⟩, ⟨.polynomial 8, [29, 6, 58, 57, 35], ⟨358, true, (70821/500000)⟩⟩, ⟨.polynomial 69, [69, 52, 29, 0, 41], ⟨345, true, (1561/12500)⟩⟩]
def state40 : List Endpoint := [⟨345, true, (1561/12500)⟩, ⟨358, true, (70821/500000)⟩, ⟨38, true, (51599/500000)⟩, ⟨15, true, (118989/1000000)⟩, ⟨16, true, (127631/1000000)⟩, ⟨36, true, (2787/25000)⟩, ⟨28, true, (23623/200000)⟩, ⟨139, true, (192873/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 70, [68, 24, 67, 48, 22], ⟨578, true, (153239/1000000)⟩⟩, ⟨.polynomial 18, [48, 3, 57, 68, 11, 66, 42], ⟨356, true, (141291/1000000)⟩⟩, ⟨.polynomial 21, [5, 25, 14, 56, 69, 54, 40], ⟨47, true, (65589/500000)⟩⟩, ⟨.polynomial 29, [0, 71, 57], ⟨45, true, (158589/500000)⟩⟩, ⟨.polynomial 30, [8, 69, 49], ⟨18, true, (313631/1000000)⟩⟩, ⟨.polynomial 31, [25, 68, 3], ⟨235, true, (89961/250000)⟩⟩, ⟨.polynomial 37, [53, 28], ⟨59, true, (31703/250000)⟩⟩, ⟨.polynomial 39, [7], ⟨135, false, (10939/12500)⟩⟩]
def state41 : List Endpoint := [⟨135, false, (10939/12500)⟩, ⟨59, true, (31703/250000)⟩, ⟨235, true, (89961/250000)⟩, ⟨18, true, (313631/1000000)⟩, ⟨45, true, (158589/500000)⟩, ⟨47, true, (65589/500000)⟩, ⟨356, true, (141291/1000000)⟩, ⟨578, true, (153239/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [52, 70, 76, 26, 14, 50], ⟨78, false, (312151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [53, 71, 77, 27, 79, 3], ⟨357, true, (142039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 8, 23, 15, 76, 17, 59], ⟨169, true, (25047/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [47, 68, 28, 16, 25, 71, 34], ⟨468, true, (67341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [48, 69, 29, 17, 79, 13, 11], ⟨568, true, (11277/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [35, 61, 30, 81, 27, 66, 1], ⟨478, true, (137879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [56, 1, 79, 27, 56], ⟨56, false, (111591/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [57, 2, 80, 28, 18, 10], ⟨16, true, (127661/1000000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (127661/1000000)⟩, ⟨56, false, (111591/200000)⟩, ⟨478, true, (137879/1000000)⟩, ⟨568, true, (11277/50000)⟩, ⟨468, true, (67341/500000)⟩, ⟨169, true, (25047/125000)⟩, ⟨357, true, (142039/1000000)⟩, ⟨78, false, (312151/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 32, 81, 33, 88, 27, 80], ⟨236, true, (125557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [9, 67, 26, 7, 89, 32, 88], ⟨27, true, (192249/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 68, 70, 72, 87, 31, 2], ⟨67, true, (67759/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 69, 71, 73, 7, 6, 64], ⟨678, true, (2423/20000)⟩⟩, ⟨.polynomial 40, [2, 88, 82], ⟨25, true, (378249/1000000)⟩⟩, ⟨.polynomial 42, [89, 2, 69], ⟨56, true, (160759/500000)⟩⟩, ⟨.polynomial 43, [6, 87, 67], ⟨18, true, (313661/1000000)⟩⟩, ⟨.polynomial 68, [6, 86, 21], ⟨235, true, (44981/125000)⟩⟩]
def state43 : List Endpoint := [⟨235, true, (44981/125000)⟩, ⟨18, true, (313661/1000000)⟩, ⟨56, true, (160759/500000)⟩, ⟨25, true, (378249/1000000)⟩, ⟨678, true, (2423/20000)⟩, ⟨67, true, (67759/500000)⟩, ⟨27, true, (192249/1000000)⟩, ⟨236, true, (125557/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨235, true, (44981/125000)⟩, ⟨18, true, (313661/1000000)⟩, ⟨56, true, (160759/500000)⟩, ⟨25, true, (378249/1000000)⟩, ⟨678, true, (2423/20000)⟩, ⟨67, true, (67759/500000)⟩, ⟨27, true, (192249/1000000)⟩, ⟨236, true, (125557/1000000)⟩, ⟨56, false, (111591/200000)⟩, ⟨478, true, (137879/1000000)⟩, ⟨568, true, (11277/50000)⟩, ⟨169, true, (25047/125000)⟩, ⟨357, true, (142039/1000000)⟩, ⟨59, true, (31703/250000)⟩, ⟨45, true, (158589/500000)⟩, ⟨345, true, (1561/12500)⟩, ⟨358, true, (70821/500000)⟩, ⟨38, true, (51599/500000)⟩, ⟨15, true, (118989/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 20, 24, 25, 26, 27, 32, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [7, 46, 42], ⟨237, true, (311557/1000000)⟩⟩, ⟨.polynomial 50, [13, 41, 32], ⟨359, true, (328039/1000000)⟩⟩, ⟨.polynomial 53, [45, 43, 13], ⟨139, true, (48297/125000)⟩⟩, ⟨.polynomial 2, [59, 55, 6, 20, 31], ⟨28, true, (118171/1000000)⟩⟩, ⟨.polynomial 3, [59, 54, 21, 6, 31], ⟨36, true, (111491/1000000)⟩⟩, ⟨.polynomial 72, [23, 55, 7, 6, 32], ⟨16, true, (127683/1000000)⟩⟩, ⟨.polynomial 5, [58, 57, 19, 7, 32], ⟨15, true, (119017/1000000)⟩⟩, ⟨.polynomial 7, [63, 23, 62, 56, 32], ⟨38, true, (12901/125000)⟩⟩]
def state44 : List Endpoint := [⟨38, true, (12901/125000)⟩, ⟨15, true, (119017/1000000)⟩, ⟨16, true, (127683/1000000)⟩, ⟨36, true, (111491/1000000)⟩, ⟨28, true, (118171/1000000)⟩, ⟨139, true, (48297/125000)⟩, ⟨359, true, (328039/1000000)⟩, ⟨237, true, (311557/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 8, [23, 27, 53, 52, 30], ⟨358, true, (28333/200000)⟩⟩, ⟨.polynomial 73, [64, 56, 62, 9, 38], ⟨357, true, (3551/25000)⟩⟩, ⟨.polynomial 69, [65, 48, 24, 1, 37], ⟨345, true, (124901/1000000)⟩⟩, ⟨.polynomial 70, [64, 21, 63, 44, 19], ⟨578, true, (153269/1000000)⟩⟩, ⟨.polynomial 18, [44, 4, 53, 64, 10, 62, 38], ⟨356, true, (28259/200000)⟩⟩, ⟨.polynomial 21, [6, 22, 14, 52, 65, 50, 36], ⟨47, true, (65601/500000)⟩⟩, ⟨.polynomial 29, [0, 67, 53], ⟨45, true, (158601/500000)⟩⟩, ⟨.polynomial 30, [9, 65, 45], ⟨18, true, (313683/1000000)⟩⟩]
def state45 : List Endpoint := [⟨18, true, (313683/1000000)⟩, ⟨45, true, (158601/500000)⟩, ⟨47, true, (65601/500000)⟩, ⟨356, true, (28259/200000)⟩, ⟨578, true, (153269/1000000)⟩, ⟨345, true, (124901/1000000)⟩, ⟨357, true, (3551/25000)⟩, ⟨358, true, (28333/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 74, [6, 56, 47], ⟨359, true, (8201/25000)⟩⟩, ⟨.polynomial 37, [49, 25], ⟨59, true, (12683/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [47, 65, 71, 24, 14, 45], ⟨78, false, (124859/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 6, 21, 14, 70, 16, 53], ⟨169, true, (200617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [41, 62, 25, 15, 72, 11, 8], ⟨568, true, (225561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [48, 0, 71, 23, 48], ⟨56, false, (278967/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [49, 1, 72, 24, 15, 6], ⟨16, true, (63847/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [4, 27, 73, 28, 79, 22, 72], ⟨236, true, (62779/500000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (62779/500000)⟩, ⟨16, true, (63847/500000)⟩, ⟨56, false, (278967/500000)⟩, ⟨568, true, (225561/1000000)⟩, ⟨169, true, (200617/1000000)⟩, ⟨78, false, (124859/200000)⟩, ⟨59, true, (12683/100000)⟩, ⟨359, true, (8201/25000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨236, true, (62779/500000)⟩, ⟨16, true, (63847/500000)⟩, ⟨56, false, (278967/500000)⟩, ⟨568, true, (225561/1000000)⟩, ⟨169, true, (200617/1000000)⟩, ⟨59, true, (12683/100000)⟩, ⟨359, true, (8201/25000)⟩, ⟨45, true, (158601/500000)⟩, ⟨356, true, (28259/200000)⟩, ⟨345, true, (124901/1000000)⟩, ⟨358, true, (28333/200000)⟩, ⟨38, true, (12901/125000)⟩, ⟨15, true, (119017/1000000)⟩, ⟨56, true, (160759/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 9, 11, 13, 15, 16, 17, 26, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 28, 30, 32, 45, 13, 1], ⟨67, true, (16941/125000)⟩⟩, ⟨.polynomial 42, [45, 0, 27], ⟨56, true, (40191/125000)⟩⟩, ⟨.polynomial 43, [3, 43, 26], ⟨18, true, (156847/500000)⟩⟩, ⟨.polynomial 68, [3, 42, 11], ⟨235, true, (359853/1000000)⟩⟩, ⟨.polynomial 53, [39, 37, 8], ⟨139, true, (386617/1000000)⟩⟩, ⟨.polynomial 3, [51, 46, 16, 3, 26], ⟨36, true, (13937/125000)⟩⟩, ⟨.polynomial 72, [18, 47, 4, 3, 27], ⟨16, true, (127701/1000000)⟩⟩, ⟨.polynomial 5, [50, 49, 12, 4, 27], ⟨15, true, (29757/250000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (29757/250000)⟩, ⟨16, true, (127701/1000000)⟩, ⟨36, true, (13937/125000)⟩, ⟨139, true, (386617/1000000)⟩, ⟨235, true, (359853/1000000)⟩, ⟨18, true, (156847/500000)⟩, ⟨56, true, (40191/125000)⟩, ⟨67, true, (16941/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 7, [55, 18, 54, 48, 27], ⟨38, true, (103211/1000000)⟩⟩, ⟨.polynomial 8, [18, 23, 46, 45, 26], ⟨358, true, (141673/1000000)⟩⟩, ⟨.polynomial 73, [56, 48, 54, 6, 33], ⟨357, true, (142041/1000000)⟩⟩, ⟨.polynomial 69, [57, 42, 18, 1, 32], ⟨345, true, (124907/1000000)⟩⟩, ⟨.polynomial 70, [56, 15, 55, 38, 14], ⟨578, true, (76639/500000)⟩⟩, ⟨.polynomial 18, [38, 4, 46, 56, 19, 54, 33], ⟨356, true, (8831/62500)⟩⟩, ⟨.polynomial 30, [7, 55, 38], ⟨18, true, (313701/1000000)⟩⟩, ⟨.polynomial 31, [15, 54, 1], ⟨235, true, (179927/500000)⟩⟩]
def state48 : List Endpoint := [⟨235, true, (179927/500000)⟩, ⟨18, true, (313701/1000000)⟩, ⟨356, true, (8831/62500)⟩, ⟨578, true, (76639/500000)⟩, ⟨345, true, (124907/1000000)⟩, ⟨357, true, (142041/1000000)⟩, ⟨358, true, (141673/1000000)⟩, ⟨38, true, (103211/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 37, [41, 18], ⟨59, true, (31709/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [39, 3, 15, 11, 59, 12, 44], ⟨169, true, (50177/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [34, 52, 17, 12, 61, 8, 5], ⟨568, true, (7049/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [40, 0, 60, 17, 40], ⟨56, false, (557927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [41, 1, 61, 18, 12, 5], ⟨16, true, (25541/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 49, 51, 53, 66, 19, 0], ⟨67, true, (33883/250000)⟩⟩, ⟨.polynomial 42, [66, 0, 48], ⟨56, true, (80383/250000)⟩⟩, ⟨.polynomial 43, [2, 64, 47], ⟨18, true, (62741/200000)⟩⟩]
def state49 : List Endpoint := [⟨18, true, (62741/200000)⟩, ⟨56, true, (80383/250000)⟩, ⟨67, true, (33883/250000)⟩, ⟨16, true, (25541/200000)⟩, ⟨56, false, (557927/1000000)⟩, ⟨568, true, (7049/31250)⟩, ⟨169, true, (50177/250000)⟩, ⟨59, true, (31709/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨18, true, (62741/200000)⟩, ⟨56, true, (80383/250000)⟩, ⟨67, true, (33883/250000)⟩, ⟨56, false, (557927/1000000)⟩, ⟨568, true, (7049/31250)⟩, ⟨169, true, (50177/250000)⟩, ⟨59, true, (31709/250000)⟩, ⟨235, true, (179927/500000)⟩, ⟨345, true, (124907/1000000)⟩, ⟨357, true, (142041/1000000)⟩, ⟨38, true, (103211/1000000)⟩, ⟨15, true, (29757/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 7, 8, 12, 13, 15, 16, 38, 39, 40, 41, 42, 44, 45, 46, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 53, [29, 27, 5], ⟨139, true, (96677/250000)⟩⟩, ⟨.polynomial 3, [39, 34, 11, 2, 19], ⟨36, true, (55749/500000)⟩⟩, ⟨.polynomial 72, [13, 35, 3, 2, 20], ⟨16, true, (31927/250000)⟩⟩, ⟨.polynomial 5, [38, 37, 9, 3, 20], ⟨15, true, (14879/125000)⟩⟩, ⟨.polynomial 8, [12, 16, 35, 34, 19], ⟨358, true, (35419/250000)⟩⟩, ⟨.polynomial 70, [41, 9, 40, 26, 8], ⟨578, true, (153281/1000000)⟩⟩, ⟨.polynomial 28, [4, 8, 34], ⟨37, true, (34003/100000)⟩⟩, ⟨.polynomial 30, [4, 40, 27], ⟨18, true, (78427/250000)⟩⟩]
def state50 : List Endpoint := [⟨18, true, (78427/250000)⟩, ⟨37, true, (34003/100000)⟩, ⟨578, true, (153281/1000000)⟩, ⟨358, true, (35419/250000)⟩, ⟨15, true, (14879/125000)⟩, ⟨16, true, (31927/250000)⟩, ⟨36, true, (55749/500000)⟩, ⟨139, true, (96677/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [27, 17, 44, 1, 42, 7, 30], ⟨179, true, (124163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [23, 37, 11, 7, 44, 4, 3], ⟨568, true, (225571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [28, 0, 43, 11, 6, 2], ⟨16, true, (12771/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 34, 36, 37, 48, 12, 0], ⟨67, true, (135533/1000000)⟩⟩, ⟨.polynomial 42, [48, 0, 33], ⟨56, true, (321533/1000000)⟩⟩, ⟨.polynomial 43, [2, 46, 33], ⟨18, true, (31371/100000)⟩⟩, ⟨.polynomial 54, [39, 38, 5], ⟨149, true, (310163/1000000)⟩⟩, ⟨.polynomial 72, [11, 48, 2, 1, 33], ⟨16, true, (127711/1000000)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (127711/1000000)⟩, ⟨149, true, (310163/1000000)⟩, ⟨18, true, (31371/100000)⟩, ⟨56, true, (321533/1000000)⟩, ⟨67, true, (135533/1000000)⟩, ⟨16, true, (12771/100000)⟩, ⟨568, true, (225571/1000000)⟩, ⟨179, true, (124163/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨16, true, (127711/1000000)⟩, ⟨149, true, (310163/1000000)⟩, ⟨235, true, (179927/500000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩]
theorem retainChecked52 : references state51 [0, 1, 23, 29, 36, 41, 46, 48, 49, 51] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 30, [0, 8, 4], ⟨18, true, (313711/1000000)⟩⟩]
def state52 : List Endpoint := [⟨18, true, (313711/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-313711/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-179927/500000),[])]
def factor2 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-310163/1000000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-122851/1000000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (313711/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((313711/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (179927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((179927/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (310163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((310163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (122851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((122851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(17587/31250)), ((31/251),(516641/1000000)), ((483359/1000000),(220/251)), ((23343/55000),(220/251)), ((459093/1000000),(220/251)), ((13663/31250),(220/251)), ((144581/500000),(353199/500000)), ((43301/200000),(629477/1000000)), ((217297/1000000),(730983/1000000)), ((520861/1000000),(220/251)), ((11042/15625),1), ((31/251),(65127/125000)), ((31/251),(260199/500000)), ((740719/1000000),1)]

def box0 : Box := [((31/251),(17587/31250)), ((31/251),(516641/1000000)), ((483359/1000000),(220/251)), ((23343/55000),(220/251)), ((459093/1000000),(220/251)), ((13663/31250),(220/251)), ((286437/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((217297/1000000),(730983/1000000)), ((520861/1000000),(220/251)), ((10962/15625),1), ((31/251),(532221/1000000)), ((31/251),(260199/500000)), ((740719/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(17587/31250)⟩, ⟨0,5,true,(13663/31250)⟩, ⟨1,1,false,(516641/1000000)⟩, ⟨1,2,true,(483359/1000000)⟩, ⟨2,4,true,(459093/1000000)⟩, ⟨3,13,true,(740719/1000000)⟩, ⟨4,8,true,(217297/1000000)⟩, ⟨5,9,true,(520861/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,6,true,(144581/500000)⟩, ⟨7,10,true,(11042/15625)⟩, ⟨7,11,false,(65127/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state52, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  exact coordinate_bounds p hbox hs hstate52


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true] ++ base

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-671001562089/7843750000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1330798179773/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4105867363/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((119573421/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((4393936942809/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1687955123151/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((79996692759/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((119918893832241/1380500000000000))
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
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨469, false, (20987812189/31500500000)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (2401599304687/3921875000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (592080668323/1375000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (1649344447/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((1649344447/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (20987812189/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((20987812189/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (2251161/3921875) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((2251161/3921875))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (6556753187/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((6556753187/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (2401599304687/3921875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((2401599304687/3921875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1649344447/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1649344447/1968781250))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (1670714/3921875) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-1670714/3921875))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (592080668323/1375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-592080668323/1375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [[(1,[135, 389]), (-1,[358, 139]), (-1,[359, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 74, 66], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [85, 76, 83, 81, 22], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [86, 74, 85, 81, 21], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [83, 69, 82, 77, 18], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [82, 73, 80, 79, 19], ⟨14, true, (29603/250000)⟩⟩, ⟨.polynomial 5, [77, 73, 76, 74, 18], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [67, 61, 64, 63, 17], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [91, 54, 87, 70, 19], ⟨38, true, (243/2500)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (243/2500)⟩, ⟨269, true, (131143/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨14, true, (29603/250000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨568, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 51, 58, 56, 14], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [60, 49, 58, 54, 13], ⟨346, true, (95021/1000000)⟩⟩, ⟨.polynomial 10, [1, 52, 56, 53, 15], ⟨389, true, (124763/1000000)⟩⟩, ⟨.polynomial 11, [6, 47, 87, 49, 28], ⟨148, true, (32193/250000)⟩⟩, ⟨.polynomial 12, [6, 48, 84, 50, 29], ⟨158, true, (73633/250000)⟩⟩, ⟨.polynomial 13, [11, 41, 81, 61, 17], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 14, [83, 47, 82, 2, 14], ⟨14, true, (130169/1000000)⟩⟩, ⟨.polynomial 15, [89, 39, 81, 45, 14], ⟨16, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (102863/1000000)⟩, ⟨14, true, (130169/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, true, (73633/250000)⟩, ⟨148, true, (32193/250000)⟩, ⟨389, true, (124763/1000000)⟩, ⟨346, true, (95021/1000000)⟩, ⟨358, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 39, 9, 47, 18], ⟨279, true, (14397/125000)⟩⟩, ⟨.polynomial 17, [79, 90, 51, 100, 77, 3, 34], ⟨127, true, (27849/200000)⟩⟩, ⟨.polynomial 18, [44, 10, 58, 90, 64, 84, 31], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 19, [93, 8, 85, 65, 91, 59, 37], ⟨568, true, (30101/200000)⟩⟩, ⟨.polynomial 20, [103, 54, 76, 5, 93, 82, 23], ⟨27, true, (6803/50000)⟩⟩, ⟨.polynomial 21, [7, 53, 90, 58, 93, 55, 22], ⟨47, true, (23997/200000)⟩⟩, ⟨.polynomial 22, [70, 54, 65, 59, 13, 56, 23], ⟨347, true, (120553/1000000)⟩⟩, ⟨.polynomial 23, [101, 47, 59, 7, 99, 53, 38], ⟨146, true, (64663/500000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (64663/500000)⟩, ⟨347, true, (120553/1000000)⟩, ⟨47, true, (23997/200000)⟩, ⟨27, true, (6803/50000)⟩, ⟨568, true, (30101/200000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨127, true, (27849/200000)⟩, ⟨279, true, (14397/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [5, 92, 98, 66, 20, 52, 43], ⟨169, true, (57/500)⟩⟩, ⟨.polynomial 25, [16, 92, 97, 66, 17, 52, 44], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [13, 66, 69, 52, 17, 1, 31], ⟨689, true, (134751/1000000)⟩⟩, ⟨.polynomial 27, [6, 100, 83], ⟨25, true, (16103/50000)⟩⟩, ⟨.polynomial 28, [24, 95, 69], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 29, [7, 102, 66], ⟨45, true, (61197/200000)⟩⟩, ⟨.polynomial 30, [14, 96, 54], ⟨18, true, (288863/1000000)⟩⟩, ⟨.polynomial 31, [96, 88, 12], ⟨235, true, (320179/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (320179/1000000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨45, true, (61197/200000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (16103/50000)⟩, ⟨689, true, (134751/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 14, 61], ⟨125, true, (65049/200000)⟩⟩, ⟨.polynomial 33, [90, 86, 13], ⟨258, true, (67301/200000)⟩⟩, ⟨.polynomial 34, [90, 17, 59], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 35, [12, 74, 66], ⟨349, true, (306553/1000000)⟩⟩, ⟨.polynomial 36, [81, 76, 11], ⟨139, true, (3/10)⟩⟩, ⟨.polynomial 37, [63, 53], ⟨59, true, (13999/125000)⟩⟩, ⟨.polynomial 38, [76], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 39, [87], ⟨345, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (13999/125000)⟩, ⟨139, true, (3/10)⟩, ⟨349, true, (306553/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨258, true, (67301/200000)⟩, ⟨125, true, (65049/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [62, 101, 117, 121, 61, 57], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [62, 97, 114, 20, 125, 60], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [63, 98, 115, 21, 39, 57], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [64, 99, 116, 22, 65, 54], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 100, 117, 23, 124, 12], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 101, 118, 24, 117, 11], ⟨578, true, (69447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [66, 36, 123, 42, 116, 90, 80], ⟨167, true, (7103/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 28, 121, 43, 115, 10, 75], ⟨169, true, (15889/100000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (15889/100000)⟩, ⟨167, true, (7103/62500)⟩, ⟨578, true, (69447/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨169, true, (15889/100000)⟩, ⟨167, true, (7103/62500)⟩, ⟨578, true, (69447/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (13999/125000)⟩, ⟨349, true, (306553/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨125, true, (65049/200000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨45, true, (61197/200000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨25, true, (16103/50000)⟩, ⟨689, true, (134751/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨146, true, (64663/500000)⟩, ⟨47, true, (23997/200000)⟩, ⟨356, true, (134179/1000000)⟩, ⟨14, true, (130169/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (592080668323/1375000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 20, 21, 22, 24, 26, 29, 33, 34, 39, 40, 44, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 96, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 120, 121, 122, 124, 125, 128, 130, 132] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [43, 3, 86, 16, 88, 68, 58], ⟨478, true, (122007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [7, 64, 84, 28, 89, 69, 0], ⟨468, true, (125329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 65, 85, 29, 87, 27, 4], ⟨568, true, (203307/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [45, 62, 89, 24, 87, 58, 54], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [11, 54, 87, 90, 92, 62, 2], ⟨478, true, (127011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [46, 2, 87, 92, 46], ⟨56, false, (145047/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [47, 3, 88, 93, 30, 20], ⟨16, true, (10339/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [47, 54, 89, 0, 22, 67, 65], ⟨456, true, (142277/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (142277/1000000)⟩, ⟨16, true, (10339/100000)⟩, ⟨56, false, (145047/250000)⟩, ⟨478, true, (127011/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (203307/1000000)⟩, ⟨468, true, (125329/1000000)⟩, ⟨478, true, (122007/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 27, 90, 91, 100, 89, 88], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [46, 1, 83, 87, 88, 22], ⟨126, true, (163/1600)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 2, 84, 88, 85, 22], ⟨269, true, (33533/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [48, 3, 85, 89, 46, 68], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 32, 2, 90, 92, 80, 76], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [47, 60, 84, 3, 90, 69, 8], ⟨467, true, (117937/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [47, 32, 3, 85, 105, 28, 98], ⟨16, true, (122973/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [47, 68, 81, 37, 107, 32, 106], ⟨26, true, (14663/125000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (14663/125000)⟩, ⟨16, true, (122973/1000000)⟩, ⟨467, true, (117937/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (33533/250000)⟩, ⟨126, true, (163/1600)⟩, ⟨236, true, (120619/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [48, 68, 81, 19, 108, 33, 107], ⟨27, true, (20739/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [48, 17, 79, 83, 86, 28], ⟨346, true, (19747/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [49, 18, 80, 84, 50, 69], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 71, 75, 78, 108, 106, 4], ⟨67, true, (15999/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 72, 76, 79, 18, 17, 67], ⟨678, true, (116109/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 67, 75, 7, 44, 6, 105], ⟨17, true, (102947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [10, 68, 76, 8, 97, 11], ⟨279, true, (61349/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 24, 73, 75, 93, 92, 5], ⟨347, true, (37927/250000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (37927/250000)⟩, ⟨279, true, (61349/500000)⟩, ⟨17, true, (102947/1000000)⟩, ⟨678, true, (116109/1000000)⟩, ⟨67, true, (15999/125000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨346, true, (19747/200000)⟩, ⟨27, true, (20739/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (37927/250000)⟩, ⟨279, true, (61349/500000)⟩, ⟨17, true, (102947/1000000)⟩, ⟨678, true, (116109/1000000)⟩, ⟨67, true, (15999/125000)⟩, ⟨27, true, (20739/125000)⟩, ⟨26, true, (14663/125000)⟩, ⟨16, true, (122973/1000000)⟩, ⟨467, true, (117937/1000000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (33533/250000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨456, true, (142277/1000000)⟩, ⟨56, false, (145047/250000)⟩, ⟨478, true, (127011/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (203307/1000000)⟩, ⟨468, true, (125329/1000000)⟩, ⟨169, true, (15889/100000)⟩, ⟨167, true, (7103/62500)⟩, ⟨357, true, (136693/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (13999/125000)⟩, ⟨45, true, (61197/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 33, 34, 39, 48, 49, 50, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 104, 106, 108, 109, 110, 113, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [5, 78, 69], ⟨25, true, (43989/125000)⟩⟩, ⟨.polynomial 41, [80, 76, 19], ⟨48, true, (311329/1000000)⟩⟩, ⟨.polynomial 42, [80, 6, 53], ⟨56, true, (39249/125000)⟩⟩, ⟨.polynomial 43, [10, 78, 51], ⟨18, true, (308973/1000000)⟩⟩, ⟨.polynomial 44, [16, 72, 66], ⟨237, true, (306619/1000000)⟩⟩, ⟨.polynomial 45, [17, 16, 66], ⟨239, true, (347751/1000000)⟩⟩, ⟨.polynomial 46, [79, 76, 19], ⟨245, true, (328277/1000000)⟩⟩, ⟨.polynomial 47, [80, 75, 15], ⟨247, true, (303937/1000000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (303937/1000000)⟩, ⟨245, true, (328277/1000000)⟩, ⟨239, true, (347751/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨18, true, (308973/1000000)⟩, ⟨56, true, (39249/125000)⟩, ⟨48, true, (311329/1000000)⟩, ⟨25, true, (43989/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [77, 9, 57], ⟨259, true, (154349/500000)⟩⟩, ⟨.polynomial 49, [9, 69, 63], ⟨349, true, (84427/250000)⟩⟩, ⟨.polynomial 50, [31, 70, 59], ⟨359, true, (322693/1000000)⟩⟩, ⟨.polynomial 51, [74, 73, 31], ⟨137, true, (4682/15625)⟩⟩, ⟨.polynomial 52, [75, 21, 60], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 53, [76, 74, 32], ⟨139, true, (34489/100000)⟩⟩, ⟨.polynomial 54, [69, 68, 30], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [23, 69, 62], ⟨469, true, (303937/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (303937/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (34489/100000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (4682/15625)⟩, ⟨359, true, (322693/1000000)⟩, ⟨349, true, (84427/250000)⟩, ⟨259, true, (154349/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [69, 67, 36], ⟨156, true, (4682/15625)⟩⟩, ⟨.polynomial 1, [99, 45, 98, 97, 63], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [100, 95, 17, 48, 62], ⟨28, true, (56331/500000)⟩⟩, ⟨.polynomial 3, [99, 94, 49, 16, 61], ⟨36, true, (108457/1000000)⟩⟩, ⟨.polynomial 5, [97, 96, 46, 16, 60], ⟨15, true, (56557/500000)⟩⟩, ⟨.polynomial 57, [95, 92, 15, 93, 56], ⟨234, true, (55267/500000)⟩⟩, ⟨.polynomial 6, [95, 13, 93, 92, 60], ⟨269, true, (67573/500000)⟩⟩, ⟨.polynomial 7, [105, 52, 103, 97, 62], ⟨38, true, (6229/62500)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (6229/62500)⟩, ⟨269, true, (67573/500000)⟩, ⟨234, true, (55267/500000)⟩, ⟨15, true, (56557/500000)⟩, ⟨36, true, (108457/1000000)⟩, ⟨28, true, (56331/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (4682/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [91, 11, 89, 88, 49], ⟨358, true, (14069/100000)⟩⟩, ⟨.polynomial 58, [3, 82, 18, 90, 49], ⟨248, true, (33341/250000)⟩⟩, ⟨.polynomial 59, [92, 83, 91, 85, 50], ⟨148, true, (26783/125000)⟩⟩, ⟨.polynomial 60, [92, 83, 17, 84, 51], ⟨489, true, (130901/1000000)⟩⟩, ⟨.polynomial 61, [92, 85, 3, 87, 60], ⟨345, true, (15487/125000)⟩⟩, ⟨.polynomial 14, [25, 14, 105, 2, 60], ⟨14, true, (165037/1000000)⟩⟩, ⟨.polynomial 16, [101, 77, 7, 84, 40], ⟨279, true, (3839/31250)⟩⟩, ⟨.polynomial 18, [81, 7, 92, 108, 20, 106, 71], ⟨356, true, (349/2500)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (349/2500)⟩, ⟨279, true, (3839/31250)⟩, ⟨14, true, (165037/1000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨489, true, (130901/1000000)⟩, ⟨148, true, (26783/125000)⟩, ⟨248, true, (33341/250000)⟩, ⟨358, true, (14069/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [96, 38, 11, 44, 14, 102, 76], ⟨126, true, (119913/1000000)⟩⟩, ⟨.polynomial 63, [90, 45, 8, 106, 98, 103, 57], ⟨268, true, (53841/500000)⟩⟩, ⟨.polynomial 64, [8, 95, 6, 46, 105, 43, 69], ⟨346, true, (121427/1000000)⟩⟩, ⟨.polynomial 21, [14, 50, 31, 93, 112, 90, 67], ⟨47, true, (128491/1000000)⟩⟩, ⟨.polynomial 23, [63, 84, 93, 43, 34, 19, 78], ⟨146, true, (37987/250000)⟩⟩, ⟨.polynomial 65, [10, 98, 24, 21, 102, 56, 62], ⟨689, true, (174063/1000000)⟩⟩, ⟨.polynomial 28, [18, 42, 100], ⟨37, true, (329449/1000000)⟩⟩, ⟨.polynomial 29, [3, 117, 97], ⟨45, true, (314491/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (314491/1000000)⟩, ⟨37, true, (329449/1000000)⟩, ⟨689, true, (174063/1000000)⟩, ⟨146, true, (37987/250000)⟩, ⟨47, true, (128491/1000000)⟩, ⟨346, true, (121427/1000000)⟩, ⟨268, true, (53841/500000)⟩, ⟨126, true, (119913/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [52, 110, 8], ⟨235, true, (353219/1000000)⟩⟩, ⟨.polynomial 33, [111, 7, 58], ⟨258, true, (403989/1000000)⟩⟩, ⟨.polynomial 34, [111, 11, 91], ⟨259, true, (19303/62500)⟩⟩, ⟨.polynomial 37, [93, 57], ⟨59, true, (60383/500000)⟩⟩, ⟨.polynomial 66, [39, 66], ⟨234, true, (63841/500000)⟩⟩, ⟨.polynomial 67, [24], ⟨13, true, (56557/500000)⟩⟩, ⟨.polynomial 39, [17], ⟨135, false, (109513/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [93, 116, 125, 52, 28, 89], ⟨78, false, (625037/1000000)⟩⟩]
def state14 : List Endpoint := [⟨78, false, (625037/1000000)⟩, ⟨135, false, (109513/125000)⟩, ⟨13, true, (56557/500000)⟩, ⟨234, true, (63841/500000)⟩, ⟨59, true, (60383/500000)⟩, ⟨259, true, (19303/62500)⟩, ⟨258, true, (403989/1000000)⟩, ⟨235, true, (353219/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨78, false, (625037/1000000)⟩, ⟨135, false, (109513/125000)⟩, ⟨13, true, (56557/500000)⟩, ⟨234, true, (63841/500000)⟩, ⟨59, true, (60383/500000)⟩, ⟨259, true, (19303/62500)⟩, ⟨258, true, (403989/1000000)⟩, ⟨235, true, (353219/1000000)⟩, ⟨45, true, (314491/1000000)⟩, ⟨37, true, (329449/1000000)⟩, ⟨689, true, (174063/1000000)⟩, ⟨146, true, (37987/250000)⟩, ⟨47, true, (128491/1000000)⟩, ⟨346, true, (121427/1000000)⟩, ⟨268, true, (53841/500000)⟩, ⟨126, true, (119913/1000000)⟩, ⟨356, true, (349/2500)⟩, ⟨14, true, (165037/1000000)⟩, ⟨345, true, (15487/125000)⟩, ⟨148, true, (26783/125000)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨36, true, (108457/1000000)⟩, ⟨156, true, (4682/15625)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (34489/100000)⟩, ⟨138, true, (59747/200000)⟩, ⟨137, true, (4682/15625)⟩, ⟨247, true, (303937/1000000)⟩, ⟨245, true, (328277/1000000)⟩, ⟨237, true, (306619/1000000)⟩, ⟨18, true, (308973/1000000)⟩, ⟨56, true, (39249/125000)⟩, ⟨48, true, (311329/1000000)⟩, ⟨25, true, (43989/125000)⟩, ⟨17, true, (102947/1000000)⟩, ⟨678, true, (116109/1000000)⟩, ⟨67, true, (15999/125000)⟩, ⟨27, true, (20739/125000)⟩, ⟨16, true, (122973/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨56, false, (145047/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 28, 31, 33, 34, 35, 36, 40, 41, 43, 44, 45, 46, 47, 50, 51, 52, 53, 55, 58, 62, 71, 72, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 82, 90, 38, 92, 7], ⟨357, true, (70573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [61, 83, 91, 39, 90, 7], ⟨578, true, (147989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 15, 93, 24, 37, 29, 71], ⟨167, true, (58691/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 19, 35, 25, 91, 28, 69], ⟨169, true, (45809/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 3, 94, 13, 37, 83, 75], ⟨478, true, (64079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [47, 81, 42, 27, 38, 84, 0], ⟨468, true, (131423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [48, 82, 43, 28, 95, 26, 4], ⟨568, true, (223931/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 79, 97, 19, 95, 31, 73], ⟨179, true, (15181/125000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨568, true, (223931/1000000)⟩, ⟨468, true, (131423/1000000)⟩, ⟨478, true, (64079/500000)⟩, ⟨169, true, (45809/250000)⟩, ⟨167, true, (58691/500000)⟩, ⟨578, true, (147989/1000000)⟩, ⟨357, true, (70573/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 73, 45, 98, 41, 79, 2], ⟨478, true, (26831/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [65, 2, 96, 41, 65], ⟨56, false, (139891/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [65, 72, 97, 49, 18, 83, 81], ⟨456, true, (4479/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 47, 98, 48, 105, 41, 97], ⟨236, true, (7799/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 1, 95, 97, 96, 17], ⟨269, true, (67583/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 24, 28, 98, 99, 92, 39], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [64, 76, 28, 29, 43, 87, 85], ⟨456, true, (17917/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [65, 77, 29, 30, 43, 84, 6], ⟨467, true, (15311/125000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (15311/125000)⟩, ⟨456, true, (17917/125000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨236, true, (7799/62500)⟩, ⟨456, true, (4479/31250)⟩, ⟨56, false, (139891/250000)⟩, ⟨478, true, (26831/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 26, 3, 30, 109, 47, 104], ⟨16, true, (25261/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [18, 40, 94, 33, 111, 51, 110], ⟨26, true, (120483/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 85, 45, 17, 112, 52, 111], ⟨27, true, (181553/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [67, 15, 94, 96, 20, 85], ⟨156, false, (627403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 87, 89, 92, 111, 52, 3], ⟨67, true, (134201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [68, 88, 90, 93, 15, 14, 83], ⟨678, true, (60219/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [62, 83, 90, 6, 39, 5, 110], ⟨17, true, (108607/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [63, 84, 91, 7, 107, 10], ⟨279, true, (122851/1000000)⟩⟩]
def state17 : List Endpoint := [⟨279, true, (122851/1000000)⟩, ⟨17, true, (108607/1000000)⟩, ⟨678, true, (60219/500000)⟩, ⟨67, true, (134201/1000000)⟩, ⟨156, false, (627403/1000000)⟩, ⟨27, true, (181553/1000000)⟩, ⟨26, true, (120483/1000000)⟩, ⟨16, true, (25261/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨279, true, (122851/1000000)⟩, ⟨17, true, (108607/1000000)⟩, ⟨678, true, (60219/500000)⟩, ⟨67, true, (134201/1000000)⟩, ⟨156, false, (627403/1000000)⟩, ⟨27, true, (181553/1000000)⟩, ⟨26, true, (120483/1000000)⟩, ⟨16, true, (25261/200000)⟩, ⟨467, true, (15311/125000)⟩, ⟨456, true, (17917/125000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨236, true, (7799/62500)⟩, ⟨56, false, (139891/250000)⟩, ⟨478, true, (26831/200000)⟩, ⟨179, true, (15181/125000)⟩, ⟨568, true, (223931/1000000)⟩, ⟨468, true, (131423/1000000)⟩, ⟨169, true, (45809/250000)⟩, ⟨167, true, (58691/500000)⟩, ⟨357, true, (70573/500000)⟩, ⟨13, true, (56557/500000)⟩, ⟨234, true, (63841/500000)⟩, ⟨59, true, (60383/500000)⟩, ⟨45, true, (314491/1000000)⟩, ⟨346, true, (121427/1000000)⟩, ⟨356, true, (349/2500)⟩, ⟨345, true, (15487/125000)⟩, ⟨148, true, (26783/125000)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 26, 27, 28, 32, 37, 40, 42, 43, 44, 45, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 19, 52, 54, 27, 67, 25], ⟨347, true, (33407/200000)⟩⟩, ⟨.polynomial 40, [6, 78, 70], ⟨25, true, (367553/1000000)⟩⟩, ⟨.polynomial 41, [80, 76, 19], ⟨48, true, (317423/1000000)⟩⟩, ⟨.polynomial 42, [80, 6, 55], ⟨56, true, (320201/1000000)⟩⟩, ⟨.polynomial 43, [11, 78, 53], ⟨18, true, (62461/200000)⟩⟩, ⟨.polynomial 68, [17, 75, 31], ⟨235, true, (44673/125000)⟩⟩, ⟨.polynomial 44, [18, 74, 69], ⟨237, true, (4856/15625)⟩⟩, ⟨.polynomial 46, [79, 77, 16], ⟨245, true, (41167/125000)⟩⟩]
def state18 : List Endpoint := [⟨245, true, (41167/125000)⟩, ⟨237, true, (4856/15625)⟩, ⟨235, true, (44673/125000)⟩, ⟨18, true, (62461/200000)⟩, ⟨56, true, (320201/1000000)⟩, ⟨48, true, (317423/1000000)⟩, ⟨25, true, (367553/1000000)⟩, ⟨347, true, (33407/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [80, 76, 16], ⟨247, true, (38561/125000)⟩⟩, ⟨.polynomial 49, [8, 70, 64], ⟨349, true, (70607/200000)⟩⟩, ⟨.polynomial 50, [30, 71, 60], ⟨359, true, (163573/500000)⟩⟩, ⟨.polynomial 51, [75, 74, 30], ⟨137, true, (151691/500000)⟩⟩, ⟨.polynomial 52, [76, 22, 61], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 53, [77, 75, 31], ⟨139, true, (92309/250000)⟩⟩, ⟨.polynomial 54, [70, 69, 29], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 55, [23, 70, 63], ⟨469, true, (38561/125000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (38561/125000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (92309/250000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (151691/500000)⟩, ⟨359, true, (163573/500000)⟩, ⟨349, true, (70607/200000)⟩, ⟨247, true, (38561/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [70, 68, 35], ⟨156, true, (151691/500000)⟩⟩, ⟨.polynomial 2, [98, 93, 15, 47, 62], ⟨28, true, (11543/100000)⟩⟩, ⟨.polynomial 3, [97, 92, 48, 14, 62], ⟨36, true, (22009/200000)⟩⟩, ⟨.polynomial 5, [95, 94, 42, 14, 62], ⟨15, true, (58333/500000)⟩⟩, ⟨.polynomial 7, [101, 49, 99, 93, 62], ⟨38, true, (10309/100000)⟩⟩, ⟨.polynomial 8, [48, 8, 87, 86, 55], ⟨358, true, (141211/1000000)⟩⟩, ⟨.polynomial 58, [44, 80, 14, 88, 55], ⟨248, true, (138897/1000000)⟩⟩, ⟨.polynomial 60, [89, 80, 13, 81, 56], ⟨489, true, (135559/1000000)⟩⟩]
def state20 : List Endpoint := [⟨489, true, (135559/1000000)⟩, ⟨248, true, (138897/1000000)⟩, ⟨358, true, (141211/1000000)⟩, ⟨38, true, (10309/100000)⟩, ⟨15, true, (58333/500000)⟩, ⟨36, true, (22009/200000)⟩, ⟨28, true, (11543/100000)⟩, ⟨156, true, (151691/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 69, [103, 82, 48, 2, 68], ⟨345, true, (124303/1000000)⟩⟩, ⟨.polynomial 70, [102, 41, 101, 77, 38], ⟨578, true, (1907/12500)⟩⟩, ⟨.polynomial 14, [21, 11, 101, 54, 61], ⟨14, true, (84017/500000)⟩⟩, ⟨.polynomial 18, [78, 6, 89, 103, 16, 101, 70], ⟨356, true, (141163/1000000)⟩⟩, ⟨.polynomial 62, [93, 34, 8, 40, 49, 98, 73], ⟨126, true, (15501/125000)⟩⟩, ⟨.polynomial 64, [6, 91, 5, 41, 100, 39, 68], ⟨346, true, (124957/1000000)⟩⟩, ⟨.polynomial 21, [10, 44, 25, 89, 106, 86, 66], ⟨47, true, (65197/500000)⟩⟩, ⟨.polynomial 23, [55, 80, 89, 38, 28, 14, 75], ⟨146, true, (979/6250)⟩⟩]
def state21 : List Endpoint := [⟨146, true, (979/6250)⟩, ⟨47, true, (65197/500000)⟩, ⟨346, true, (124957/1000000)⟩, ⟨126, true, (15501/125000)⟩, ⟨356, true, (141163/1000000)⟩, ⟨14, true, (84017/500000)⟩, ⟨578, true, (1907/12500)⟩, ⟨345, true, (124303/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 71, [113, 48, 26, 106, 30, 42, 77], ⟨268, true, (109833/1000000)⟩⟩, ⟨.polynomial 65, [61, 95, 20, 17, 99, 51, 67], ⟨689, true, (35997/200000)⟩⟩, ⟨.polynomial 28, [15, 37, 97], ⟨37, true, (168623/500000)⟩⟩, ⟨.polynomial 29, [4, 112, 94], ⟨45, true, (158197/500000)⟩⟩, ⟨.polynomial 31, [48, 106, 8], ⟨235, true, (358947/1000000)⟩⟩, ⟨.polynomial 37, [88, 50], ⟨59, true, (126391/1000000)⟩⟩, ⟨.polynomial 67, [18], ⟨13, true, (58333/500000)⟩⟩, ⟨.polynomial 39, [14], ⟨135, false, (875697/1000000)⟩⟩]
def state22 : List Endpoint := [⟨135, false, (875697/1000000)⟩, ⟨13, true, (58333/500000)⟩, ⟨59, true, (126391/1000000)⟩, ⟨235, true, (358947/1000000)⟩, ⟨45, true, (158197/500000)⟩, ⟨37, true, (168623/500000)⟩, ⟨689, true, (35997/200000)⟩, ⟨268, true, (109833/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [87, 109, 117, 45, 22, 84], ⟨78, false, (78083/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [88, 110, 118, 46, 120, 4], ⟨357, true, (70959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [88, 12, 120, 23, 43, 30, 98], ⟨167, true, (59341/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 15, 39, 24, 118, 29, 96], ⟨169, true, (96957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 2, 121, 9, 119, 30, 97], ⟨179, true, (122309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [77, 108, 48, 26, 42, 111, 59], ⟨468, true, (66733/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [78, 109, 49, 27, 122, 24, 20], ⟨568, true, (225103/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [60, 99, 50, 124, 44, 105, 1], ⟨478, true, (2141/15625)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (2141/15625)⟩, ⟨568, true, (225103/1000000)⟩, ⟨468, true, (66733/500000)⟩, ⟨179, true, (122309/1000000)⟩, ⟨169, true, (96957/500000)⟩, ⟨167, true, (59341/500000)⟩, ⟨357, true, (70959/500000)⟩, ⟨78, false, (78083/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨478, true, (2141/15625)⟩, ⟨568, true, (225103/1000000)⟩, ⟨468, true, (66733/500000)⟩, ⟨179, true, (122309/1000000)⟩, ⟨169, true, (96957/500000)⟩, ⟨167, true, (59341/500000)⟩, ⟨357, true, (70959/500000)⟩, ⟨78, false, (78083/125000)⟩, ⟨135, false, (875697/1000000)⟩, ⟨13, true, (58333/500000)⟩, ⟨59, true, (126391/1000000)⟩, ⟨45, true, (158197/500000)⟩, ⟨689, true, (35997/200000)⟩, ⟨268, true, (109833/1000000)⟩, ⟨146, true, (979/6250)⟩, ⟨346, true, (124957/1000000)⟩, ⟨126, true, (15501/125000)⟩, ⟨356, true, (141163/1000000)⟩, ⟨14, true, (84017/500000)⟩, ⟨345, true, (124303/1000000)⟩, ⟨248, true, (138897/1000000)⟩, ⟨358, true, (141211/1000000)⟩, ⟨38, true, (10309/100000)⟩, ⟨15, true, (58333/500000)⟩, ⟨156, true, (151691/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨137, true, (151691/500000)⟩, ⟨247, true, (38561/125000)⟩, ⟨245, true, (41167/125000)⟩, ⟨237, true, (4856/15625)⟩, ⟨18, true, (62461/200000)⟩, ⟨56, true, (320201/1000000)⟩, ⟨25, true, (367553/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨678, true, (60219/500000)⟩, ⟨67, true, (134201/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨148, true, (26783/125000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 28, 31, 35, 36, 39, 40, 41, 43, 44, 46, 48, 50, 51, 59, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [51, 1, 81, 31, 51], ⟨56, false, (69799/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 35, 82, 36, 89, 30, 81], ⟨236, true, (125423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 16, 18, 81, 82, 75, 27], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [50, 59, 16, 19, 31, 70, 68], ⟨456, true, (28787/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [51, 60, 17, 20, 31, 67, 4], ⟨467, true, (61813/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [51, 17, 41, 18, 92, 35, 87], ⟨16, true, (126819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 30, 77, 23, 94, 38, 93], ⟨26, true, (122157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 68, 33, 13, 95, 39, 94], ⟨27, true, (188117/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (188117/1000000)⟩, ⟨26, true, (122157/1000000)⟩, ⟨16, true, (126819/1000000)⟩, ⟨467, true, (61813/500000)⟩, ⟨456, true, (28787/200000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (125423/1000000)⟩, ⟨56, false, (69799/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [53, 12, 77, 79, 16, 68], ⟨156, false, (125421/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 70, 72, 75, 94, 40, 3], ⟨67, true, (13529/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 71, 73, 76, 12, 11, 66], ⟨678, true, (120959/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [49, 66, 73, 6, 29, 5, 93], ⟨17, true, (109127/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 17, 71, 73, 31, 86, 27], ⟨347, true, (169141/1000000)⟩⟩, ⟨.polynomial 40, [5, 97, 89], ⟨25, true, (374117/1000000)⟩⟩, ⟨.polynomial 41, [99, 95, 16], ⟨48, true, (159733/500000)⟩⟩, ⟨.polynomial 42, [99, 5, 74], ⟨56, true, (32129/100000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (32129/100000)⟩, ⟨48, true, (159733/500000)⟩, ⟨25, true, (374117/1000000)⟩, ⟨347, true, (169141/1000000)⟩, ⟨17, true, (109127/1000000)⟩, ⟨678, true, (120959/1000000)⟩, ⟨67, true, (13529/100000)⟩, ⟨156, false, (125421/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 43, [10, 97, 72], ⟨18, true, (312819/1000000)⟩⟩, ⟨.polynomial 68, [15, 94, 34], ⟨235, true, (179793/500000)⟩⟩, ⟨.polynomial 44, [16, 93, 88], ⟨237, true, (311423/1000000)⟩⟩, ⟨.polynomial 45, [17, 55, 88], ⟨239, true, (353589/1000000)⟩⟩, ⟨.polynomial 46, [99, 97, 16], ⟨245, true, (65987/200000)⟩⟩, ⟨.polynomial 47, [100, 96, 16], ⟨247, true, (154813/500000)⟩⟩, ⟨.polynomial 49, [9, 90, 84], ⟨349, true, (355141/1000000)⟩⟩, ⟨.polynomial 50, [29, 91, 80], ⟨359, true, (163959/500000)⟩⟩]
def state26 : List Endpoint := [⟨359, true, (163959/500000)⟩, ⟨349, true, (355141/1000000)⟩, ⟨247, true, (154813/500000)⟩, ⟨245, true, (65987/200000)⟩, ⟨239, true, (353589/1000000)⟩, ⟨237, true, (311423/1000000)⟩, ⟨235, true, (179793/500000)⟩, ⟨18, true, (312819/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 51, [95, 94, 29], ⟨137, true, (152341/500000)⟩⟩, ⟨.polynomial 52, [96, 22, 81], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 53, [97, 95, 30], ⟨139, true, (189957/500000)⟩⟩, ⟨.polynomial 54, [90, 89, 30], ⟨149, true, (308309/1000000)⟩⟩, ⟨.polynomial 56, [89, 87, 33], ⟨156, true, (152341/500000)⟩⟩, ⟨.polynomial 2, [117, 112, 15, 51, 81], ⟨28, true, (58819/500000)⟩⟩, ⟨.polynomial 3, [116, 111, 52, 14, 81], ⟨36, true, (4457/40000)⟩⟩, ⟨.polynomial 72, [54, 112, 15, 14, 82], ⟨16, true, (63523/500000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (63523/500000)⟩, ⟨36, true, (4457/40000)⟩, ⟨28, true, (58819/500000)⟩, ⟨156, true, (152341/500000)⟩, ⟨149, true, (308309/1000000)⟩, ⟨139, true, (189957/500000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨137, true, (152341/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨16, true, (63523/500000)⟩, ⟨36, true, (4457/40000)⟩, ⟨28, true, (58819/500000)⟩, ⟨156, true, (152341/500000)⟩, ⟨149, true, (308309/1000000)⟩, ⟨139, true, (189957/500000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨137, true, (152341/500000)⟩, ⟨359, true, (163959/500000)⟩, ⟨349, true, (355141/1000000)⟩, ⟨247, true, (154813/500000)⟩, ⟨245, true, (65987/200000)⟩, ⟨239, true, (353589/1000000)⟩, ⟨237, true, (311423/1000000)⟩, ⟨235, true, (179793/500000)⟩, ⟨18, true, (312819/1000000)⟩, ⟨56, true, (32129/100000)⟩, ⟨48, true, (159733/500000)⟩, ⟨25, true, (374117/1000000)⟩, ⟨17, true, (109127/1000000)⟩, ⟨678, true, (120959/1000000)⟩, ⟨67, true, (13529/100000)⟩, ⟨27, true, (188117/1000000)⟩, ⟨26, true, (122157/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (125423/1000000)⟩, ⟨56, false, (69799/125000)⟩, ⟨478, true, (2141/15625)⟩, ⟨568, true, (225103/1000000)⟩, ⟨13, true, (58333/500000)⟩, ⟨59, true, (126391/1000000)⟩, ⟨45, true, (158197/500000)⟩, ⟨345, true, (124303/1000000)⟩, ⟨248, true, (138897/1000000)⟩, ⟨358, true, (141211/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨148, true, (26783/125000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 29, 30, 31, 32, 33, 41, 42, 43, 51, 52, 53, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 5, [83, 82, 30, 15, 50], ⟨15, true, (23749/200000)⟩⟩, ⟨.polynomial 57, [81, 79, 13, 34, 47], ⟨234, true, (129669/1000000)⟩⟩, ⟨.polynomial 7, [90, 36, 88, 82, 51], ⟨38, true, (20631/200000)⟩⟩, ⟨.polynomial 8, [35, 9, 76, 75, 44], ⟨358, true, (141419/1000000)⟩⟩, ⟨.polynomial 58, [2, 69, 15, 77, 44], ⟨248, true, (139683/1000000)⟩⟩, ⟨.polynomial 60, [78, 69, 14, 70, 45], ⟨489, true, (136199/1000000)⟩⟩, ⟨.polynomial 69, [92, 71, 37, 2, 57], ⟨345, true, (24937/200000)⟩⟩, ⟨.polynomial 70, [91, 35, 90, 66, 33], ⟨578, true, (38269/250000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (38269/250000)⟩, ⟨345, true, (24937/200000)⟩, ⟨489, true, (136199/1000000)⟩, ⟨248, true, (139683/1000000)⟩, ⟨358, true, (141419/1000000)⟩, ⟨38, true, (20631/200000)⟩, ⟨234, true, (129669/1000000)⟩, ⟨15, true, (23749/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 14, [23, 12, 90, 45, 50], ⟨14, true, (84327/500000)⟩⟩, ⟨.polynomial 18, [67, 6, 78, 92, 17, 90, 59], ⟨356, true, (28253/200000)⟩⟩, ⟨.polynomial 62, [82, 33, 9, 35, 39, 87, 62], ⟨126, true, (126093/1000000)⟩⟩, ⟨.polynomial 64, [6, 80, 5, 36, 89, 35, 57], ⟨346, true, (62703/500000)⟩⟩, ⟨.polynomial 21, [11, 39, 27, 78, 95, 75, 55], ⟨47, true, (13119/100000)⟩⟩, ⟨.polynomial 23, [44, 69, 78, 13, 30, 16, 64], ⟨146, true, (79051/500000)⟩⟩, ⟨.polynomial 71, [102, 42, 28, 95, 32, 38, 66], ⟨268, true, (22229/200000)⟩⟩, ⟨.polynomial 29, [2, 99, 81], ⟨45, true, (31719/100000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (31719/100000)⟩, ⟨268, true, (22229/200000)⟩, ⟨146, true, (79051/500000)⟩, ⟨47, true, (13119/100000)⟩, ⟨346, true, (62703/500000)⟩, ⟨126, true, (126093/1000000)⟩, ⟨356, true, (28253/200000)⟩, ⟨14, true, (84327/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 30, [16, 97, 72], ⟨18, true, (156523/500000)⟩⟩, ⟨.polynomial 31, [42, 94, 7], ⟨235, true, (44961/125000)⟩⟩, ⟨.polynomial 37, [76, 44], ⟨59, true, (126711/1000000)⟩⟩, ⟨.polynomial 67, [18], ⟨13, true, (23749/200000)⟩⟩, ⟨.polynomial 39, [13], ⟨135, false, (175063/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [75, 97, 105, 43, 23, 72], ⟨78, false, (624367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 98, 106, 44, 108, 4], ⟨357, true, (71009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [76, 11, 108, 24, 42, 30, 86], ⟨167, true, (118913/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (118913/1000000)⟩, ⟨357, true, (71009/500000)⟩, ⟨78, false, (624367/1000000)⟩, ⟨135, false, (175063/200000)⟩, ⟨13, true, (23749/200000)⟩, ⟨59, true, (126711/1000000)⟩, ⟨235, true, (44961/125000)⟩, ⟨18, true, (156523/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 14, 40, 25, 106, 29, 84], ⟨169, true, (198171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [64, 95, 46, 26, 42, 98, 52], ⟨468, true, (4199/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [65, 96, 47, 27, 109, 22, 18], ⟨568, true, (2817/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 86, 48, 111, 44, 92, 1], ⟨478, true, (137607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [79, 1, 109, 44, 79], ⟨56, false, (111627/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [80, 2, 110, 45, 28, 12], ⟨16, true, (2547/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 50, 111, 51, 118, 43, 110], ⟨236, true, (62767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 17, 20, 110, 111, 104, 37], ⟨368, true, (4603/40000)⟩⟩]
def state31 : List Endpoint := [⟨368, true, (4603/40000)⟩, ⟨236, true, (62767/500000)⟩, ⟨16, true, (2547/20000)⟩, ⟨56, false, (111627/200000)⟩, ⟨478, true, (137607/1000000)⟩, ⟨568, true, (2817/12500)⟩, ⟨468, true, (4199/31250)⟩, ⟨169, true, (198171/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨368, true, (4603/40000)⟩, ⟨236, true, (62767/500000)⟩, ⟨16, true, (2547/20000)⟩, ⟨56, false, (111627/200000)⟩, ⟨478, true, (137607/1000000)⟩, ⟨568, true, (2817/12500)⟩, ⟨468, true, (4199/31250)⟩, ⟨169, true, (198171/1000000)⟩, ⟨167, true, (118913/1000000)⟩, ⟨357, true, (71009/500000)⟩, ⟨135, false, (175063/200000)⟩, ⟨13, true, (23749/200000)⟩, ⟨59, true, (126711/1000000)⟩, ⟨45, true, (31719/100000)⟩, ⟨268, true, (22229/200000)⟩, ⟨346, true, (62703/500000)⟩, ⟨126, true, (126093/1000000)⟩, ⟨356, true, (28253/200000)⟩, ⟨14, true, (84327/500000)⟩, ⟨345, true, (24937/200000)⟩, ⟨248, true, (139683/1000000)⟩, ⟨358, true, (141419/1000000)⟩, ⟨38, true, (20631/200000)⟩, ⟨15, true, (23749/200000)⟩, ⟨156, true, (152341/500000)⟩, ⟨137, true, (152341/500000)⟩, ⟨247, true, (154813/500000)⟩, ⟨245, true, (65987/200000)⟩, ⟨56, true, (32129/100000)⟩, ⟨25, true, (374117/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨269, true, (67583/500000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (6556753187/7875125000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1670714/3921875)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 20, 21, 22, 23, 25, 27, 28, 29, 31, 35, 39, 42, 43, 48, 50, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [40, 49, 14, 16, 27, 60, 58], ⟨456, true, (28859/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [41, 50, 15, 17, 27, 57, 5], ⟨467, true, (7747/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 26, 66, 19, 83, 31, 82], ⟨26, true, (122867/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 57, 28, 12, 84, 32, 83], ⟨27, true, (190851/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [42, 11, 66, 68, 14, 57], ⟨156, false, (313413/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 59, 61, 64, 83, 33, 7], ⟨67, true, (135553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [43, 60, 62, 65, 12, 11, 55], ⟨678, true, (121147/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [39, 55, 62, 5, 25, 9, 82], ⟨17, true, (54649/500000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (54649/500000)⟩, ⟨678, true, (121147/1000000)⟩, ⟨67, true, (135553/1000000)⟩, ⟨156, false, (313413/500000)⟩, ⟨27, true, (190851/1000000)⟩, ⟨26, true, (122867/1000000)⟩, ⟨467, true, (7747/62500)⟩, ⟨456, true, (28859/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 16, 60, 62, 27, 75, 23], ⟨347, true, (21187/125000)⟩⟩, ⟨.polynomial 40, [5, 86, 78], ⟨25, true, (376851/1000000)⟩⟩, ⟨.polynomial 41, [88, 84, 16], ⟨48, true, (20023/62500)⟩⟩, ⟨.polynomial 42, [88, 5, 63], ⟨56, true, (321553/1000000)⟩⟩, ⟨.polynomial 43, [14, 86, 61], ⟨18, true, (6267/20000)⟩⟩, ⟨.polynomial 44, [14, 81, 76], ⟨237, true, (155767/500000)⟩⟩, ⟨.polynomial 45, [15, 45, 76], ⟨239, true, (3537/10000)⟩⟩, ⟨.polynomial 46, [87, 85, 14], ⟨245, true, (66059/200000)⟩⟩]
def state33 : List Endpoint := [⟨245, true, (66059/200000)⟩, ⟨239, true, (3537/10000)⟩, ⟨237, true, (155767/500000)⟩, ⟨18, true, (6267/20000)⟩, ⟨56, true, (321553/1000000)⟩, ⟨48, true, (20023/62500)⟩, ⟨25, true, (376851/1000000)⟩, ⟨347, true, (21187/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [7, 77, 71], ⟨349, true, (44437/125000)⟩⟩, ⟨.polynomial 50, [26, 78, 67], ⟨359, true, (164009/500000)⟩⟩, ⟨.polynomial 51, [82, 81, 26], ⟨137, true, (304913/1000000)⟩⟩, ⟨.polynomial 52, [83, 19, 68], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 53, [84, 82, 27], ⟨139, true, (384171/1000000)⟩⟩, ⟨.polynomial 56, [75, 73, 29], ⟨156, true, (304913/1000000)⟩⟩, ⟨.polynomial 2, [103, 98, 12, 44, 67], ⟨28, true, (29497/250000)⟩⟩, ⟨.polynomial 3, [102, 97, 45, 11, 67], ⟨36, true, (2787/25000)⟩⟩]
def state34 : List Endpoint := [⟨36, true, (2787/25000)⟩, ⟨28, true, (29497/250000)⟩, ⟨156, true, (304913/1000000)⟩, ⟨139, true, (384171/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (304913/1000000)⟩, ⟨359, true, (164009/500000)⟩, ⟨349, true, (44437/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 72, [47, 98, 12, 11, 68], ⟨16, true, (25511/200000)⟩⟩, ⟨.polynomial 5, [101, 100, 37, 12, 68], ⟨15, true, (14867/125000)⟩⟩, ⟨.polynomial 57, [99, 97, 11, 46, 65], ⟨234, true, (32501/250000)⟩⟩, ⟨.polynomial 7, [108, 48, 106, 100, 69], ⟨38, true, (5159/50000)⟩⟩, ⟨.polynomial 8, [47, 8, 94, 93, 63], ⟨358, true, (141583/1000000)⟩⟩, ⟨.polynomial 58, [2, 87, 13, 95, 63], ⟨248, true, (69947/500000)⟩⟩, ⟨.polynomial 60, [96, 87, 13, 88, 64], ⟨489, true, (136307/1000000)⟩⟩, ⟨.polynomial 69, [110, 89, 44, 2, 75], ⟨345, true, (124873/1000000)⟩⟩]
def state35 : List Endpoint := [⟨345, true, (124873/1000000)⟩, ⟨489, true, (136307/1000000)⟩, ⟨248, true, (69947/500000)⟩, ⟨358, true, (141583/1000000)⟩, ⟨38, true, (5159/50000)⟩, ⟨234, true, (32501/250000)⟩, ⟨15, true, (14867/125000)⟩, ⟨16, true, (25511/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨345, true, (124873/1000000)⟩, ⟨489, true, (136307/1000000)⟩, ⟨248, true, (69947/500000)⟩, ⟨358, true, (141583/1000000)⟩, ⟨38, true, (5159/50000)⟩, ⟨15, true, (14867/125000)⟩, ⟨16, true, (25511/200000)⟩, ⟨36, true, (2787/25000)⟩, ⟨28, true, (29497/250000)⟩, ⟨156, true, (304913/1000000)⟩, ⟨139, true, (384171/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨137, true, (304913/1000000)⟩, ⟨359, true, (164009/500000)⟩, ⟨237, true, (155767/500000)⟩, ⟨18, true, (6267/20000)⟩, ⟨56, true, (321553/1000000)⟩, ⟨48, true, (20023/62500)⟩, ⟨25, true, (376851/1000000)⟩, ⟨17, true, (54649/500000)⟩, ⟨678, true, (121147/1000000)⟩, ⟨67, true, (135553/1000000)⟩, ⟨27, true, (190851/1000000)⟩, ⟨26, true, (122867/1000000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (62767/500000)⟩, ⟨56, false, (111627/200000)⟩, ⟨478, true, (137607/1000000)⟩, ⟨568, true, (2817/12500)⟩, ⟨13, true, (23749/200000)⟩, ⟨45, true, (31719/100000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (1649344447/1968781250)⟩, ⟨25, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 35, 36, 37, 43, 45, 62, 65, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [69, 28, 68, 47, 26], ⟨578, true, (153189/1000000)⟩⟩, ⟨.polynomial 18, [47, 5, 56, 69, 14, 67, 40], ⟨356, true, (35321/250000)⟩⟩, ⟨.polynomial 62, [60, 25, 7, 27, 31, 64, 43], ⟨126, true, (63459/500000)⟩⟩, ⟨.polynomial 64, [5, 58, 4, 28, 66, 27, 39], ⟨346, true, (125481/1000000)⟩⟩, ⟨.polynomial 21, [9, 31, 19, 57, 72, 55, 38], ⟨47, true, (131363/1000000)⟩⟩, ⟨.polynomial 23, [35, 49, 57, 11, 22, 14, 45], ⟨146, true, (79319/500000)⟩⟩, ⟨.polynomial 29, [1, 75, 59], ⟨45, true, (317363/1000000)⟩⟩, ⟨.polynomial 30, [13, 73, 51], ⟨18, true, (62711/200000)⟩⟩]
def state36 : List Endpoint := [⟨18, true, (62711/200000)⟩, ⟨45, true, (317363/1000000)⟩, ⟨146, true, (79319/500000)⟩, ⟨47, true, (131363/1000000)⟩, ⟨346, true, (125481/1000000)⟩, ⟨126, true, (63459/500000)⟩, ⟨356, true, (35321/250000)⟩, ⟨578, true, (153189/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 31, [33, 70, 6], ⟨235, true, (179909/500000)⟩⟩, ⟨.polynomial 37, [55, 35], ⟨59, true, (126781/1000000)⟩⟩, ⟨.polynomial 39, [10], ⟨135, false, (875127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [54, 72, 80, 33, 19, 51], ⟨78, false, (624319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [55, 73, 81, 34, 83, 3], ⟨357, true, (35509/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [55, 9, 83, 20, 32, 25, 64], ⟨167, true, (59483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 12, 30, 21, 81, 24, 62], ⟨169, true, (199819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [47, 71, 36, 22, 32, 74, 42], ⟨468, true, (134609/1000000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (134609/1000000)⟩, ⟨169, true, (199819/1000000)⟩, ⟨167, true, (59483/500000)⟩, ⟨357, true, (35509/250000)⟩, ⟨78, false, (624319/1000000)⟩, ⟨135, false, (875127/1000000)⟩, ⟨59, true, (126781/1000000)⟩, ⟨235, true, (179909/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [48, 72, 37, 23, 84, 19, 15], ⟨568, true, (56373/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 64, 38, 86, 34, 69, 1], ⟨478, true, (68909/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [58, 1, 84, 34, 58], ⟨56, false, (558003/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [59, 2, 85, 35, 24, 11], ⟨16, true, (127651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 40, 86, 41, 93, 34, 85], ⟨236, true, (125553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 15, 18, 85, 86, 80, 32], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 71, 34, 9, 95, 40, 94], ⟨27, true, (191899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 72, 74, 76, 93, 39, 3], ⟨67, true, (33911/250000)⟩⟩]
def state38 : List Endpoint := [⟨67, true, (33911/250000)⟩, ⟨27, true, (191899/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (125553/1000000)⟩, ⟨16, true, (127651/1000000)⟩, ⟨56, false, (558003/1000000)⟩, ⟨478, true, (68909/500000)⟩, ⟨568, true, (56373/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨67, true, (33911/250000)⟩, ⟨27, true, (191899/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (125553/1000000)⟩, ⟨16, true, (127651/1000000)⟩, ⟨56, false, (558003/1000000)⟩, ⟨478, true, (68909/500000)⟩, ⟨568, true, (56373/250000)⟩, ⟨468, true, (134609/1000000)⟩, ⟨169, true, (199819/1000000)⟩, ⟨167, true, (59483/500000)⟩, ⟨357, true, (35509/250000)⟩, ⟨59, true, (126781/1000000)⟩, ⟨45, true, (317363/1000000)⟩, ⟨345, true, (124873/1000000)⟩, ⟨358, true, (141583/1000000)⟩, ⟨38, true, (5159/50000)⟩, ⟨15, true, (14867/125000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 24, 27, 28, 29, 55, 56, 57, 58, 59, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [22, 33, 35, 37, 8, 7, 28], ⟨678, true, (121207/1000000)⟩⟩, ⟨.polynomial 40, [2, 52, 46], ⟨25, true, (377899/1000000)⟩⟩, ⟨.polynomial 41, [54, 50, 10], ⟨48, true, (320609/1000000)⟩⟩, ⟨.polynomial 42, [54, 3, 34], ⟨56, true, (80411/250000)⟩⟩, ⟨.polynomial 43, [8, 52, 32], ⟨18, true, (313651/1000000)⟩⟩, ⟨.polynomial 44, [8, 49, 45], ⟨237, true, (311553/1000000)⟩⟩, ⟨.polynomial 50, [17, 44, 35], ⟨359, true, (82009/250000)⟩⟩, ⟨.polynomial 51, [48, 47, 17], ⟨137, true, (152483/500000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (152483/500000)⟩, ⟨359, true, (82009/250000)⟩, ⟨237, true, (311553/1000000)⟩, ⟨18, true, (313651/1000000)⟩, ⟨56, true, (80411/250000)⟩, ⟨48, true, (320609/1000000)⟩, ⟨25, true, (377899/1000000)⟩, ⟨678, true, (121207/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 52, [49, 10, 36], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 53, [50, 48, 18], ⟨139, true, (385819/1000000)⟩⟩, ⟨.polynomial 2, [65, 60, 8, 26, 36], ⟨28, true, (59061/500000)⟩⟩, ⟨.polynomial 3, [64, 59, 27, 7, 36], ⟨36, true, (223/2000)⟩⟩, ⟨.polynomial 72, [29, 60, 8, 7, 37], ⟨16, true, (127719/1000000)⟩⟩, ⟨.polynomial 5, [63, 62, 25, 8, 37], ⟨15, true, (29751/250000)⟩⟩, ⟨.polynomial 7, [69, 29, 67, 61, 37], ⟨38, true, (103201/1000000)⟩⟩, ⟨.polynomial 8, [29, 6, 58, 57, 35], ⟨358, true, (70831/500000)⟩⟩]
def state40 : List Endpoint := [⟨358, true, (70831/500000)⟩, ⟨38, true, (103201/1000000)⟩, ⟨15, true, (29751/250000)⟩, ⟨16, true, (127719/1000000)⟩, ⟨36, true, (223/2000)⟩, ⟨28, true, (59061/500000)⟩, ⟨139, true, (385819/1000000)⟩, ⟨138, true, (301077/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [69, 52, 29, 0, 41], ⟨345, true, (124929/1000000)⟩⟩, ⟨.polynomial 70, [68, 24, 67, 48, 22], ⟨578, true, (153247/1000000)⟩⟩, ⟨.polynomial 18, [48, 3, 57, 68, 11, 66, 42], ⟨356, true, (35323/250000)⟩⟩, ⟨.polynomial 21, [5, 25, 14, 56, 69, 54, 40], ⟨47, true, (65719/500000)⟩⟩, ⟨.polynomial 29, [0, 71, 57], ⟨45, true, (158719/500000)⟩⟩, ⟨.polynomial 30, [8, 69, 49], ⟨18, true, (313719/1000000)⟩⟩, ⟨.polynomial 31, [25, 68, 3], ⟨235, true, (71969/200000)⟩⟩, ⟨.polynomial 37, [53, 28], ⟨59, true, (126817/1000000)⟩⟩]
def state41 : List Endpoint := [⟨59, true, (126817/1000000)⟩, ⟨235, true, (71969/200000)⟩, ⟨18, true, (313719/1000000)⟩, ⟨45, true, (158719/500000)⟩, ⟨47, true, (65719/500000)⟩, ⟨356, true, (35323/250000)⟩, ⟨578, true, (153247/1000000)⟩, ⟨345, true, (124929/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [7], ⟨135, false, (875071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [52, 70, 76, 26, 14, 50], ⟨78, false, (624301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [53, 71, 77, 27, 79, 3], ⟨357, true, (142039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 8, 23, 15, 76, 17, 59], ⟨169, true, (100227/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [47, 68, 28, 16, 25, 71, 34], ⟨468, true, (33671/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [48, 69, 29, 17, 79, 13, 11], ⟨568, true, (45111/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [35, 61, 30, 81, 27, 66, 1], ⟨478, true, (137881/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [56, 1, 79, 27, 56], ⟨56, false, (27897/50000)⟩⟩]
def state42 : List Endpoint := [⟨56, false, (27897/50000)⟩, ⟨478, true, (137881/1000000)⟩, ⟨568, true, (45111/200000)⟩, ⟨468, true, (33671/250000)⟩, ⟨169, true, (100227/500000)⟩, ⟨357, true, (142039/1000000)⟩, ⟨78, false, (624301/1000000)⟩, ⟨135, false, (875071/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [57, 2, 80, 28, 18, 10], ⟨16, true, (127751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 32, 81, 33, 88, 27, 80], ⟨236, true, (125557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [9, 67, 26, 7, 89, 32, 88], ⟨27, true, (6009/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 68, 70, 72, 87, 31, 2], ⟨67, true, (5427/40000)⟩⟩, ⟨.polynomial 42, [87, 0, 67], ⟨56, true, (12867/40000)⟩⟩, ⟨.polynomial 43, [4, 85, 65], ⟨18, true, (313751/1000000)⟩⟩, ⟨.polynomial 50, [11, 76, 67], ⟨359, true, (328039/1000000)⟩⟩, ⟨.polynomial 53, [80, 78, 11], ⟨139, true, (193227/500000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (193227/500000)⟩, ⟨359, true, (328039/1000000)⟩, ⟨18, true, (313751/1000000)⟩, ⟨56, true, (12867/40000)⟩, ⟨67, true, (5427/40000)⟩, ⟨27, true, (6009/31250)⟩, ⟨236, true, (125557/1000000)⟩, ⟨16, true, (127751/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨139, true, (193227/500000)⟩, ⟨359, true, (328039/1000000)⟩, ⟨18, true, (313751/1000000)⟩, ⟨56, true, (12867/40000)⟩, ⟨67, true, (5427/40000)⟩, ⟨27, true, (6009/31250)⟩, ⟨236, true, (125557/1000000)⟩, ⟨56, false, (27897/50000)⟩, ⟨478, true, (137881/1000000)⟩, ⟨568, true, (45111/200000)⟩, ⟨59, true, (126817/1000000)⟩, ⟨45, true, (158719/500000)⟩, ⟨345, true, (124929/1000000)⟩, ⟨358, true, (70831/500000)⟩, ⟨38, true, (103201/1000000)⟩, ⟨15, true, (29751/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (1649344447/1968781250)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 16, 19, 23, 24, 25, 26, 31, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 3, [51, 46, 14, 3, 24], ⟨36, true, (111511/1000000)⟩⟩, ⟨.polynomial 72, [16, 47, 4, 3, 25], ⟨16, true, (63887/500000)⟩⟩, ⟨.polynomial 5, [50, 49, 12, 4, 25], ⟨15, true, (14879/125000)⟩⟩, ⟨.polynomial 7, [55, 16, 54, 48, 25], ⟨38, true, (10321/100000)⟩⟩, ⟨.polynomial 8, [16, 20, 46, 45, 23], ⟨358, true, (28337/200000)⟩⟩, ⟨.polynomial 69, [56, 40, 16, 0, 29], ⟨345, true, (2499/20000)⟩⟩, ⟨.polynomial 70, [55, 15, 54, 36, 13], ⟨578, true, (6131/40000)⟩⟩, ⟨.polynomial 18, [36, 3, 45, 55, 8, 53, 30], ⟨356, true, (8831/62500)⟩⟩]
def state44 : List Endpoint := [⟨356, true, (8831/62500)⟩, ⟨578, true, (6131/40000)⟩, ⟨345, true, (2499/20000)⟩, ⟨358, true, (28337/200000)⟩, ⟨38, true, (10321/100000)⟩, ⟨15, true, (14879/125000)⟩, ⟨16, true, (63887/500000)⟩, ⟨36, true, (111511/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 21, [5, 16, 10, 44, 56, 42, 28], ⟨47, true, (131463/1000000)⟩⟩, ⟨.polynomial 29, [0, 58, 45], ⟨45, true, (317463/1000000)⟩⟩, ⟨.polynomial 30, [8, 56, 37], ⟨18, true, (156887/500000)⟩⟩, ⟨.polynomial 31, [17, 55, 3], ⟨235, true, (359853/1000000)⟩⟩, ⟨.polynomial 37, [41, 19], ⟨59, true, (63417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [39, 56, 62, 18, 64, 1], ⟨357, true, (142041/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [39, 6, 17, 13, 61, 14, 45], ⟨169, true, (100349/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [33, 54, 19, 14, 63, 10, 8], ⟨568, true, (28197/125000)⟩⟩]
def state45 : List Endpoint := [⟨568, true, (28197/125000)⟩, ⟨169, true, (100349/500000)⟩, ⟨357, true, (142041/1000000)⟩, ⟨59, true, (63417/500000)⟩, ⟨235, true, (359853/1000000)⟩, ⟨18, true, (156887/500000)⟩, ⟨45, true, (317463/1000000)⟩, ⟨47, true, (131463/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [40, 0, 62, 19, 40], ⟨56, false, (557919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [41, 1, 63, 20, 14, 6], ⟨16, true, (25557/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 50, 52, 54, 68, 21, 0], ⟨67, true, (27137/200000)⟩⟩, ⟨.polynomial 42, [68, 0, 49], ⟨56, true, (64337/200000)⟩⟩, ⟨.polynomial 43, [2, 66, 47], ⟨18, true, (62757/200000)⟩⟩, ⟨.polynomial 50, [7, 58, 49], ⟨359, true, (328041/1000000)⟩⟩, ⟨.polynomial 53, [62, 60, 7], ⟨139, true, (193349/500000)⟩⟩, ⟨.polynomial 3, [74, 69, 19, 3, 47], ⟨36, true, (27879/250000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (27879/250000)⟩, ⟨139, true, (193349/500000)⟩, ⟨359, true, (328041/1000000)⟩, ⟨18, true, (62757/200000)⟩, ⟨56, true, (64337/200000)⟩, ⟨67, true, (27137/200000)⟩, ⟨16, true, (25557/200000)⟩, ⟨56, false, (557919/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 72, [21, 70, 4, 3, 48], ⟨16, true, (127793/1000000)⟩⟩, ⟨.polynomial 5, [73, 72, 12, 4, 48], ⟨15, true, (119043/1000000)⟩⟩, ⟨.polynomial 7, [78, 21, 77, 71, 48], ⟨38, true, (103213/1000000)⟩⟩, ⟨.polynomial 8, [21, 43, 69, 68, 46], ⟨358, true, (70847/500000)⟩⟩, ⟨.polynomial 69, [79, 63, 18, 0, 52], ⟨345, true, (124957/1000000)⟩⟩, ⟨.polynomial 70, [78, 13, 77, 59, 12], ⟨578, true, (38321/250000)⟩⟩, ⟨.polynomial 18, [59, 3, 68, 78, 8, 76, 53], ⟨356, true, (141297/1000000)⟩⟩, ⟨.polynomial 30, [6, 77, 58], ⟨18, true, (313793/1000000)⟩⟩]
def state47 : List Endpoint := [⟨18, true, (313793/1000000)⟩, ⟨356, true, (141297/1000000)⟩, ⟨578, true, (38321/250000)⟩, ⟨345, true, (124957/1000000)⟩, ⟨358, true, (70847/500000)⟩, ⟨38, true, (103213/1000000)⟩, ⟨15, true, (119043/1000000)⟩, ⟨16, true, (127793/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨18, true, (313793/1000000)⟩, ⟨356, true, (141297/1000000)⟩, ⟨578, true, (38321/250000)⟩, ⟨345, true, (124957/1000000)⟩, ⟨358, true, (70847/500000)⟩, ⟨38, true, (103213/1000000)⟩, ⟨15, true, (119043/1000000)⟩, ⟨36, true, (27879/250000)⟩, ⟨139, true, (193349/500000)⟩, ⟨56, true, (64337/200000)⟩, ⟨67, true, (27137/200000)⟩, ⟨56, false, (557919/1000000)⟩, ⟨357, true, (142041/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (2251161/3921875)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 15, 18, 48, 49, 50, 51, 53, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 37, [22, 11], ⟨59, true, (3171/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [21, 2, 10, 8, 37, 9, 25], ⟨169, true, (200791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [17, 32, 12, 9, 39, 6, 4], ⟨568, true, (14099/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [22, 0, 38, 12, 43, 8], ⟨36, true, (111517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [23, 1, 39, 13, 23], ⟨56, false, (557911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [24, 2, 40, 14, 11, 5], ⟨16, true, (127797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [23, 31, 33, 34, 45, 15, 0], ⟨67, true, (135689/1000000)⟩⟩, ⟨.polynomial 73, [3, 0, 37], ⟨37, true, (170103/500000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (170103/500000)⟩, ⟨67, true, (135689/1000000)⟩, ⟨16, true, (127797/1000000)⟩, ⟨56, false, (557911/1000000)⟩, ⟨36, true, (111517/1000000)⟩, ⟨568, true, (14099/62500)⟩, ⟨169, true, (200791/1000000)⟩, ⟨59, true, (3171/25000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 42, [46, 1, 31], ⟨56, true, (321689/1000000)⟩⟩, ⟨.polynomial 43, [3, 44, 30], ⟨18, true, (313797/1000000)⟩⟩, ⟨.polynomial 53, [41, 39, 8], ⟨139, true, (386791/1000000)⟩⟩, ⟨.polynomial 72, [17, 46, 2, 1, 30], ⟨16, true, (639/5000)⟩⟩, ⟨.polynomial 5, [49, 48, 11, 2, 30], ⟨15, true, (119047/1000000)⟩⟩, ⟨.polynomial 8, [16, 26, 46, 45, 29], ⟨358, true, (141697/1000000)⟩⟩, ⟨.polynomial 70, [52, 11, 51, 37, 9], ⟨578, true, (19161/125000)⟩⟩, ⟨.polynomial 30, [3, 50, 36], ⟨18, true, (1569/5000)⟩⟩]
def state49 : List Endpoint := [⟨18, true, (1569/5000)⟩, ⟨578, true, (19161/125000)⟩, ⟨358, true, (141697/1000000)⟩, ⟨15, true, (119047/1000000)⟩, ⟨16, true, (639/5000)⟩, ⟨139, true, (386791/1000000)⟩, ⟨18, true, (313797/1000000)⟩, ⟨56, true, (321689/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [36, 28, 54, 8, 52, 5, 40], ⟨179, true, (31043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [32, 47, 10, 13, 54, 3, 2], ⟨568, true, (225587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [37, 0, 53, 9, 5, 2], ⟨16, true, (127801/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 44, 46, 47, 58, 10, 0], ⟨67, true, (13569/100000)⟩⟩, ⟨.polynomial 42, [58, 0, 43], ⟨56, true, (32169/100000)⟩⟩, ⟨.polynomial 43, [2, 56, 42], ⟨18, true, (313801/1000000)⟩⟩, ⟨.polynomial 54, [49, 48, 5], ⟨149, true, (77543/250000)⟩⟩, ⟨.polynomial 72, [10, 58, 2, 1, 42], ⟨16, true, (63901/500000)⟩⟩]
def state50 : List Endpoint := [⟨16, true, (63901/500000)⟩, ⟨149, true, (77543/250000)⟩, ⟨18, true, (313801/1000000)⟩, ⟨56, true, (32169/100000)⟩, ⟨67, true, (13569/100000)⟩, ⟨16, true, (127801/1000000)⟩, ⟨568, true, (225587/1000000)⟩, ⟨179, true, (31043/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨16, true, (63901/500000)⟩, ⟨149, true, (77543/250000)⟩, ⟨279, true, (122851/1000000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩]
theorem retainChecked51 : references state50 [0, 1, 38, 45, 51, 56, 58, 59, 61] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 30, [0, 7, 3], ⟨18, true, (156901/500000)⟩⟩]
def state51 : List Endpoint := [⟨18, true, (156901/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-156901/500000),[])]
def factor1 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-77543/250000),[])]
def factor3 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-122851/1000000),[])]
def factor4 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (156901/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((156901/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (77543/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((77543/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (122851/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((122851/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(562693/1000000)), ((31/251),(516641/1000000)), ((483359/1000000),(220/251)), ((23343/55000),(220/251)), ((22959/50000),(220/251)), ((437307/1000000),(220/251)), ((289181/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((108659/500000),(730983/1000000)), ((104177/200000),(220/251)), ((706723/1000000),1), ((31/251),(520941/1000000)), ((31/251),(260199/500000)), ((740771/1000000),1)]

def box0 : Box := [((31/251),(562693/1000000)), ((31/251),(516641/1000000)), ((483359/1000000),(220/251)), ((23343/55000),(220/251)), ((22959/50000),(220/251)), ((437307/1000000),(220/251)), ((289181/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((108659/500000),(730983/1000000)), ((104177/200000),(220/251)), ((706723/1000000),1), ((31/251),(65127/125000)), ((31/251),(260199/500000)), ((740771/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(562693/1000000)⟩, ⟨0,5,true,(437307/1000000)⟩, ⟨1,4,true,(22959/50000)⟩, ⟨2,13,true,(740771/1000000)⟩, ⟨3,8,true,(108659/500000)⟩, ⟨4,9,true,(104177/200000)⟩, ⟨5,6,true,(289181/1000000)⟩, ⟨6,10,true,(706723/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,11,false,(520941/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_bounds p hbox hs hstate51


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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmmpmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmp
