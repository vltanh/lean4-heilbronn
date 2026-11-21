module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmmmpmm

/-! The scalar contradiction of the CR/FS route Rpmmmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmpmmp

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (8,9,6) true, Bracket.fact (3,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((29591313267/627500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-618027375357/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((126570042169/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((599382533073/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((18189127/196878125))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-371178491093/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((38197163267/627500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((260467460123/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1252616836619/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb16 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (3,5,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (342555187889/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((342555187889/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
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
def rel : Relation := Relation.plucker ⟨0,4,5,8,9⟩
def clause : Clause := [[(-1,[45, 89]), (-1,[48, 59]), (1,[49, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (-1,[569, 234]), (1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (1,[69, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (-1,[57, 249]), (1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 3 4 5 6
def clause : Clause := [[(-1,[345, 689]), (1,[456, 389]), (-1,[356, 489]), (-1,[346, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (5,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := earSupportTerms (5,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 8 9 2 3 5 6
def clause : Clause := [[(-1,[235, 689]), (-1,[356, 289]), (1,[256, 389]), (-1,[236, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 6 0 2 5 8
def clause : Clause := [[(-1,[25, 368]), (1,[258, 36]), (-1,[58, 236]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 1 2 4 7 9
def clause : Clause := [[(-1,[247, 159]), (-1,[479, 125]), (1,[279, 145]), (-1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 5 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 75, 24], ⟨78, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [88, 75, 86, 81, 18], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [86, 76, 0, 78, 20], ⟨18, true, (107453/1000000)⟩⟩, ⟨.polynomial 3, [82, 71, 80, 76, 17], ⟨49, true, (29603/250000)⟩⟩, ⟨.polynomial 4, [91, 47, 86, 69, 20], ⟨235, true, (115537/1000000)⟩⟩, ⟨.polynomial 5, [82, 41, 1, 42, 20], ⟨489, true, (32193/250000)⟩⟩, ⟨.polynomial 6, [81, 61, 80, 62, 24], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [81, 43, 80, 44, 22], ⟨589, true, (9161/31250)⟩⟩]
def state0 : List Endpoint := [⟨589, true, (9161/31250)⟩, ⟨578, true, (131143/1000000)⟩, ⟨489, true, (32193/250000)⟩, ⟨235, true, (115537/1000000)⟩, ⟨49, true, (29603/250000)⟩, ⟨18, true, (107453/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨78, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 0, 82, 35, 9], ⟨59, true, (109379/1000000)⟩⟩, ⟨.polynomial 9, [7, 52, 83, 74, 18], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 10, [84, 31, 81, 3, 9], ⟨568, true, (22227/200000)⟩⟩, ⟨.polynomial 11, [2, 5, 79, 47, 11], ⟨49, true, (129847/1000000)⟩⟩, ⟨.polynomial 12, [58, 73, 41, 79, 57, 74, 23], ⟨136, true, (38003/250000)⟩⟩, ⟨.polynomial 13, [58, 72, 38, 80, 55, 74, 24], ⟨369, true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [52, 68, 37, 76, 44, 72, 16], ⟨127, true, (76933/500000)⟩⟩, ⟨.polynomial 15, [101, 60, 76, 97, 93, 10, 22], ⟨26, true, (132323/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (132323/1000000)⟩, ⟨127, true, (76933/500000)⟩, ⟨369, true, (112813/1000000)⟩, ⟨136, true, (38003/250000)⟩, ⟨49, true, (129847/1000000)⟩, ⟨568, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨59, true, (109379/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 98, 86, 61, 87, 60, 22], ⟨67, true, (128681/1000000)⟩⟩, ⟨.polynomial 17, [88, 59, 37, 99, 85, 62, 23], ⟨69, true, (79367/500000)⟩⟩, ⟨.polynomial 18, [79, 60, 50, 13, 77, 63, 25], ⟨269, true, (108827/1000000)⟩⟩, ⟨.polynomial 19, [41, 70, 49, 65, 53, 63, 24], ⟨147, true, (98363/1000000)⟩⟩, ⟨.polynomial 20, [94, 50, 88, 58, 11, 51, 20], ⟨47, true, (28437/200000)⟩⟩, ⟨.polynomial 21, [106, 51, 77, 9, 96, 80, 23], ⟨27, true, (13289/100000)⟩⟩, ⟨.polynomial 22, [59, 91, 96, 52, 99, 45, 37], ⟨789, true, (71839/500000)⟩⟩, ⟨.polynomial 23, [99, 0, 20, 46, 97, 45, 24], ⟨79, true, (104723/1000000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (104723/1000000)⟩, ⟨789, true, (71839/500000)⟩, ⟨27, true, (13289/100000)⟩, ⟨47, true, (28437/200000)⟩, ⟨147, true, (98363/1000000)⟩, ⟨269, true, (108827/1000000)⟩, ⟨69, true, (79367/500000)⟩, ⟨67, true, (128681/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 46, 82, 54, 86, 47, 27], ⟨279, true, (79367/500000)⟩⟩, ⟨.polynomial 25, [76, 47, 71, 55, 75, 48, 28], ⟨379, true, (18223/100000)⟩⟩, ⟨.polynomial 26, [77, 46, 71, 20, 75, 18, 30], ⟨456, true, (11809/125000)⟩⟩, ⟨.polynomial 27, [11, 105, 88], ⟨24, true, (318323/1000000)⟩⟩, ⟨.polynomial 28, [6, 103, 84], ⟨25, true, (31889/100000)⟩⟩, ⟨.polynomial 29, [8, 104, 67], ⟨45, true, (65637/200000)⟩⟩, ⟨.polynomial 30, [105, 13, 56], ⟨56, true, (314681/1000000)⟩⟩, ⟨.polynomial 31, [14, 102, 52], ⟨78, true, (314681/1000000)⟩⟩]
def state3 : List Endpoint := [⟨78, true, (314681/1000000)⟩, ⟨56, true, (314681/1000000)⟩, ⟨45, true, (65637/200000)⟩, ⟨25, true, (31889/100000)⟩, ⟨24, true, (318323/1000000)⟩, ⟨456, true, (11809/125000)⟩, ⟨379, true, (18223/100000)⟩, ⟨279, true, (79367/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [103, 14, 52], ⟨89, true, (172367/500000)⟩⟩, ⟨.polynomial 33, [89, 18, 61], ⟨125, true, (169933/500000)⟩⟩, ⟨.polynomial 34, [91, 86, 23], ⟨258, true, (59427/200000)⟩⟩, ⟨.polynomial 35, [91, 10, 58], ⟨259, true, (172367/500000)⟩⟩, ⟨.polynomial 36, [88, 17, 56], ⟨289, true, (294827/1000000)⟩⟩, ⟨.polynomial 37, [86, 82, 10], ⟨345, true, (35059/125000)⟩⟩, ⟨.polynomial 38, [82, 12, 61], ⟨359, true, (36823/100000)⟩⟩, ⟨.polynomial 39, [79, 25, 59], ⟨389, true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨389, true, (298813/1000000)⟩, ⟨359, true, (36823/100000)⟩, ⟨345, true, (35059/125000)⟩, ⟨289, true, (294827/1000000)⟩, ⟨259, true, (172367/500000)⟩, ⟨258, true, (59427/200000)⟩, ⟨125, true, (169933/500000)⟩, ⟨89, true, (172367/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨389, true, (298813/1000000)⟩, ⟨359, true, (36823/100000)⟩, ⟨345, true, (35059/125000)⟩, ⟨289, true, (294827/1000000)⟩, ⟨259, true, (172367/500000)⟩, ⟨258, true, (59427/200000)⟩, ⟨125, true, (169933/500000)⟩, ⟨89, true, (172367/500000)⟩, ⟨78, true, (314681/1000000)⟩, ⟨56, true, (314681/1000000)⟩, ⟨45, true, (65637/200000)⟩, ⟨25, true, (31889/100000)⟩, ⟨24, true, (318323/1000000)⟩, ⟨379, true, (18223/100000)⟩, ⟨79, true, (104723/1000000)⟩, ⟨789, true, (71839/500000)⟩, ⟨27, true, (13289/100000)⟩, ⟨47, true, (28437/200000)⟩, ⟨147, true, (98363/1000000)⟩, ⟨69, true, (79367/500000)⟩, ⟨67, true, (128681/1000000)⟩, ⟨26, true, (132323/1000000)⟩, ⟨127, true, (76933/500000)⟩, ⟨136, true, (38003/250000)⟩, ⟨568, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨235, true, (115537/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 29, 30, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 73, 75, 76, 77, 78, 79, 81, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 100, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 118, 121, 122, 123, 124, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [61, 18, 55], ⟨145, true, (284363/1000000)⟩⟩, ⟨.polynomial 41, [10, 47], ⟨256, true, (3201/31250)⟩⟩, ⟨.polynomial 42, [12, 32], ⟨49, true, (173757/1000000)⟩⟩, ⟨.polynomial 43, [55, 33], ⟨469, true, (36929/250000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (715637/1000000)⟩⟩, ⟨.polynomial 45, [7], ⟨135, false, (89941/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [53, 82, 94, 27, 52, 49], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [53, 81, 92, 23, 34, 49], ⟨78, false, (626307/1000000)⟩⟩]
def state5 : List Endpoint := [⟨78, false, (626307/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (89941/125000)⟩, ⟨134, false, (715637/1000000)⟩, ⟨469, true, (36929/250000)⟩, ⟨49, true, (173757/1000000)⟩, ⟨256, true, (3201/31250)⟩, ⟨145, true, (284363/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [54, 82, 93, 24, 55, 47], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [55, 83, 94, 25, 98, 89, 3], ⟨137, false, (500499/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [56, 84, 95, 26, 94, 15], ⟨578, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 64, 31, 96, 98, 71, 68], ⟨478, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 36, 94, 21, 105, 38, 91], ⟨236, true, (95391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [55, 2, 21, 98, 106, 39, 92], ⟨237, true, (101091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [6, 63, 96, 34, 98, 3], ⟨568, true, (122887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [55, 63, 34, 97, 25, 75, 74], ⟨456, true, (137689/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (137689/1000000)⟩, ⟨568, true, (122887/1000000)⟩, ⟨237, true, (101091/1000000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨478, true, (60987/500000)⟩, ⟨578, true, (133587/1000000)⟩, ⟨137, false, (500499/1000000)⟩, ⟨247, false, (597/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,7, false⟩, [56, 64, 35, 98, 33, 4, 72], ⟨467, true, (20693/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [8, 0, 89, 93, 96, 84, 79], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [56, 73, 40, 92, 5, 83, 41], ⟨367, true, (99803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [54, 3, 84, 88, 112, 31, 30], ⟨26, true, (33181/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [55, 4, 85, 89, 6, 95, 94], ⟨267, true, (31247/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [16, 79, 44, 90, 34, 77, 71], ⟨679, true, (20919/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [56, 7, 4, 87, 100, 26, 25], ⟨269, true, (44739/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [57, 8, 5, 88, 24, 23], ⟨369, true, (63157/500000)⟩⟩]
def state7 : List Endpoint := [⟨369, true, (63157/500000)⟩, ⟨269, true, (44739/250000)⟩, ⟨679, true, (20919/200000)⟩, ⟨267, true, (31247/250000)⟩, ⟨26, true, (33181/200000)⟩, ⟨367, true, (99803/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨467, true, (20693/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [56, 72, 0, 6, 26, 84, 83], ⟨456, true, (151147/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [57, 73, 1, 7, 93, 13, 81], ⟨467, true, (123373/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [56, 77, 82, 87, 38, 37, 117], ⟨27, true, (180173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [57, 78, 83, 88, 115, 36, 46], ⟨67, true, (148527/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [58, 79, 84, 89, 115, 112, 35], ⟨78, true, (92969/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [59, 80, 85, 90, 106, 35, 102], ⟨127, true, (204723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [60, 81, 86, 91, 100, 96, 93], ⟨137, true, (110529/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [61, 82, 87, 92, 88, 16, 79], ⟨678, true, (49387/500000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (49387/500000)⟩, ⟨137, true, (110529/500000)⟩, ⟨127, true, (204723/1000000)⟩, ⟨78, true, (92969/250000)⟩, ⟨67, true, (148527/1000000)⟩, ⟨27, true, (180173/1000000)⟩, ⟨467, true, (123373/1000000)⟩, ⟨456, true, (151147/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨678, true, (49387/500000)⟩, ⟨137, true, (110529/500000)⟩, ⟨127, true, (204723/1000000)⟩, ⟨78, true, (92969/250000)⟩, ⟨67, true, (148527/1000000)⟩, ⟨27, true, (180173/1000000)⟩, ⟨467, true, (123373/1000000)⟩, ⟨456, true, (151147/1000000)⟩, ⟨269, true, (44739/250000)⟩, ⟨679, true, (20919/200000)⟩, ⟨267, true, (31247/250000)⟩, ⟨26, true, (33181/200000)⟩, ⟨367, true, (99803/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨568, true, (122887/1000000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨478, true, (60987/500000)⟩, ⟨578, true, (133587/1000000)⟩, ⟨137, false, (500499/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨469, true, (36929/250000)⟩, ⟨49, true, (173757/1000000)⟩, ⟨256, true, (3201/31250)⟩, ⟨359, true, (36823/100000)⟩, ⟨89, true, (172367/500000)⟩, ⟨79, true, (104723/1000000)⟩, ⟨789, true, (71839/500000)⟩, ⟨147, true, (98363/1000000)⟩, ⟨38, true, (55607/500000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 28, 29, 30, 33, 39, 46, 47, 50, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [77, 46], ⟨258, true, (322933/1000000)⟩⟩, ⟨.polynomial 47, [12, 82, 70], ⟨24, true, (70381/200000)⟩⟩, ⟨.polynomial 48, [7, 80, 70], ⟨25, true, (366173/1000000)⟩⟩, ⟨.polynomial 49, [81, 7, 54], ⟨56, true, (334527/1000000)⟩⟩, ⟨.polynomial 50, [73, 27, 11], ⟨245, true, (346579/1000000)⟩⟩, ⟨.polynomial 51, [74, 15, 11], ⟨247, true, (341361/1000000)⟩⟩, ⟨.polynomial 52, [75, 14, 27], ⟨249, true, (52459/125000)⟩⟩, ⟨.polynomial 53, [75, 9, 60], ⟨125, true, (390723/1000000)⟩⟩]
def state9 : List Endpoint := [⟨125, true, (390723/1000000)⟩, ⟨249, true, (52459/125000)⟩, ⟨247, true, (341361/1000000)⟩, ⟨245, true, (346579/1000000)⟩, ⟨56, true, (334527/1000000)⟩, ⟨25, true, (366173/1000000)⟩, ⟨24, true, (70381/200000)⟩, ⟨258, true, (322933/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [74, 16, 56], ⟨289, true, (91239/250000)⟩⟩, ⟨.polynomial 55, [73, 70, 16], ⟨345, true, (337147/1000000)⟩⟩, ⟨.polynomial 56, [74, 22, 16], ⟨347, true, (19761/62500)⟩⟩, ⟨.polynomial 57, [72, 24, 25], ⟨358, true, (337861/1000000)⟩⟩, ⟨.polynomial 58, [24, 25, 12], ⟨378, true, (320551/1000000)⟩⟩, ⟨.polynomial 59, [64, 63, 22], ⟨569, true, (58119/200000)⟩⟩, ⟨.polynomial 60, [31, 64, 41], ⟨589, true, (74053/200000)⟩⟩, ⟨.polynomial 1, [100, 92, 12, 44, 60], ⟨28, true, (60049/500000)⟩⟩]
def state10 : List Endpoint := [⟨28, true, (60049/500000)⟩, ⟨589, true, (74053/200000)⟩, ⟨569, true, (58119/200000)⟩, ⟨378, true, (320551/1000000)⟩, ⟨358, true, (337861/1000000)⟩, ⟨347, true, (19761/62500)⟩, ⟨345, true, (337147/1000000)⟩, ⟨289, true, (91239/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [100, 93, 0, 95, 62], ⟨18, true, (54863/500000)⟩⟩, ⟨.polynomial 4, [102, 5, 100, 89, 61], ⟨235, true, (25041/200000)⟩⟩, ⟨.polynomial 6, [96, 17, 95, 86, 64], ⟨578, true, (17133/125000)⟩⟩, ⟨.polynomial 8, [98, 4, 96, 71, 50], ⟨59, true, (117923/1000000)⟩⟩, ⟨.polynomial 61, [85, 69, 79, 48, 38], ⟨149, true, (4857/50000)⟩⟩, ⟨.polynomial 9, [5, 9, 98, 93, 60], ⟨38, true, (3131/25000)⟩⟩, ⟨.polynomial 10, [99, 22, 97, 3, 42], ⟨568, true, (64901/500000)⟩⟩, ⟨.polynomial 62, [99, 8, 48, 75, 64], ⟨189, true, (100751/1000000)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (100751/1000000)⟩, ⟨568, true, (64901/500000)⟩, ⟨38, true, (3131/25000)⟩, ⟨149, true, (4857/50000)⟩, ⟨59, true, (117923/1000000)⟩, ⟨578, true, (17133/125000)⟩, ⟨235, true, (25041/200000)⟩, ⟨18, true, (54863/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [107, 93, 85, 22, 20, 98, 64], ⟨36, true, (149723/1000000)⟩⟩, ⟨.polynomial 13, [86, 18, 11, 99, 49, 94, 65], ⟨369, true, (72681/500000)⟩⟩, ⟨.polynomial 17, [101, 50, 74, 109, 51, 87, 62], ⟨69, true, (183773/1000000)⟩⟩, ⟨.polynomial 19, [76, 17, 81, 89, 6, 87, 62], ⟨147, true, (13257/125000)⟩⟩, ⟨.polynomial 20, [105, 82, 53, 86, 8, 44, 58], ⟨47, true, (156769/1000000)⟩⟩, ⟨.polynomial 21, [26, 83, 97, 51, 107, 22, 61], ⟨27, true, (11587/62500)⟩⟩, ⟨.polynomial 22, [87, 56, 107, 84, 110, 80, 73], ⟨789, true, (72629/500000)⟩⟩, ⟨.polynomial 23, [110, 0, 14, 81, 108, 80, 62], ⟨79, true, (2103/20000)⟩⟩]
def state12 : List Endpoint := [⟨79, true, (2103/20000)⟩, ⟨789, true, (72629/500000)⟩, ⟨27, true, (11587/62500)⟩, ⟨47, true, (156769/1000000)⟩, ⟨147, true, (13257/125000)⟩, ⟨69, true, (183773/1000000)⟩, ⟨369, true, (72681/500000)⟩, ⟨36, true, (149723/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [27, 81, 24, 86, 102, 82, 65], ⟨279, true, (37541/200000)⟩⟩, ⟨.polynomial 25, [23, 82, 95, 87, 98, 83, 66], ⟨379, true, (95813/500000)⟩⟩, ⟨.polynomial 64, [16, 82, 95, 25, 49, 19, 68], ⟨256, true, (117253/1000000)⟩⟩, ⟨.polynomial 28, [5, 113, 103], ⟨25, true, (5803/15625)⟩⟩, ⟨.polynomial 29, [7, 114, 94], ⟨45, true, (342769/1000000)⟩⟩, ⟨.polynomial 32, [112, 10, 85], ⟨89, true, (369773/1000000)⟩⟩, ⟨.polynomial 65, [107, 3, 45], ⟨245, true, (1807/5000)⟩⟩, ⟨.polynomial 34, [4, 105, 16], ⟨258, true, (68011/200000)⟩⟩]
def state13 : List Endpoint := [⟨258, true, (68011/200000)⟩, ⟨245, true, (1807/5000)⟩, ⟨89, true, (369773/1000000)⟩, ⟨45, true, (342769/1000000)⟩, ⟨25, true, (5803/15625)⟩, ⟨256, true, (117253/1000000)⟩, ⟨379, true, (95813/500000)⟩, ⟨279, true, (37541/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨258, true, (68011/200000)⟩, ⟨245, true, (1807/5000)⟩, ⟨89, true, (369773/1000000)⟩, ⟨45, true, (342769/1000000)⟩, ⟨25, true, (5803/15625)⟩, ⟨256, true, (117253/1000000)⟩, ⟨379, true, (95813/500000)⟩, ⟨279, true, (37541/200000)⟩, ⟨79, true, (2103/20000)⟩, ⟨789, true, (72629/500000)⟩, ⟨27, true, (11587/62500)⟩, ⟨47, true, (156769/1000000)⟩, ⟨147, true, (13257/125000)⟩, ⟨69, true, (183773/1000000)⟩, ⟨369, true, (72681/500000)⟩, ⟨36, true, (149723/1000000)⟩, ⟨189, true, (100751/1000000)⟩, ⟨568, true, (64901/500000)⟩, ⟨38, true, (3131/25000)⟩, ⟨235, true, (25041/200000)⟩, ⟨28, true, (60049/500000)⟩, ⟨569, true, (58119/200000)⟩, ⟨378, true, (320551/1000000)⟩, ⟨347, true, (19761/62500)⟩, ⟨345, true, (337147/1000000)⟩, ⟨289, true, (91239/250000)⟩, ⟨125, true, (390723/1000000)⟩, ⟨247, true, (341361/1000000)⟩, ⟨56, true, (334527/1000000)⟩, ⟨24, true, (70381/200000)⟩, ⟨678, true, (49387/500000)⟩, ⟨137, true, (110529/500000)⟩, ⟨78, true, (92969/250000)⟩, ⟨67, true, (148527/1000000)⟩, ⟨467, true, (123373/1000000)⟩, ⟨456, true, (151147/1000000)⟩, ⟨267, true, (31247/250000)⟩, ⟨26, true, (33181/200000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 24, 26, 27, 29, 30, 31, 32, 34, 36, 38, 40, 41, 43, 44, 46, 47, 50, 51, 55, 56, 59, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [76, 7, 58], ⟨259, true, (74741/200000)⟩⟩, ⟨.polynomial 38, [69, 7, 59], ⟨359, true, (188813/500000)⟩⟩, ⟨.polynomial 40, [68, 14, 63], ⟨145, true, (36507/125000)⟩⟩, ⟨.polynomial 66, [2, 58], ⟨59, true, (24329/200000)⟩⟩, ⟨.polynomial 67, [8, 52], ⟨29, true, (3921/40000)⟩⟩, ⟨.polynomial 43, [26, 48], ⟨469, true, (30771/200000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (88493/125000)⟩⟩, ⟨.polynomial 45, [31], ⟨135, false, (662853/1000000)⟩⟩]
def state14 : List Endpoint := [⟨135, false, (662853/1000000)⟩, ⟨134, false, (88493/125000)⟩, ⟨469, true, (30771/200000)⟩, ⟨29, true, (3921/40000)⟩, ⟨59, true, (24329/200000)⟩, ⟨145, true, (36507/125000)⟩, ⟨359, true, (188813/500000)⟩, ⟨259, true, (74741/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [64, 85, 97, 45, 16, 15, 70], ⟨679, true, (53701/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [64, 85, 95, 19, 29, 60], ⟨78, false, (124807/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [65, 86, 96, 20, 100, 91, 2], ⟨137, false, (229551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [66, 87, 97, 21, 26, 49, 80], ⟨367, true, (100967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [67, 88, 98, 22, 15, 13], ⟨457, true, (94909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [68, 89, 99, 23, 98, 13], ⟨578, true, (34843/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 31, 97, 42, 107, 33, 94], ⟨236, true, (96417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 1, 47, 101, 108, 34, 95], ⟨237, true, (106663/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (106663/1000000)⟩, ⟨236, true, (96417/1000000)⟩, ⟨578, true, (34843/250000)⟩, ⟨457, true, (94909/1000000)⟩, ⟨367, true, (100967/1000000)⟩, ⟨137, false, (229551/500000)⟩, ⟨78, false, (124807/200000)⟩, ⟨679, true, (53701/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 2, 48, 102, 100, 76, 32], ⟨179, true, (46911/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 47, 100, 50, 102, 3], ⟨568, true, (65309/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [58, 52, 54, 95, 68, 94], ⟨256, false, (212717/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [59, 53, 55, 96, 99, 90, 41], ⟨368, true, (128447/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [67, 55, 89, 92, 113, 49, 24], ⟨26, true, (89907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [68, 56, 90, 93, 5, 48, 97], ⟨267, true, (34179/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 83, 53, 90, 69, 15], ⟨347, false, (141119/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [69, 5, 3, 92, 102, 22, 48], ⟨269, true, (199583/1000000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (199583/1000000)⟩, ⟨347, false, (141119/250000)⟩, ⟨267, true, (34179/250000)⟩, ⟨26, true, (89907/500000)⟩, ⟨368, true, (128447/1000000)⟩, ⟨256, false, (212717/500000)⟩, ⟨568, true, (65309/500000)⟩, ⟨179, true, (46911/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [69, 81, 38, 4, 48, 89, 88], ⟨456, true, (160531/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [70, 82, 39, 5, 48, 64, 87], ⟨467, true, (4037/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [69, 84, 88, 13, 55, 30, 21], ⟨27, true, (199887/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [70, 85, 89, 14, 116, 55, 40], ⟨67, true, (157559/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [71, 86, 90, 15, 116, 113, 30], ⟨78, true, (188537/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [72, 87, 91, 16, 107, 55, 104], ⟨127, true, (53637/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [73, 88, 92, 17, 93, 12, 87], ⟨678, true, (100267/1000000)⟩⟩, ⟨.polynomial 47, [10, 120, 108], ⟨24, true, (182907/500000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (182907/500000)⟩, ⟨678, true, (100267/1000000)⟩, ⟨127, true, (53637/250000)⟩, ⟨78, true, (188537/500000)⟩, ⟨67, true, (157559/1000000)⟩, ⟨27, true, (199887/1000000)⟩, ⟨467, true, (4037/31250)⟩, ⟨456, true, (160531/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨24, true, (182907/500000)⟩, ⟨678, true, (100267/1000000)⟩, ⟨127, true, (53637/250000)⟩, ⟨78, true, (188537/500000)⟩, ⟨67, true, (157559/1000000)⟩, ⟨27, true, (199887/1000000)⟩, ⟨467, true, (4037/31250)⟩, ⟨456, true, (160531/1000000)⟩, ⟨269, true, (199583/1000000)⟩, ⟨347, false, (141119/250000)⟩, ⟨267, true, (34179/250000)⟩, ⟨26, true, (89907/500000)⟩, ⟨368, true, (128447/1000000)⟩, ⟨256, false, (212717/500000)⟩, ⟨568, true, (65309/500000)⟩, ⟨179, true, (46911/500000)⟩, ⟨236, true, (96417/1000000)⟩, ⟨578, true, (34843/250000)⟩, ⟨457, true, (94909/1000000)⟩, ⟨367, true, (100967/1000000)⟩, ⟨137, false, (229551/500000)⟩, ⟨78, false, (124807/200000)⟩, ⟨679, true, (53701/500000)⟩, ⟨469, true, (30771/200000)⟩, ⟨59, true, (24329/200000)⟩, ⟨359, true, (188813/500000)⟩, ⟨89, true, (369773/1000000)⟩, ⟨256, true, (117253/1000000)⟩, ⟨79, true, (2103/20000)⟩, ⟨789, true, (72629/500000)⟩, ⟨47, true, (156769/1000000)⟩, ⟨147, true, (13257/125000)⟩, ⟨38, true, (3131/25000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 28, 30, 34, 37, 40, 41, 43, 44, 50, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [5, 79, 69], ⟨25, true, (385887/1000000)⟩⟩, ⟨.polynomial 68, [31, 80, 19], ⟨45, true, (172339/500000)⟩⟩, ⟨.polynomial 49, [81, 6, 56], ⟨56, true, (343559/1000000)⟩⟩, ⟨.polynomial 50, [73, 30, 10], ⟨245, true, (11587/31250)⟩⟩, ⟨.polynomial 51, [74, 14, 10], ⟨247, true, (3589/10000)⟩⟩, ⟨.polynomial 52, [75, 13, 28], ⟨249, true, (223219/500000)⟩⟩, ⟨.polynomial 53, [75, 8, 62], ⟨125, true, (100137/250000)⟩⟩, ⟨.polynomial 69, [34, 74, 21], ⟨258, true, (340871/1000000)⟩⟩]
def state18 : List Endpoint := [⟨258, true, (340871/1000000)⟩, ⟨125, true, (100137/250000)⟩, ⟨249, true, (223219/500000)⟩, ⟨247, true, (3589/10000)⟩, ⟨245, true, (11587/31250)⟩, ⟨56, true, (343559/1000000)⟩, ⟨45, true, (172339/500000)⟩, ⟨25, true, (385887/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 54, [75, 16, 60], ⟨289, true, (385583/1000000)⟩⟩, ⟨.polynomial 55, [74, 71, 16], ⟨345, true, (346531/1000000)⟩⟩, ⟨.polynomial 56, [75, 29, 16], ⟨347, true, (323151/1000000)⟩⟩, ⟨.polynomial 57, [73, 23, 25], ⟨358, true, (70413/200000)⟩⟩, ⟨.polynomial 58, [31, 24, 13], ⟨378, true, (329681/1000000)⟩⟩, ⟨.polynomial 59, [67, 66, 35], ⟨569, true, (146701/500000)⟩⟩, ⟨.polynomial 60, [31, 67, 43], ⟨589, true, (37763/100000)⟩⟩, ⟨.polynomial 1, [101, 93, 14, 47, 64], ⟨28, true, (64387/500000)⟩⟩]
def state19 : List Endpoint := [⟨28, true, (64387/500000)⟩, ⟨589, true, (37763/100000)⟩, ⟨569, true, (146701/500000)⟩, ⟨378, true, (329681/1000000)⟩, ⟨358, true, (70413/200000)⟩, ⟨347, true, (323151/1000000)⟩, ⟨345, true, (346531/1000000)⟩, ⟨289, true, (385583/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [101, 94, 0, 96, 66], ⟨18, true, (22179/200000)⟩⟩, ⟨.polynomial 4, [103, 5, 101, 90, 65], ⟨235, true, (63769/500000)⟩⟩, ⟨.polynomial 70, [16, 87, 97, 14, 68], ⟨457, true, (96431/1000000)⟩⟩, ⟨.polynomial 6, [98, 11, 97, 88, 69], ⟨578, true, (69741/500000)⟩⟩, ⟨.polynomial 61, [86, 35, 80, 51, 40], ⟨149, true, (108217/1000000)⟩⟩, ⟨.polynomial 10, [99, 22, 97, 1, 42], ⟨568, true, (26459/200000)⟩⟩, ⟨.polynomial 13, [84, 16, 8, 97, 47, 92, 67], ⟨369, true, (75307/500000)⟩⟩, ⟨.polynomial 71, [38, 19, 80, 16, 2, 92, 66], ⟨147, true, (27259/250000)⟩⟩]
def state20 : List Endpoint := [⟨147, true, (27259/250000)⟩, ⟨369, true, (75307/500000)⟩, ⟨568, true, (26459/200000)⟩, ⟨149, true, (108217/1000000)⟩, ⟨578, true, (69741/500000)⟩, ⟨457, true, (96431/1000000)⟩, ⟨235, true, (63769/500000)⟩, ⟨18, true, (22179/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 72, [58, 40, 11, 94, 88, 34, 33], ⟨268, true, (3907/40000)⟩⟩, ⟨.polynomial 17, [101, 50, 77, 109, 51, 87, 66], ⟨69, true, (189337/1000000)⟩⟩, ⟨.polynomial 73, [25, 38, 104, 42, 10, 88, 70], ⟨36, true, (30609/200000)⟩⟩, ⟨.polynomial 20, [105, 84, 53, 8, 51, 61, 63], ⟨47, true, (162491/1000000)⟩⟩, ⟨.polynomial 74, [23, 83, 85, 21, 22, 84, 67], ⟨279, true, (194841/1000000)⟩⟩, ⟨.polynomial 75, [115, 7, 102, 26, 13, 91, 42], ⟨38, true, (132171/1000000)⟩⟩, ⟨.polynomial 22, [89, 58, 108, 87, 111, 83, 77], ⟨789, true, (29063/200000)⟩⟩, ⟨.polynomial 23, [111, 0, 14, 84, 109, 46, 68], ⟨79, true, (21193/200000)⟩⟩]
def state21 : List Endpoint := [⟨79, true, (21193/200000)⟩, ⟨789, true, (29063/200000)⟩, ⟨38, true, (132171/1000000)⟩, ⟨279, true, (194841/1000000)⟩, ⟨47, true, (162491/1000000)⟩, ⟨36, true, (30609/200000)⟩, ⟨69, true, (189337/1000000)⟩, ⟨268, true, (3907/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [22, 47, 95, 89, 98, 85, 71], ⟨379, true, (193637/1000000)⟩⟩, ⟨.polynomial 64, [15, 85, 95, 24, 49, 18, 73], ⟨256, true, (121927/1000000)⟩⟩, ⟨.polynomial 29, [6, 113, 15], ⟨45, true, (175961/500000)⟩⟩, ⟨.polynomial 32, [111, 9, 87], ⟨89, true, (375337/1000000)⟩⟩, ⟨.polynomial 65, [106, 2, 43], ⟨245, true, (187729/500000)⟩⟩, ⟨.polynomial 34, [3, 12, 15], ⟨258, true, (351897/1000000)⟩⟩, ⟨.polynomial 35, [107, 9, 91], ⟨259, true, (380841/1000000)⟩⟩, ⟨.polynomial 36, [14, 47, 91], ⟨289, true, (195129/500000)⟩⟩]
def state22 : List Endpoint := [⟨289, true, (195129/500000)⟩, ⟨259, true, (380841/1000000)⟩, ⟨258, true, (351897/1000000)⟩, ⟨245, true, (187729/500000)⟩, ⟨89, true, (375337/1000000)⟩, ⟨45, true, (175961/500000)⟩, ⟨256, true, (121927/1000000)⟩, ⟨379, true, (193637/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨289, true, (195129/500000)⟩, ⟨259, true, (380841/1000000)⟩, ⟨258, true, (351897/1000000)⟩, ⟨245, true, (187729/500000)⟩, ⟨89, true, (375337/1000000)⟩, ⟨45, true, (175961/500000)⟩, ⟨256, true, (121927/1000000)⟩, ⟨379, true, (193637/1000000)⟩, ⟨79, true, (21193/200000)⟩, ⟨789, true, (29063/200000)⟩, ⟨38, true, (132171/1000000)⟩, ⟨279, true, (194841/1000000)⟩, ⟨47, true, (162491/1000000)⟩, ⟨36, true, (30609/200000)⟩, ⟨69, true, (189337/1000000)⟩, ⟨268, true, (3907/40000)⟩, ⟨147, true, (27259/250000)⟩, ⟨369, true, (75307/500000)⟩, ⟨568, true, (26459/200000)⟩, ⟨149, true, (108217/1000000)⟩, ⟨457, true, (96431/1000000)⟩, ⟨235, true, (63769/500000)⟩, ⟨28, true, (64387/500000)⟩, ⟨569, true, (146701/500000)⟩, ⟨378, true, (329681/1000000)⟩, ⟨347, true, (323151/1000000)⟩, ⟨345, true, (346531/1000000)⟩, ⟨125, true, (100137/250000)⟩, ⟨247, true, (3589/10000)⟩, ⟨56, true, (343559/1000000)⟩, ⟨25, true, (385887/1000000)⟩, ⟨24, true, (182907/500000)⟩, ⟨678, true, (100267/1000000)⟩, ⟨78, true, (188537/500000)⟩, ⟨67, true, (157559/1000000)⟩, ⟨27, true, (199887/1000000)⟩, ⟨467, true, (4037/31250)⟩, ⟨456, true, (160531/1000000)⟩, ⟨267, true, (34179/250000)⟩, ⟨26, true, (89907/500000)⟩, ⟨236, true, (96417/1000000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27, 29, 30, 33, 35, 37, 39, 40, 41, 43, 44, 45, 46, 47, 50, 51, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 38, [69, 7, 61], ⟨359, true, (379637/1000000)⟩⟩, ⟨.polynomial 40, [21, 17, 65], ⟨145, true, (298467/1000000)⟩⟩, ⟨.polynomial 76, [22, 67, 63], ⟨459, true, (282431/1000000)⟩⟩, ⟨.polynomial 66, [4, 61], ⟨59, true, (1937/15625)⟩⟩, ⟨.polynomial 67, [34, 55], ⟨29, true, (101851/1000000)⟩⟩, ⟨.polynomial 43, [28, 51], ⟨469, true, (155341/1000000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (701533/1000000)⟩⟩, ⟨.polynomial 45, [33], ⟨135, false, (653469/1000000)⟩⟩]
def state23 : List Endpoint := [⟨135, false, (653469/1000000)⟩, ⟨134, false, (701533/1000000)⟩, ⟨469, true, (155341/1000000)⟩, ⟨29, true, (101851/1000000)⟩, ⟨59, true, (1937/15625)⟩, ⟨459, true, (282431/1000000)⟩, ⟨145, true, (298467/1000000)⟩, ⟨359, true, (379637/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [67, 85, 96, 47, 16, 19, 73], ⟨679, true, (108473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [67, 85, 94, 44, 31, 63], ⟨78, false, (311433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [68, 86, 95, 45, 99, 91, 2], ⟨137, false, (452247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [69, 87, 96, 46, 24, 51, 81], ⟨367, true, (101553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [70, 88, 97, 47, 17, 15], ⟨457, true, (49019/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [71, 89, 98, 48, 97, 15], ⟨578, true, (17621/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 1, 99, 26, 97, 33, 77], ⟨179, true, (1901/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [69, 33, 97, 44, 107, 36, 95], ⟨236, true, (12083/125000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (12083/125000)⟩, ⟨179, true, (1901/20000)⟩, ⟨578, true, (17621/125000)⟩, ⟨457, true, (49019/500000)⟩, ⟨367, true, (101553/1000000)⟩, ⟨137, false, (452247/1000000)⟩, ⟨78, false, (311433/500000)⟩, ⟨679, true, (108473/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [70, 2, 49, 101, 108, 37, 96], ⟨237, true, (53929/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 49, 99, 51, 101, 3], ⟨568, true, (26553/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [61, 54, 56, 95, 71, 94], ⟨256, false, (418717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [62, 55, 57, 96, 99, 91, 43], ⟨368, true, (129869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [70, 57, 90, 93, 112, 51, 50], ⟨26, true, (184403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [71, 58, 91, 94, 4, 49, 97], ⟨267, true, (70053/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 86, 63, 91, 72, 15], ⟨347, false, (279543/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [72, 5, 3, 93, 102, 24, 23], ⟨269, true, (8239/40000)⟩⟩]
def state25 : List Endpoint := [⟨269, true, (8239/40000)⟩, ⟨347, false, (279543/500000)⟩, ⟨267, true, (70053/500000)⟩, ⟨26, true, (184403/1000000)⟩, ⟨368, true, (129869/1000000)⟩, ⟨256, false, (418717/1000000)⟩, ⟨568, true, (26553/200000)⟩, ⟨237, true, (53929/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [72, 84, 41, 4, 50, 91, 21], ⟨456, true, (6513/40000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [73, 85, 42, 5, 50, 67, 90], ⟨467, true, (16293/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [72, 87, 91, 13, 57, 56, 21], ⟨27, true, (207723/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [73, 88, 92, 14, 115, 56, 41], ⟨67, true, (161027/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [74, 89, 93, 15, 115, 112, 32], ⟨78, true, (378797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [75, 90, 94, 16, 107, 56, 104], ⟨127, true, (108223/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [76, 91, 95, 17, 96, 12, 90], ⟨678, true, (50341/500000)⟩⟩, ⟨.polynomial 47, [10, 119, 108], ⟨24, true, (370403/1000000)⟩⟩]
def state26 : List Endpoint := [⟨24, true, (370403/1000000)⟩, ⟨678, true, (50341/500000)⟩, ⟨127, true, (108223/500000)⟩, ⟨78, true, (378797/1000000)⟩, ⟨67, true, (161027/1000000)⟩, ⟨27, true, (207723/1000000)⟩, ⟨467, true, (16293/125000)⟩, ⟨456, true, (6513/40000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨24, true, (370403/1000000)⟩, ⟨678, true, (50341/500000)⟩, ⟨127, true, (108223/500000)⟩, ⟨78, true, (378797/1000000)⟩, ⟨67, true, (161027/1000000)⟩, ⟨27, true, (207723/1000000)⟩, ⟨467, true, (16293/125000)⟩, ⟨456, true, (6513/40000)⟩, ⟨269, true, (8239/40000)⟩, ⟨347, false, (279543/500000)⟩, ⟨267, true, (70053/500000)⟩, ⟨26, true, (184403/1000000)⟩, ⟨368, true, (129869/1000000)⟩, ⟨256, false, (418717/1000000)⟩, ⟨568, true, (26553/200000)⟩, ⟨236, true, (12083/125000)⟩, ⟨179, true, (1901/20000)⟩, ⟨578, true, (17621/125000)⟩, ⟨457, true, (49019/500000)⟩, ⟨367, true, (101553/1000000)⟩, ⟨137, false, (452247/1000000)⟩, ⟨78, false, (311433/500000)⟩, ⟨679, true, (108473/1000000)⟩, ⟨469, true, (155341/1000000)⟩, ⟨59, true, (1937/15625)⟩, ⟨359, true, (379637/1000000)⟩, ⟨259, true, (380841/1000000)⟩, ⟨89, true, (375337/1000000)⟩, ⟨256, true, (121927/1000000)⟩, ⟨79, true, (21193/200000)⟩, ⟨789, true, (29063/200000)⟩, ⟨38, true, (132171/1000000)⟩, ⟨47, true, (162491/1000000)⟩, ⟨268, true, (3907/40000)⟩, ⟨147, true, (27259/250000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 31, 33, 36, 38, 40, 41, 42, 44, 47, 48, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [5, 79, 70], ⟨25, true, (393723/1000000)⟩⟩, ⟨.polynomial 68, [33, 80, 19], ⟨45, true, (353529/1000000)⟩⟩, ⟨.polynomial 49, [81, 6, 58], ⟨56, true, (347027/1000000)⟩⟩, ⟨.polynomial 50, [74, 31, 10], ⟨245, true, (47219/125000)⟩⟩, ⟨.polynomial 51, [75, 14, 10], ⟨247, true, (7269/20000)⟩⟩, ⟨.polynomial 52, [76, 13, 28], ⟨249, true, (113579/250000)⟩⟩, ⟨.polynomial 53, [76, 8, 64], ⟨125, true, (201223/500000)⟩⟩, ⟨.polynomial 69, [35, 40, 21], ⟨258, true, (352367/1000000)⟩⟩]
def state27 : List Endpoint := [⟨258, true, (352367/1000000)⟩, ⟨125, true, (201223/500000)⟩, ⟨249, true, (113579/250000)⟩, ⟨247, true, (7269/20000)⟩, ⟨245, true, (47219/125000)⟩, ⟨56, true, (347027/1000000)⟩, ⟨45, true, (353529/1000000)⟩, ⟨25, true, (393723/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [41, 16, 62], ⟨289, true, (7933/20000)⟩⟩, ⟨.polynomial 55, [76, 73, 16], ⟨345, true, (13953/40000)⟩⟩, ⟨.polynomial 56, [77, 29, 16], ⟨347, true, (324897/1000000)⟩⟩, ⟨.polynomial 57, [75, 23, 25], ⟨358, true, (177817/500000)⟩⟩, ⟨.polynomial 58, [31, 24, 13], ⟨378, true, (41513/125000)⟩⟩, ⟨.polynomial 77, [31, 72, 68], ⟨459, true, (142019/500000)⟩⟩, ⟨.polynomial 59, [70, 69, 36], ⟨569, true, (294473/1000000)⟩⟩, ⟨.polynomial 60, [32, 70, 45], ⟨589, true, (379283/1000000)⟩⟩]
def state28 : List Endpoint := [⟨589, true, (379283/1000000)⟩, ⟨569, true, (294473/1000000)⟩, ⟨459, true, (142019/500000)⟩, ⟨378, true, (41513/125000)⟩, ⟨358, true, (177817/500000)⟩, ⟨347, true, (324897/1000000)⟩, ⟨345, true, (13953/40000)⟩, ⟨289, true, (7933/20000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 1, [102, 94, 15, 47, 67], ⟨28, true, (8313/62500)⟩⟩, ⟨.polynomial 2, [102, 95, 0, 97, 69], ⟨18, true, (55733/500000)⟩⟩, ⟨.polynomial 4, [104, 6, 102, 92, 68], ⟨235, true, (32031/250000)⟩⟩, ⟨.polynomial 70, [17, 89, 98, 15, 71], ⟨457, true, (98563/1000000)⟩⟩, ⟨.polynomial 6, [99, 12, 98, 90, 72], ⟨578, true, (17629/125000)⟩⟩, ⟨.polynomial 61, [89, 37, 83, 55, 41], ⟨149, true, (111623/1000000)⟩⟩, ⟨.polynomial 10, [100, 23, 98, 1, 43], ⟨568, true, (133237/1000000)⟩⟩, ⟨.polynomial 71, [39, 19, 82, 16, 1, 93, 68], ⟨147, true, (4447/40000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (4447/40000)⟩, ⟨568, true, (133237/1000000)⟩, ⟨149, true, (111623/1000000)⟩, ⟨578, true, (17629/125000)⟩, ⟨457, true, (98563/1000000)⟩, ⟨235, true, (32031/250000)⟩, ⟨18, true, (55733/500000)⟩, ⟨28, true, (8313/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 72, [60, 39, 11, 95, 90, 34, 33], ⟨268, true, (99637/1000000)⟩⟩, ⟨.polynomial 17, [101, 50, 79, 109, 52, 89, 68], ⟨69, true, (190561/1000000)⟩⟩, ⟨.polynomial 73, [25, 38, 104, 41, 9, 90, 72], ⟨36, true, (2431/15625)⟩⟩, ⟨.polynomial 78, [13, 42, 53, 94, 21, 91, 74], ⟨369, true, (38089/250000)⟩⟩, ⟨.polynomial 20, [106, 87, 55, 8, 52, 64, 66], ⟨47, true, (8239/50000)⟩⟩, ⟨.polynomial 74, [24, 86, 88, 22, 23, 87, 70], ⟨279, true, (49289/250000)⟩⟩, ⟨.polynomial 75, [116, 7, 104, 27, 13, 94, 43], ⟨38, true, (34053/250000)⟩⟩, ⟨.polynomial 22, [92, 60, 109, 90, 112, 86, 80], ⟨789, true, (5817/40000)⟩⟩]
def state30 : List Endpoint := [⟨789, true, (5817/40000)⟩, ⟨38, true, (34053/250000)⟩, ⟨279, true, (49289/250000)⟩, ⟨47, true, (8239/50000)⟩, ⟨369, true, (38089/250000)⟩, ⟨36, true, (2431/15625)⟩, ⟨69, true, (190561/1000000)⟩, ⟨268, true, (99637/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [112, 0, 14, 87, 110, 48, 71], ⟨79, true, (6691/62500)⟩⟩, ⟨.polynomial 25, [23, 49, 98, 92, 101, 88, 74], ⟨379, true, (38951/200000)⟩⟩, ⟨.polynomial 64, [15, 88, 98, 25, 49, 18, 76], ⟨256, true, (24773/200000)⟩⟩, ⟨.polynomial 29, [6, 114, 15], ⟨45, true, (356343/1000000)⟩⟩, ⟨.polynomial 32, [112, 10, 90], ⟨89, true, (376561/1000000)⟩⟩, ⟨.polynomial 65, [108, 2, 44], ⟨245, true, (37969/100000)⟩⟩, ⟨.polynomial 34, [3, 13, 15], ⟨258, true, (356739/1000000)⟩⟩, ⟨.polynomial 35, [109, 9, 94], ⟨259, true, (95789/250000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (95789/250000)⟩, ⟨258, true, (356739/1000000)⟩, ⟨245, true, (37969/100000)⟩, ⟨89, true, (376561/1000000)⟩, ⟨45, true, (356343/1000000)⟩, ⟨256, true, (24773/200000)⟩, ⟨379, true, (38951/200000)⟩, ⟨79, true, (6691/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨259, true, (95789/250000)⟩, ⟨258, true, (356739/1000000)⟩, ⟨245, true, (37969/100000)⟩, ⟨89, true, (376561/1000000)⟩, ⟨45, true, (356343/1000000)⟩, ⟨256, true, (24773/200000)⟩, ⟨379, true, (38951/200000)⟩, ⟨79, true, (6691/62500)⟩, ⟨789, true, (5817/40000)⟩, ⟨38, true, (34053/250000)⟩, ⟨279, true, (49289/250000)⟩, ⟨47, true, (8239/50000)⟩, ⟨369, true, (38089/250000)⟩, ⟨36, true, (2431/15625)⟩, ⟨69, true, (190561/1000000)⟩, ⟨268, true, (99637/1000000)⟩, ⟨147, true, (4447/40000)⟩, ⟨568, true, (133237/1000000)⟩, ⟨149, true, (111623/1000000)⟩, ⟨457, true, (98563/1000000)⟩, ⟨235, true, (32031/250000)⟩, ⟨28, true, (8313/62500)⟩, ⟨569, true, (294473/1000000)⟩, ⟨378, true, (41513/125000)⟩, ⟨347, true, (324897/1000000)⟩, ⟨345, true, (13953/40000)⟩, ⟨125, true, (201223/500000)⟩, ⟨247, true, (7269/20000)⟩, ⟨56, true, (347027/1000000)⟩, ⟨25, true, (393723/1000000)⟩, ⟨24, true, (370403/1000000)⟩, ⟨678, true, (50341/500000)⟩, ⟨78, true, (378797/1000000)⟩, ⟨67, true, (161027/1000000)⟩, ⟨27, true, (207723/1000000)⟩, ⟨467, true, (16293/125000)⟩, ⟨456, true, (6513/40000)⟩, ⟨269, true, (8239/40000)⟩, ⟨267, true, (70053/500000)⟩, ⟨26, true, (184403/1000000)⟩, ⟨236, true, (12083/125000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 27, 29, 30, 33, 35, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50, 51, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 36, [15, 37, 60], ⟨289, true, (99653/250000)⟩⟩, ⟨.polynomial 38, [70, 7, 62], ⟨359, true, (76151/200000)⟩⟩, ⟨.polynomial 40, [21, 18, 66], ⟨145, true, (151369/500000)⟩⟩, ⟨.polynomial 76, [22, 68, 64], ⟨459, true, (284563/1000000)⟩⟩, ⟨.polynomial 66, [4, 62], ⟨59, true, (62361/500000)⟩⟩, ⟨.polynomial 67, [34, 56], ⟨29, true, (103919/1000000)⟩⟩, ⟨.polynomial 43, [28, 52], ⟨469, true, (38977/250000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (348631/500000)⟩⟩]
def state32 : List Endpoint := [⟨134, false, (348631/500000)⟩, ⟨469, true, (38977/250000)⟩, ⟨29, true, (103919/1000000)⟩, ⟨59, true, (62361/500000)⟩, ⟨459, true, (284563/1000000)⟩, ⟨145, true, (151369/500000)⟩, ⟨359, true, (76151/200000)⟩, ⟨289, true, (99653/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [33], ⟨135, false, (26047/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [68, 86, 97, 48, 16, 19, 74], ⟨679, true, (27233/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 86, 95, 44, 31, 64], ⟨78, false, (124459/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 87, 96, 45, 100, 92, 2], ⟨137, false, (112643/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [70, 88, 97, 46, 25, 52, 82], ⟨367, true, (101929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [71, 89, 98, 47, 17, 15], ⟨457, true, (24801/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [72, 90, 99, 48, 98, 15], ⟨578, true, (141621/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 1, 100, 26, 98, 33, 78], ⟨179, true, (9551/100000)⟩⟩]
def state33 : List Endpoint := [⟨179, true, (9551/100000)⟩, ⟨578, true, (141621/1000000)⟩, ⟨457, true, (24801/250000)⟩, ⟨367, true, (101929/1000000)⟩, ⟨137, false, (112643/250000)⟩, ⟨78, false, (124459/200000)⟩, ⟨679, true, (27233/250000)⟩, ⟨135, false, (26047/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 33, 98, 44, 108, 36, 96], ⟨236, true, (48363/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [71, 2, 49, 102, 109, 37, 97], ⟨237, true, (108179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 49, 100, 51, 102, 3], ⟨568, true, (16681/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [62, 54, 57, 96, 72, 95], ⟨256, false, (417377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 55, 58, 97, 100, 92, 43], ⟨368, true, (130247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [71, 57, 91, 94, 113, 51, 50], ⟨26, true, (186411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 58, 92, 95, 4, 49, 98], ⟨267, true, (2203/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 87, 64, 92, 73, 15], ⟨347, false, (556373/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, false, (556373/1000000)⟩, ⟨267, true, (2203/15625)⟩, ⟨26, true, (186411/1000000)⟩, ⟨368, true, (130247/1000000)⟩, ⟨256, false, (417377/1000000)⟩, ⟨568, true, (16681/125000)⟩, ⟨237, true, (108179/1000000)⟩, ⟨236, true, (48363/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [73, 5, 3, 94, 103, 24, 23], ⟨269, true, (104019/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [73, 85, 37, 4, 50, 92, 21], ⟨456, true, (4091/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [74, 86, 38, 5, 50, 68, 91], ⟨467, true, (130653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [73, 88, 92, 13, 57, 56, 21], ⟨27, true, (3303/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [74, 89, 93, 14, 116, 56, 42], ⟨67, true, (162183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [75, 90, 94, 15, 116, 113, 32], ⟨78, true, (189641/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [76, 91, 95, 16, 108, 56, 105], ⟨127, true, (216813/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [77, 92, 96, 17, 97, 12, 91], ⟨678, true, (50407/500000)⟩⟩]
def state35 : List Endpoint := [⟨678, true, (50407/500000)⟩, ⟨127, true, (216813/1000000)⟩, ⟨78, true, (189641/500000)⟩, ⟨67, true, (162183/1000000)⟩, ⟨27, true, (3303/15625)⟩, ⟨467, true, (130653/1000000)⟩, ⟨456, true, (4091/25000)⟩, ⟨269, true, (104019/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨678, true, (50407/500000)⟩, ⟨127, true, (216813/1000000)⟩, ⟨78, true, (189641/500000)⟩, ⟨67, true, (162183/1000000)⟩, ⟨27, true, (3303/15625)⟩, ⟨467, true, (130653/1000000)⟩, ⟨456, true, (4091/25000)⟩, ⟨269, true, (104019/500000)⟩, ⟨347, false, (556373/1000000)⟩, ⟨267, true, (2203/15625)⟩, ⟨26, true, (186411/1000000)⟩, ⟨368, true, (130247/1000000)⟩, ⟨256, false, (417377/1000000)⟩, ⟨568, true, (16681/125000)⟩, ⟨236, true, (48363/500000)⟩, ⟨179, true, (9551/100000)⟩, ⟨578, true, (141621/1000000)⟩, ⟨457, true, (24801/250000)⟩, ⟨367, true, (101929/1000000)⟩, ⟨137, false, (112643/250000)⟩, ⟨78, false, (124459/200000)⟩, ⟨679, true, (27233/250000)⟩, ⟨469, true, (38977/250000)⟩, ⟨59, true, (62361/500000)⟩, ⟨359, true, (76151/200000)⟩, ⟨259, true, (95789/250000)⟩, ⟨89, true, (376561/1000000)⟩, ⟨256, true, (24773/200000)⟩, ⟨79, true, (6691/62500)⟩, ⟨789, true, (5817/40000)⟩, ⟨38, true, (34053/250000)⟩, ⟨47, true, (8239/50000)⟩, ⟨268, true, (99637/1000000)⟩, ⟨147, true, (4447/40000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 30, 32, 35, 37, 39, 40, 41, 43, 47, 48, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [10, 81, 70], ⟨24, true, (372411/1000000)⟩⟩, ⟨.polynomial 48, [5, 79, 70], ⟨25, true, (24837/62500)⟩⟩, ⟨.polynomial 68, [33, 80, 19], ⟨45, true, (44623/125000)⟩⟩, ⟨.polynomial 49, [81, 6, 58], ⟨56, true, (348183/1000000)⟩⟩, ⟨.polynomial 50, [74, 31, 10], ⟨245, true, (76101/200000)⟩⟩, ⟨.polynomial 51, [75, 14, 10], ⟨247, true, (72929/200000)⟩⟩, ⟨.polynomial 52, [76, 13, 28], ⟨249, true, (228473/500000)⟩⟩, ⟨.polynomial 53, [76, 8, 64], ⟨125, true, (402813/1000000)⟩⟩]
def state36 : List Endpoint := [⟨125, true, (402813/1000000)⟩, ⟨249, true, (228473/500000)⟩, ⟨247, true, (72929/200000)⟩, ⟨245, true, (76101/200000)⟩, ⟨56, true, (348183/1000000)⟩, ⟨45, true, (44623/125000)⟩, ⟨25, true, (24837/62500)⟩, ⟨24, true, (372411/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [35, 40, 21], ⟨258, true, (7139/20000)⟩⟩, ⟨.polynomial 54, [41, 16, 62], ⟨289, true, (16027/40000)⟩⟩, ⟨.polynomial 55, [76, 73, 16], ⟨345, true, (8741/25000)⟩⟩, ⟨.polynomial 56, [77, 29, 16], ⟨347, true, (162791/500000)⟩⟩, ⟨.polynomial 57, [75, 23, 25], ⟨358, true, (71339/200000)⟩⟩, ⟨.polynomial 58, [31, 24, 13], ⟨378, true, (33299/100000)⟩⟩, ⟨.polynomial 77, [31, 72, 68], ⟨459, true, (71301/250000)⟩⟩, ⟨.polynomial 59, [70, 69, 36], ⟨569, true, (73733/250000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (73733/250000)⟩, ⟨459, true, (71301/250000)⟩, ⟨378, true, (33299/100000)⟩, ⟨358, true, (71339/200000)⟩, ⟨347, true, (162791/500000)⟩, ⟨345, true, (8741/25000)⟩, ⟨289, true, (16027/40000)⟩, ⟨258, true, (7139/20000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [32, 70, 45], ⟨589, true, (190023/500000)⟩⟩, ⟨.polynomial 1, [102, 94, 15, 47, 67], ⟨28, true, (135393/1000000)⟩⟩, ⟨.polynomial 2, [102, 95, 0, 97, 69], ⟨18, true, (111787/1000000)⟩⟩, ⟨.polynomial 4, [104, 6, 102, 92, 68], ⟨235, true, (64149/500000)⟩⟩, ⟨.polynomial 70, [17, 89, 98, 15, 71], ⟨457, true, (497/5000)⟩⟩, ⟨.polynomial 6, [99, 12, 98, 90, 72], ⟨578, true, (141649/1000000)⟩⟩, ⟨.polynomial 61, [89, 37, 83, 55, 41], ⟨149, true, (112913/1000000)⟩⟩, ⟨.polynomial 10, [100, 23, 98, 1, 43], ⟨568, true, (133599/1000000)⟩⟩]
def state38 : List Endpoint := [⟨568, true, (133599/1000000)⟩, ⟨149, true, (112913/1000000)⟩, ⟨578, true, (141649/1000000)⟩, ⟨457, true, (497/5000)⟩, ⟨235, true, (64149/500000)⟩, ⟨18, true, (111787/1000000)⟩, ⟨28, true, (135393/1000000)⟩, ⟨589, true, (190023/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 71, [39, 19, 82, 16, 1, 93, 68], ⟨147, true, (2799/25000)⟩⟩, ⟨.polynomial 72, [60, 39, 11, 95, 90, 34, 33], ⟨268, true, (100433/1000000)⟩⟩, ⟨.polynomial 17, [101, 50, 79, 109, 52, 89, 68], ⟨69, true, (190939/1000000)⟩⟩, ⟨.polynomial 73, [25, 38, 104, 41, 9, 90, 72], ⟨36, true, (156647/1000000)⟩⟩, ⟨.polynomial 78, [13, 42, 53, 94, 21, 91, 74], ⟨369, true, (153211/1000000)⟩⟩, ⟨.polynomial 20, [106, 87, 55, 8, 52, 64, 66], ⟨47, true, (6621/40000)⟩⟩, ⟨.polynomial 74, [24, 86, 88, 22, 23, 87, 70], ⟨279, true, (197833/1000000)⟩⟩, ⟨.polynomial 75, [116, 7, 104, 27, 13, 94, 43], ⟨38, true, (137519/1000000)⟩⟩]
def state39 : List Endpoint := [⟨38, true, (137519/1000000)⟩, ⟨279, true, (197833/1000000)⟩, ⟨47, true, (6621/40000)⟩, ⟨369, true, (153211/1000000)⟩, ⟨36, true, (156647/1000000)⟩, ⟨69, true, (190939/1000000)⟩, ⟨268, true, (100433/1000000)⟩, ⟨147, true, (2799/25000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [92, 60, 109, 90, 112, 86, 80], ⟨789, true, (36393/250000)⟩⟩, ⟨.polynomial 23, [112, 0, 14, 87, 110, 48, 71], ⟨79, true, (3359/31250)⟩⟩, ⟨.polynomial 25, [23, 49, 98, 92, 101, 88, 74], ⟨379, true, (195169/1000000)⟩⟩, ⟨.polynomial 64, [15, 88, 98, 25, 49, 18, 76], ⟨256, true, (31143/250000)⟩⟩, ⟨.polynomial 29, [6, 114, 15], ⟨45, true, (14317/40000)⟩⟩, ⟨.polynomial 32, [112, 10, 90], ⟨89, true, (376939/1000000)⟩⟩, ⟨.polynomial 65, [108, 2, 44], ⟨245, true, (95303/250000)⟩⟩, ⟨.polynomial 34, [3, 13, 15], ⟨258, true, (89651/250000)⟩⟩]
def state40 : List Endpoint := [⟨258, true, (89651/250000)⟩, ⟨245, true, (95303/250000)⟩, ⟨89, true, (376939/1000000)⟩, ⟨45, true, (14317/40000)⟩, ⟨256, true, (31143/250000)⟩, ⟨379, true, (195169/1000000)⟩, ⟨79, true, (3359/31250)⟩, ⟨789, true, (36393/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨258, true, (89651/250000)⟩, ⟨245, true, (95303/250000)⟩, ⟨89, true, (376939/1000000)⟩, ⟨45, true, (14317/40000)⟩, ⟨256, true, (31143/250000)⟩, ⟨379, true, (195169/1000000)⟩, ⟨79, true, (3359/31250)⟩, ⟨789, true, (36393/250000)⟩, ⟨38, true, (137519/1000000)⟩, ⟨279, true, (197833/1000000)⟩, ⟨47, true, (6621/40000)⟩, ⟨369, true, (153211/1000000)⟩, ⟨36, true, (156647/1000000)⟩, ⟨69, true, (190939/1000000)⟩, ⟨268, true, (100433/1000000)⟩, ⟨147, true, (2799/25000)⟩, ⟨568, true, (133599/1000000)⟩, ⟨149, true, (112913/1000000)⟩, ⟨457, true, (497/5000)⟩, ⟨235, true, (64149/500000)⟩, ⟨28, true, (135393/1000000)⟩, ⟨569, true, (73733/250000)⟩, ⟨378, true, (33299/100000)⟩, ⟨347, true, (162791/500000)⟩, ⟨345, true, (8741/25000)⟩, ⟨125, true, (402813/1000000)⟩, ⟨247, true, (72929/200000)⟩, ⟨56, true, (348183/1000000)⟩, ⟨25, true, (24837/62500)⟩, ⟨24, true, (372411/1000000)⟩, ⟨678, true, (50407/500000)⟩, ⟨78, true, (189641/500000)⟩, ⟨67, true, (162183/1000000)⟩, ⟨27, true, (3303/15625)⟩, ⟨467, true, (130653/1000000)⟩, ⟨456, true, (4091/25000)⟩, ⟨269, true, (104019/500000)⟩, ⟨267, true, (2203/15625)⟩, ⟨26, true, (186411/1000000)⟩, ⟨236, true, (48363/500000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 28, 29, 32, 34, 36, 38, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [75, 9, 60], ⟨259, true, (383833/1000000)⟩⟩, ⟨.polynomial 36, [15, 37, 60], ⟨289, true, (401471/1000000)⟩⟩, ⟨.polynomial 38, [70, 7, 62], ⟨359, true, (381169/1000000)⟩⟩, ⟨.polynomial 40, [21, 18, 66], ⟨145, true, (7609/25000)⟩⟩, ⟨.polynomial 76, [22, 68, 64], ⟨459, true, (1427/5000)⟩⟩, ⟨.polynomial 66, [4, 62], ⟨59, true, (62471/500000)⟩⟩, ⟨.polynomial 67, [34, 56], ⟨29, true, (13111/125000)⟩⟩, ⟨.polynomial 43, [28, 52], ⟨469, true, (156151/1000000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (156151/1000000)⟩, ⟨29, true, (13111/125000)⟩, ⟨59, true, (62471/500000)⟩, ⟨459, true, (1427/5000)⟩, ⟨145, true, (7609/25000)⟩, ⟨359, true, (381169/1000000)⟩, ⟨289, true, (401471/1000000)⟩, ⟨259, true, (383833/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [4], ⟨134, false, (17391/25000)⟩⟩, ⟨.polynomial 45, [33], ⟨135, false, (16259/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [68, 86, 97, 48, 16, 19, 74], ⟨679, true, (54541/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 86, 95, 44, 31, 64], ⟨78, false, (310987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 87, 96, 45, 100, 92, 2], ⟨137, false, (56247/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [70, 88, 97, 46, 25, 52, 82], ⟨367, true, (319/3125)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [71, 89, 98, 47, 17, 15], ⟨457, true, (49811/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [72, 90, 99, 48, 98, 15], ⟨578, true, (8867/62500)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (8867/62500)⟩, ⟨457, true, (49811/500000)⟩, ⟨367, true, (319/3125)⟩, ⟨137, false, (56247/125000)⟩, ⟨78, false, (310987/500000)⟩, ⟨679, true, (54541/500000)⟩, ⟨135, false, (16259/25000)⟩, ⟨134, false, (17391/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 1, 100, 26, 98, 33, 78], ⟨179, true, (95683/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 33, 98, 44, 108, 36, 96], ⟨236, true, (19349/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [71, 2, 49, 102, 109, 37, 97], ⟨237, true, (54137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 49, 100, 51, 102, 3], ⟨568, true, (133701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [62, 54, 57, 96, 72, 95], ⟨256, false, (20851/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 55, 58, 97, 100, 92, 43], ⟨368, true, (26077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [71, 57, 91, 94, 113, 51, 50], ⟨26, true, (2927/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 58, 92, 95, 4, 49, 98], ⟨267, true, (141233/1000000)⟩⟩]
def state43 : List Endpoint := [⟨267, true, (141233/1000000)⟩, ⟨26, true, (2927/15625)⟩, ⟨368, true, (26077/200000)⟩, ⟨256, false, (20851/50000)⟩, ⟨568, true, (133701/1000000)⟩, ⟨237, true, (54137/500000)⟩, ⟨236, true, (19349/200000)⟩, ⟨179, true, (95683/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 87, 64, 92, 73, 15], ⟨347, false, (277679/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [73, 5, 3, 94, 103, 24, 23], ⟨269, true, (208723/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [73, 85, 37, 4, 50, 92, 21], ⟨456, true, (163947/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [74, 86, 38, 5, 50, 68, 91], ⟨467, true, (130781/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [73, 88, 92, 13, 57, 56, 21], ⟨27, true, (213083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [74, 89, 93, 14, 116, 56, 42], ⟨67, true, (162569/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [75, 90, 94, 15, 116, 113, 32], ⟨78, true, (75889/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [76, 91, 95, 16, 108, 56, 105], ⟨127, true, (54221/250000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (54221/250000)⟩, ⟨78, true, (75889/200000)⟩, ⟨67, true, (162569/1000000)⟩, ⟨27, true, (213083/1000000)⟩, ⟨467, true, (130781/1000000)⟩, ⟨456, true, (163947/1000000)⟩, ⟨269, true, (208723/1000000)⟩, ⟨347, false, (277679/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨127, true, (54221/250000)⟩, ⟨78, true, (75889/200000)⟩, ⟨67, true, (162569/1000000)⟩, ⟨27, true, (213083/1000000)⟩, ⟨467, true, (130781/1000000)⟩, ⟨456, true, (163947/1000000)⟩, ⟨269, true, (208723/1000000)⟩, ⟨347, false, (277679/500000)⟩, ⟨267, true, (141233/1000000)⟩, ⟨26, true, (2927/15625)⟩, ⟨368, true, (26077/200000)⟩, ⟨256, false, (20851/50000)⟩, ⟨568, true, (133701/1000000)⟩, ⟨236, true, (19349/200000)⟩, ⟨179, true, (95683/1000000)⟩, ⟨578, true, (8867/62500)⟩, ⟨457, true, (49811/500000)⟩, ⟨367, true, (319/3125)⟩, ⟨137, false, (56247/125000)⟩, ⟨78, false, (310987/500000)⟩, ⟨679, true, (54541/500000)⟩, ⟨469, true, (156151/1000000)⟩, ⟨59, true, (62471/500000)⟩, ⟨359, true, (381169/1000000)⟩, ⟨259, true, (383833/1000000)⟩, ⟨89, true, (376939/1000000)⟩, ⟨256, true, (31143/250000)⟩, ⟨79, true, (3359/31250)⟩, ⟨789, true, (36393/250000)⟩, ⟨38, true, (137519/1000000)⟩, ⟨47, true, (6621/40000)⟩, ⟨268, true, (100433/1000000)⟩, ⟨147, true, (2799/25000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 29, 31, 34, 36, 38, 39, 40, 42, 46, 47, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [38, 53, 57, 16, 58, 12, 52], ⟨678, true, (100863/1000000)⟩⟩, ⟨.polynomial 47, [10, 81, 70], ⟨24, true, (23333/62500)⟩⟩, ⟨.polynomial 48, [5, 79, 70], ⟨25, true, (399083/1000000)⟩⟩, ⟨.polynomial 68, [33, 80, 19], ⟨45, true, (358147/1000000)⟩⟩, ⟨.polynomial 49, [81, 6, 58], ⟨56, true, (348569/1000000)⟩⟩, ⟨.polynomial 50, [74, 31, 10], ⟨245, true, (381519/1000000)⟩⟩, ⟨.polynomial 51, [75, 14, 10], ⟨247, true, (182507/500000)⟩⟩, ⟨.polynomial 52, [76, 13, 28], ⟨249, true, (228937/500000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (228937/500000)⟩, ⟨247, true, (182507/500000)⟩, ⟨245, true, (381519/1000000)⟩, ⟨56, true, (348569/1000000)⟩, ⟨45, true, (358147/1000000)⟩, ⟨25, true, (399083/1000000)⟩, ⟨24, true, (23333/62500)⟩, ⟨678, true, (100863/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [76, 8, 64], ⟨125, true, (100721/250000)⟩⟩, ⟨.polynomial 69, [35, 40, 21], ⟨258, true, (179353/500000)⟩⟩, ⟨.polynomial 54, [41, 16, 62], ⟨289, true, (100539/250000)⟩⟩, ⟨.polynomial 55, [76, 73, 16], ⟨345, true, (349947/1000000)⟩⟩, ⟨.polynomial 56, [77, 29, 16], ⟨347, true, (325861/1000000)⟩⟩, ⟨.polynomial 57, [75, 23, 25], ⟨358, true, (178543/500000)⟩⟩, ⟨.polynomial 58, [31, 24, 13], ⟨378, true, (20833/62500)⟩⟩, ⟨.polynomial 77, [31, 72, 68], ⟨459, true, (142811/500000)⟩⟩]
def state46 : List Endpoint := [⟨459, true, (142811/500000)⟩, ⟨378, true, (20833/62500)⟩, ⟨358, true, (178543/500000)⟩, ⟨347, true, (325861/1000000)⟩, ⟨345, true, (349947/1000000)⟩, ⟨289, true, (100539/250000)⟩, ⟨258, true, (179353/500000)⟩, ⟨125, true, (100721/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 59, [70, 69, 36], ⟨569, true, (147541/500000)⟩⟩, ⟨.polynomial 60, [32, 70, 45], ⟨589, true, (95111/250000)⟩⟩, ⟨.polynomial 1, [102, 94, 15, 47, 67], ⟨28, true, (136251/1000000)⟩⟩, ⟨.polynomial 2, [102, 95, 0, 97, 69], ⟨18, true, (111903/1000000)⟩⟩, ⟨.polynomial 4, [104, 6, 102, 92, 68], ⟨235, true, (64181/500000)⟩⟩, ⟨.polynomial 70, [17, 89, 98, 15, 71], ⟨457, true, (49847/500000)⟩⟩, ⟨.polynomial 6, [99, 12, 98, 90, 72], ⟨578, true, (70943/500000)⟩⟩, ⟨.polynomial 61, [89, 37, 83, 55, 41], ⟨149, true, (28347/250000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (28347/250000)⟩, ⟨578, true, (70943/500000)⟩, ⟨457, true, (49847/500000)⟩, ⟨235, true, (64181/500000)⟩, ⟨18, true, (111903/1000000)⟩, ⟨28, true, (136251/1000000)⟩, ⟨589, true, (95111/250000)⟩, ⟨569, true, (147541/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 10, [100, 23, 98, 1, 43], ⟨568, true, (66879/500000)⟩⟩, ⟨.polynomial 71, [39, 19, 82, 16, 1, 93, 68], ⟨147, true, (112243/1000000)⟩⟩, ⟨.polynomial 72, [60, 39, 11, 95, 90, 34, 33], ⟨268, true, (50359/500000)⟩⟩, ⟨.polynomial 17, [101, 50, 79, 109, 52, 89, 68], ⟨69, true, (191067/1000000)⟩⟩, ⟨.polynomial 73, [25, 38, 104, 41, 9, 90, 72], ⟨36, true, (31417/200000)⟩⟩, ⟨.polynomial 78, [13, 42, 53, 94, 21, 91, 74], ⟨369, true, (76747/500000)⟩⟩, ⟨.polynomial 20, [106, 87, 55, 8, 52, 64, 66], ⟨47, true, (165773/1000000)⟩⟩, ⟨.polynomial 74, [24, 86, 88, 22, 23, 87, 70], ⟨279, true, (99027/500000)⟩⟩]
def state48 : List Endpoint := [⟨279, true, (99027/500000)⟩, ⟨47, true, (165773/1000000)⟩, ⟨369, true, (76747/500000)⟩, ⟨36, true, (31417/200000)⟩, ⟨69, true, (191067/1000000)⟩, ⟨268, true, (50359/500000)⟩, ⟨147, true, (112243/1000000)⟩, ⟨568, true, (66879/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 75, [116, 7, 104, 27, 13, 94, 43], ⟨38, true, (137949/1000000)⟩⟩, ⟨.polynomial 22, [92, 60, 109, 90, 112, 86, 80], ⟨789, true, (14563/100000)⟩⟩, ⟨.polynomial 23, [112, 0, 14, 87, 110, 48, 71], ⟨79, true, (2153/20000)⟩⟩, ⟨.polynomial 25, [23, 49, 98, 92, 101, 88, 74], ⟨379, true, (7813/40000)⟩⟩, ⟨.polynomial 64, [15, 88, 98, 25, 49, 18, 76], ⟨256, true, (62423/500000)⟩⟩, ⟨.polynomial 29, [6, 114, 15], ⟨45, true, (358467/1000000)⟩⟩, ⟨.polynomial 32, [112, 10, 90], ⟨89, true, (377067/1000000)⟩⟩, ⟨.polynomial 65, [108, 2, 44], ⟨245, true, (381793/1000000)⟩⟩]
def state49 : List Endpoint := [⟨245, true, (381793/1000000)⟩, ⟨89, true, (377067/1000000)⟩, ⟨45, true, (358467/1000000)⟩, ⟨256, true, (62423/500000)⟩, ⟨379, true, (7813/40000)⟩, ⟨79, true, (2153/20000)⟩, ⟨789, true, (14563/100000)⟩, ⟨38, true, (137949/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨245, true, (381793/1000000)⟩, ⟨89, true, (377067/1000000)⟩, ⟨45, true, (358467/1000000)⟩, ⟨256, true, (62423/500000)⟩, ⟨379, true, (7813/40000)⟩, ⟨79, true, (2153/20000)⟩, ⟨789, true, (14563/100000)⟩, ⟨38, true, (137949/1000000)⟩, ⟨279, true, (99027/500000)⟩, ⟨47, true, (165773/1000000)⟩, ⟨369, true, (76747/500000)⟩, ⟨36, true, (31417/200000)⟩, ⟨69, true, (191067/1000000)⟩, ⟨268, true, (50359/500000)⟩, ⟨147, true, (112243/1000000)⟩, ⟨568, true, (66879/500000)⟩, ⟨149, true, (28347/250000)⟩, ⟨457, true, (49847/500000)⟩, ⟨235, true, (64181/500000)⟩, ⟨28, true, (136251/1000000)⟩, ⟨569, true, (147541/500000)⟩, ⟨378, true, (20833/62500)⟩, ⟨347, true, (325861/1000000)⟩, ⟨345, true, (349947/1000000)⟩, ⟨125, true, (100721/250000)⟩, ⟨247, true, (182507/500000)⟩, ⟨56, true, (348569/1000000)⟩, ⟨25, true, (399083/1000000)⟩, ⟨24, true, (23333/62500)⟩, ⟨678, true, (100863/1000000)⟩, ⟨78, true, (75889/200000)⟩, ⟨67, true, (162569/1000000)⟩, ⟨27, true, (213083/1000000)⟩, ⟨467, true, (130781/1000000)⟩, ⟨456, true, (163947/1000000)⟩, ⟨269, true, (208723/1000000)⟩, ⟨267, true, (141233/1000000)⟩, ⟨26, true, (2927/15625)⟩, ⟨236, true, (19349/200000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 25, 27, 28, 31, 33, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 34, [3, 13, 15], ⟨258, true, (179661/500000)⟩⟩, ⟨.polynomial 35, [75, 9, 60], ⟨259, true, (192027/500000)⟩⟩, ⟨.polynomial 36, [15, 37, 60], ⟨289, true, (402441/1000000)⟩⟩, ⟨.polynomial 38, [70, 7, 62], ⟨359, true, (15253/40000)⟩⟩, ⟨.polynomial 40, [21, 18, 66], ⟨145, true, (304937/1000000)⟩⟩, ⟨.polynomial 76, [22, 68, 64], ⟨459, true, (142847/500000)⟩⟩, ⟨.polynomial 66, [4, 62], ⟨59, true, (62507/500000)⟩⟩, ⟨.polynomial 67, [34, 56], ⟨29, true, (52667/500000)⟩⟩]
def state50 : List Endpoint := [⟨29, true, (52667/500000)⟩, ⟨59, true, (62507/500000)⟩, ⟨459, true, (142847/500000)⟩, ⟨145, true, (304937/1000000)⟩, ⟨359, true, (15253/40000)⟩, ⟨289, true, (402441/1000000)⟩, ⟨259, true, (192027/500000)⟩, ⟨258, true, (179661/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 43, [28, 52], ⟨469, true, (156231/1000000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (695063/1000000)⟩⟩, ⟨.polynomial 45, [33], ⟨135, false, (650053/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [68, 86, 97, 48, 16, 19, 74], ⟨679, true, (54567/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 86, 95, 44, 31, 64], ⟨78, false, (310929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 87, 96, 45, 100, 92, 2], ⟨137, false, (56219/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [70, 88, 97, 46, 25, 52, 82], ⟨367, true, (51071/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [71, 89, 98, 47, 17, 15], ⟨457, true, (49887/500000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (49887/500000)⟩, ⟨367, true, (51071/500000)⟩, ⟨137, false, (56219/125000)⟩, ⟨78, false, (310929/500000)⟩, ⟨679, true, (54567/500000)⟩, ⟨135, false, (650053/1000000)⟩, ⟨134, false, (695063/1000000)⟩, ⟨469, true, (156231/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [72, 90, 99, 48, 98, 15], ⟨578, true, (141969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 1, 100, 26, 98, 33, 78], ⟨179, true, (95747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 33, 98, 44, 108, 36, 96], ⟨236, true, (6047/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [71, 2, 49, 102, 109, 37, 97], ⟨237, true, (27077/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 49, 100, 51, 102, 3], ⟨568, true, (26759/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [62, 54, 57, 96, 72, 95], ⟨256, false, (52109/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 55, 58, 97, 100, 92, 43], ⟨368, true, (65219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [71, 57, 91, 94, 113, 51, 50], ⟨26, true, (187749/1000000)⟩⟩]
def state52 : List Endpoint := [⟨26, true, (187749/1000000)⟩, ⟨368, true, (65219/500000)⟩, ⟨256, false, (52109/125000)⟩, ⟨568, true, (26759/200000)⟩, ⟨237, true, (27077/250000)⟩, ⟨236, true, (6047/62500)⟩, ⟨179, true, (95747/1000000)⟩, ⟨578, true, (141969/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 58, 92, 95, 4, 49, 98], ⟨267, true, (141311/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 87, 64, 92, 73, 15], ⟨347, false, (554993/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [73, 5, 3, 94, 103, 24, 23], ⟨269, true, (52239/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [73, 85, 37, 4, 50, 92, 21], ⟨456, true, (82029/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [74, 86, 38, 5, 50, 68, 91], ⟨467, true, (130831/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [73, 88, 92, 13, 57, 56, 21], ⟨27, true, (213861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [74, 89, 93, 14, 116, 56, 42], ⟨67, true, (162701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [75, 90, 94, 15, 116, 113, 32], ⟨78, true, (379503/1000000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (379503/1000000)⟩, ⟨67, true, (162701/1000000)⟩, ⟨27, true, (213861/1000000)⟩, ⟨467, true, (130831/1000000)⟩, ⟨456, true, (82029/500000)⟩, ⟨269, true, (52239/250000)⟩, ⟨347, false, (554993/1000000)⟩, ⟨267, true, (141311/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨78, true, (379503/1000000)⟩, ⟨67, true, (162701/1000000)⟩, ⟨27, true, (213861/1000000)⟩, ⟨467, true, (130831/1000000)⟩, ⟨456, true, (82029/500000)⟩, ⟨269, true, (52239/250000)⟩, ⟨347, false, (554993/1000000)⟩, ⟨267, true, (141311/1000000)⟩, ⟨26, true, (187749/1000000)⟩, ⟨368, true, (65219/500000)⟩, ⟨256, false, (52109/125000)⟩, ⟨568, true, (26759/200000)⟩, ⟨236, true, (6047/62500)⟩, ⟨179, true, (95747/1000000)⟩, ⟨578, true, (141969/1000000)⟩, ⟨457, true, (49887/500000)⟩, ⟨367, true, (51071/500000)⟩, ⟨137, false, (56219/125000)⟩, ⟨78, false, (310929/500000)⟩, ⟨679, true, (54567/500000)⟩, ⟨469, true, (156231/1000000)⟩, ⟨59, true, (62507/500000)⟩, ⟨359, true, (15253/40000)⟩, ⟨259, true, (192027/500000)⟩, ⟨89, true, (377067/1000000)⟩, ⟨256, true, (62423/500000)⟩, ⟨79, true, (2153/20000)⟩, ⟨789, true, (14563/100000)⟩, ⟨38, true, (137949/1000000)⟩, ⟨47, true, (165773/1000000)⟩, ⟨268, true, (50359/500000)⟩, ⟨147, true, (112243/1000000)⟩, ⟨125, true, (100721/250000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 28, 30, 33, 35, 37, 38, 39, 41, 45, 46, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [38, 53, 57, 15, 70, 32, 67], ⟨127, true, (216897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [39, 54, 58, 16, 59, 12, 53], ⟨678, true, (100881/1000000)⟩⟩, ⟨.polynomial 47, [10, 82, 71], ⟨24, true, (373749/1000000)⟩⟩, ⟨.polynomial 48, [5, 80, 71], ⟨25, true, (399861/1000000)⟩⟩, ⟨.polynomial 68, [33, 81, 19], ⟨45, true, (358547/1000000)⟩⟩, ⟨.polynomial 49, [82, 6, 59], ⟨56, true, (348701/1000000)⟩⟩, ⟨.polynomial 50, [75, 31, 10], ⟨245, true, (23869/62500)⟩⟩, ⟨.polynomial 51, [76, 14, 10], ⟨247, true, (182571/500000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (182571/500000)⟩, ⟨245, true, (23869/62500)⟩, ⟨56, true, (348701/1000000)⟩, ⟨45, true, (358547/1000000)⟩, ⟨25, true, (399861/1000000)⟩, ⟨24, true, (373749/1000000)⟩, ⟨678, true, (100881/1000000)⟩, ⟨127, true, (216897/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 52, [77, 13, 28], ⟨249, true, (458187/1000000)⟩⟩, ⟨.polynomial 53, [77, 8, 65], ⟨125, true, (402897/1000000)⟩⟩, ⟨.polynomial 69, [35, 40, 21], ⟨258, true, (359359/1000000)⟩⟩, ⟨.polynomial 54, [41, 16, 63], ⟨289, true, (201337/500000)⟩⟩, ⟨.polynomial 55, [77, 74, 16], ⟨345, true, (175029/500000)⟩⟩, ⟨.polynomial 56, [78, 29, 16], ⟨347, true, (325973/1000000)⟩⟩, ⟨.polynomial 57, [76, 23, 25], ⟨358, true, (357233/1000000)⟩⟩, ⟨.polynomial 58, [31, 24, 13], ⟨378, true, (333461/1000000)⟩⟩]
def state55 : List Endpoint := [⟨378, true, (333461/1000000)⟩, ⟨358, true, (357233/1000000)⟩, ⟨347, true, (325973/1000000)⟩, ⟨345, true, (175029/500000)⟩, ⟨289, true, (201337/500000)⟩, ⟨258, true, (359359/1000000)⟩, ⟨125, true, (402897/1000000)⟩, ⟨249, true, (458187/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 77, [31, 73, 69], ⟨459, true, (142887/500000)⟩⟩, ⟨.polynomial 59, [71, 70, 36], ⟨569, true, (147567/500000)⟩⟩, ⟨.polynomial 60, [32, 71, 45], ⟨589, true, (380599/1000000)⟩⟩, ⟨.polynomial 1, [103, 95, 15, 47, 68], ⟨28, true, (136569/1000000)⟩⟩, ⟨.polynomial 2, [103, 96, 0, 98, 70], ⟨18, true, (55973/500000)⟩⟩, ⟨.polynomial 4, [105, 6, 103, 93, 69], ⟨235, true, (64193/500000)⟩⟩, ⟨.polynomial 70, [17, 90, 99, 15, 72], ⟨457, true, (99799/1000000)⟩⟩, ⟨.polynomial 6, [100, 12, 99, 91, 73], ⟨578, true, (70987/500000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (70987/500000)⟩, ⟨457, true, (99799/1000000)⟩, ⟨235, true, (64193/500000)⟩, ⟨18, true, (55973/500000)⟩, ⟨28, true, (136569/1000000)⟩, ⟨589, true, (380599/1000000)⟩, ⟨569, true, (147567/500000)⟩, ⟨459, true, (142887/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 61, [90, 37, 84, 55, 41], ⟨149, true, (113563/1000000)⟩⟩, ⟨.polynomial 10, [101, 23, 99, 1, 43], ⟨568, true, (16727/125000)⟩⟩, ⟨.polynomial 71, [39, 19, 83, 16, 1, 94, 69], ⟨147, true, (28087/250000)⟩⟩, ⟨.polynomial 72, [61, 39, 11, 96, 91, 34, 33], ⟨268, true, (100821/1000000)⟩⟩, ⟨.polynomial 17, [102, 50, 80, 110, 52, 90, 69], ⟨69, true, (191113/1000000)⟩⟩, ⟨.polynomial 73, [25, 38, 105, 41, 9, 91, 73], ⟨36, true, (19659/125000)⟩⟩, ⟨.polynomial 78, [13, 42, 53, 95, 21, 92, 75], ⟨369, true, (15359/100000)⟩⟩, ⟨.polynomial 20, [107, 88, 55, 8, 52, 65, 67], ⟨47, true, (165859/1000000)⟩⟩]
def state57 : List Endpoint := [⟨47, true, (165859/1000000)⟩, ⟨369, true, (15359/100000)⟩, ⟨36, true, (19659/125000)⟩, ⟨69, true, (191113/1000000)⟩, ⟨268, true, (100821/1000000)⟩, ⟨147, true, (28087/250000)⟩, ⟨568, true, (16727/125000)⟩, ⟨149, true, (113563/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 74, [24, 87, 89, 22, 23, 88, 71], ⟨279, true, (12383/62500)⟩⟩, ⟨.polynomial 75, [117, 7, 105, 27, 13, 95, 43], ⟨38, true, (138111/1000000)⟩⟩, ⟨.polynomial 22, [93, 60, 110, 91, 113, 87, 81], ⟨789, true, (36413/250000)⟩⟩, ⟨.polynomial 23, [113, 0, 14, 88, 111, 48, 72], ⟨79, true, (107711/1000000)⟩⟩, ⟨.polynomial 25, [23, 49, 99, 93, 102, 89, 75], ⟨379, true, (97691/500000)⟩⟩, ⟨.polynomial 64, [15, 89, 99, 25, 49, 18, 77], ⟨256, true, (24989/200000)⟩⟩, ⟨.polynomial 29, [6, 115, 15], ⟨45, true, (179329/500000)⟩⟩, ⟨.polynomial 32, [113, 10, 91], ⟨89, true, (377113/1000000)⟩⟩]
def state58 : List Endpoint := [⟨89, true, (377113/1000000)⟩, ⟨45, true, (179329/500000)⟩, ⟨256, true, (24989/200000)⟩, ⟨379, true, (97691/500000)⟩, ⟨79, true, (107711/1000000)⟩, ⟨789, true, (36413/250000)⟩, ⟨38, true, (138111/1000000)⟩, ⟨279, true, (12383/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨89, true, (377113/1000000)⟩, ⟨45, true, (179329/500000)⟩, ⟨256, true, (24989/200000)⟩, ⟨379, true, (97691/500000)⟩, ⟨79, true, (107711/1000000)⟩, ⟨789, true, (36413/250000)⟩, ⟨38, true, (138111/1000000)⟩, ⟨279, true, (12383/62500)⟩, ⟨47, true, (165859/1000000)⟩, ⟨369, true, (15359/100000)⟩, ⟨36, true, (19659/125000)⟩, ⟨69, true, (191113/1000000)⟩, ⟨268, true, (100821/1000000)⟩, ⟨147, true, (28087/250000)⟩, ⟨568, true, (16727/125000)⟩, ⟨149, true, (113563/1000000)⟩, ⟨457, true, (99799/1000000)⟩, ⟨235, true, (64193/500000)⟩, ⟨28, true, (136569/1000000)⟩, ⟨569, true, (147567/500000)⟩, ⟨378, true, (333461/1000000)⟩, ⟨347, true, (325973/1000000)⟩, ⟨345, true, (175029/500000)⟩, ⟨125, true, (402897/1000000)⟩, ⟨247, true, (182571/500000)⟩, ⟨56, true, (348701/1000000)⟩, ⟨25, true, (399861/1000000)⟩, ⟨24, true, (373749/1000000)⟩, ⟨678, true, (100881/1000000)⟩, ⟨78, true, (379503/1000000)⟩, ⟨67, true, (162701/1000000)⟩, ⟨27, true, (213861/1000000)⟩, ⟨467, true, (130831/1000000)⟩, ⟨456, true, (82029/500000)⟩, ⟨269, true, (52239/250000)⟩, ⟨267, true, (141311/1000000)⟩, ⟨26, true, (187749/1000000)⟩, ⟨236, true, (6047/62500)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 24, 26, 27, 30, 32, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 47, 48, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 65, [73, 2, 33], ⟨245, true, (382003/1000000)⟩⟩, ⟨.polynomial 34, [3, 13, 15], ⟨258, true, (179791/500000)⟩⟩, ⟨.polynomial 35, [74, 9, 60], ⟨259, true, (6002/15625)⟩⟩, ⟨.polynomial 36, [15, 37, 60], ⟨289, true, (402777/1000000)⟩⟩, ⟨.polynomial 38, [70, 7, 62], ⟨359, true, (190691/500000)⟩⟩, ⟨.polynomial 40, [21, 18, 66], ⟨145, true, (305147/1000000)⟩⟩, ⟨.polynomial 76, [22, 68, 64], ⟨459, true, (285799/1000000)⟩⟩, ⟨.polynomial 66, [4, 62], ⟨59, true, (62519/500000)⟩⟩]
def state59 : List Endpoint := [⟨59, true, (62519/500000)⟩, ⟨459, true, (285799/1000000)⟩, ⟨145, true, (305147/1000000)⟩, ⟨359, true, (190691/500000)⟩, ⟨289, true, (402777/1000000)⟩, ⟨259, true, (6002/15625)⟩, ⟨258, true, (179791/500000)⟩, ⟨245, true, (382003/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [34, 56], ⟨29, true, (105539/1000000)⟩⟩, ⟨.polynomial 43, [28, 52], ⟨469, true, (78129/500000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (694853/1000000)⟩⟩, ⟨.polynomial 45, [33], ⟨135, false, (324971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [68, 85, 96, 48, 16, 19, 74], ⟨679, true, (3411/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 85, 94, 44, 31, 64], ⟨78, false, (124363/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 86, 95, 45, 99, 91, 2], ⟨137, false, (449671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [70, 87, 96, 46, 25, 52, 82], ⟨367, true, (12771/125000)⟩⟩]
def state60 : List Endpoint := [⟨367, true, (12771/125000)⟩, ⟨137, false, (449671/1000000)⟩, ⟨78, false, (124363/200000)⟩, ⟨679, true, (3411/31250)⟩, ⟨135, false, (324971/500000)⟩, ⟨134, false, (694853/1000000)⟩, ⟨469, true, (78129/500000)⟩, ⟨29, true, (105539/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [71, 88, 97, 47, 17, 15], ⟨457, true, (24957/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [72, 89, 98, 48, 97, 15], ⟨578, true, (35501/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 1, 99, 26, 97, 33, 78], ⟨179, true, (95771/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 33, 97, 44, 107, 36, 95], ⟨236, true, (48377/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [71, 2, 49, 101, 108, 37, 96], ⟨237, true, (108321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 49, 99, 51, 101, 3], ⟨568, true, (13383/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [62, 54, 57, 95, 72, 94], ⟨256, false, (208407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 55, 58, 96, 99, 91, 43], ⟨368, true, (65229/500000)⟩⟩]
def state61 : List Endpoint := [⟨368, true, (65229/500000)⟩, ⟨256, false, (208407/500000)⟩, ⟨568, true, (13383/100000)⟩, ⟨237, true, (108321/1000000)⟩, ⟨236, true, (48377/500000)⟩, ⟨179, true, (95771/1000000)⟩, ⟨578, true, (35501/250000)⟩, ⟨457, true, (24957/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [71, 57, 91, 93, 112, 51, 50], ⟨26, true, (187943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 58, 92, 94, 4, 49, 97], ⟨267, true, (70669/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 87, 64, 92, 73, 15], ⟨347, false, (554861/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [73, 5, 3, 94, 102, 24, 23], ⟨269, true, (209037/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [73, 85, 37, 4, 50, 92, 21], ⟨456, true, (164099/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [74, 86, 38, 5, 50, 68, 91], ⟨467, true, (2617/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [73, 88, 92, 13, 57, 56, 21], ⟨27, true, (107109/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [74, 89, 93, 14, 115, 56, 42], ⟨67, true, (162747/1000000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (162747/1000000)⟩, ⟨27, true, (107109/500000)⟩, ⟨467, true, (2617/20000)⟩, ⟨456, true, (164099/1000000)⟩, ⟨269, true, (209037/1000000)⟩, ⟨347, false, (554861/1000000)⟩, ⟨267, true, (70669/500000)⟩, ⟨26, true, (187943/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨67, true, (162747/1000000)⟩, ⟨27, true, (107109/500000)⟩, ⟨467, true, (2617/20000)⟩, ⟨456, true, (164099/1000000)⟩, ⟨269, true, (209037/1000000)⟩, ⟨347, false, (554861/1000000)⟩, ⟨267, true, (70669/500000)⟩, ⟨26, true, (187943/1000000)⟩, ⟨368, true, (65229/500000)⟩, ⟨256, false, (208407/500000)⟩, ⟨568, true, (13383/100000)⟩, ⟨236, true, (48377/500000)⟩, ⟨179, true, (95771/1000000)⟩, ⟨578, true, (35501/250000)⟩, ⟨457, true, (24957/250000)⟩, ⟨367, true, (12771/125000)⟩, ⟨137, false, (449671/1000000)⟩, ⟨78, false, (124363/200000)⟩, ⟨679, true, (3411/31250)⟩, ⟨469, true, (78129/500000)⟩, ⟨59, true, (62519/500000)⟩, ⟨359, true, (190691/500000)⟩, ⟨259, true, (6002/15625)⟩, ⟨89, true, (377113/1000000)⟩, ⟨256, true, (24989/200000)⟩, ⟨79, true, (107711/1000000)⟩, ⟨789, true, (36413/250000)⟩, ⟨38, true, (138111/1000000)⟩, ⟨47, true, (165859/1000000)⟩, ⟨268, true, (100821/1000000)⟩, ⟨147, true, (28087/250000)⟩, ⟨125, true, (402897/1000000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 27, 29, 32, 34, 36, 37, 38, 40, 44, 45, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [37, 52, 56, 14, 77, 74, 23], ⟨78, true, (379523/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [38, 53, 57, 15, 69, 32, 66], ⟨127, true, (2169/10000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [39, 54, 58, 16, 59, 12, 53], ⟨678, true, (12611/125000)⟩⟩, ⟨.polynomial 47, [10, 81, 70], ⟨24, true, (373943/1000000)⟩⟩, ⟨.polynomial 48, [5, 79, 70], ⟨25, true, (200109/500000)⟩⟩, ⟨.polynomial 68, [33, 80, 19], ⟨45, true, (358687/1000000)⟩⟩, ⟨.polynomial 49, [81, 6, 59], ⟨56, true, (348747/1000000)⟩⟩, ⟨.polynomial 50, [74, 31, 10], ⟨245, true, (95511/250000)⟩⟩]
def state63 : List Endpoint := [⟨245, true, (95511/250000)⟩, ⟨56, true, (348747/1000000)⟩, ⟨45, true, (358687/1000000)⟩, ⟨25, true, (200109/500000)⟩, ⟨24, true, (373943/1000000)⟩, ⟨678, true, (12611/125000)⟩, ⟨127, true, (2169/10000)⟩, ⟨78, true, (379523/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 51, [75, 14, 10], ⟨247, true, (91297/250000)⟩⟩, ⟨.polynomial 52, [76, 13, 28], ⟨249, true, (91659/200000)⟩⟩, ⟨.polynomial 53, [76, 8, 65], ⟨125, true, (4029/10000)⟩⟩, ⟨.polynomial 69, [35, 40, 21], ⟨258, true, (89899/250000)⟩⟩, ⟨.polynomial 54, [41, 16, 63], ⟨289, true, (201429/500000)⟩⟩, ⟨.polynomial 55, [76, 74, 16], ⟨345, true, (350099/1000000)⟩⟩, ⟨.polynomial 56, [77, 29, 16], ⟨347, true, (163009/500000)⟩⟩, ⟨.polynomial 57, [76, 23, 25], ⟨358, true, (44661/125000)⟩⟩]
def state64 : List Endpoint := [⟨358, true, (44661/125000)⟩, ⟨347, true, (163009/500000)⟩, ⟨345, true, (350099/1000000)⟩, ⟨289, true, (201429/500000)⟩, ⟨258, true, (89899/250000)⟩, ⟨125, true, (4029/10000)⟩, ⟨249, true, (91659/200000)⟩, ⟨247, true, (91297/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 58, [31, 24, 13], ⟨378, true, (166757/500000)⟩⟩, ⟨.polynomial 77, [31, 73, 69], ⟨459, true, (71457/250000)⟩⟩, ⟨.polynomial 59, [71, 70, 36], ⟨569, true, (18447/62500)⟩⟩, ⟨.polynomial 60, [32, 71, 45], ⟨589, true, (23791/62500)⟩⟩, ⟨.polynomial 1, [102, 94, 15, 47, 68], ⟨28, true, (136699/1000000)⟩⟩, ⟨.polynomial 2, [102, 95, 0, 97, 70], ⟨18, true, (111963/1000000)⟩⟩, ⟨.polynomial 4, [104, 6, 102, 92, 69], ⟨235, true, (25679/200000)⟩⟩, ⟨.polynomial 70, [17, 89, 98, 15, 72], ⟨457, true, (99837/1000000)⟩⟩]
def state65 : List Endpoint := [⟨457, true, (99837/1000000)⟩, ⟨235, true, (25679/200000)⟩, ⟨18, true, (111963/1000000)⟩, ⟨28, true, (136699/1000000)⟩, ⟨589, true, (23791/62500)⟩, ⟨569, true, (18447/62500)⟩, ⟨459, true, (71457/250000)⟩, ⟨378, true, (166757/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 6, [99, 12, 98, 90, 73], ⟨578, true, (71003/500000)⟩⟩, ⟨.polynomial 61, [89, 37, 84, 55, 41], ⟨149, true, (28407/250000)⟩⟩, ⟨.polynomial 10, [100, 23, 98, 1, 43], ⟨568, true, (66919/500000)⟩⟩, ⟨.polynomial 71, [39, 19, 83, 16, 1, 93, 69], ⟨147, true, (56193/500000)⟩⟩, ⟨.polynomial 72, [61, 39, 11, 95, 90, 34, 33], ⟨268, true, (50429/500000)⟩⟩, ⟨.polynomial 17, [101, 50, 80, 109, 52, 90, 69], ⟨69, true, (191129/1000000)⟩⟩, ⟨.polynomial 73, [25, 38, 104, 41, 9, 91, 73], ⟨36, true, (78677/500000)⟩⟩, ⟨.polynomial 78, [13, 42, 53, 94, 21, 92, 75], ⟨369, true, (153623/1000000)⟩⟩]
def state66 : List Endpoint := [⟨369, true, (153623/1000000)⟩, ⟨36, true, (78677/500000)⟩, ⟨69, true, (191129/1000000)⟩, ⟨268, true, (50429/500000)⟩, ⟨147, true, (56193/500000)⟩, ⟨568, true, (66919/500000)⟩, ⟨149, true, (28407/250000)⟩, ⟨578, true, (71003/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 20, [106, 88, 55, 8, 52, 65, 67], ⟨47, true, (16589/100000)⟩⟩, ⟨.polynomial 74, [24, 87, 89, 22, 23, 88, 71], ⟨279, true, (198153/1000000)⟩⟩, ⟨.polynomial 75, [116, 7, 104, 27, 13, 95, 43], ⟨38, true, (5527/40000)⟩⟩, ⟨.polynomial 22, [93, 60, 109, 91, 112, 87, 81], ⟨789, true, (145661/1000000)⟩⟩, ⟨.polynomial 23, [112, 0, 14, 88, 110, 48, 72], ⟨79, true, (107733/1000000)⟩⟩, ⟨.polynomial 64, [14, 88, 98, 24, 48, 17, 76], ⟨256, true, (6249/50000)⟩⟩, ⟨.polynomial 29, [5, 113, 14], ⟨45, true, (358727/1000000)⟩⟩, ⟨.polynomial 32, [111, 9, 90], ⟨89, true, (377129/1000000)⟩⟩]
def state67 : List Endpoint := [⟨89, true, (377129/1000000)⟩, ⟨45, true, (358727/1000000)⟩, ⟨256, true, (6249/50000)⟩, ⟨79, true, (107733/1000000)⟩, ⟨789, true, (145661/1000000)⟩, ⟨38, true, (5527/40000)⟩, ⟨279, true, (198153/1000000)⟩, ⟨47, true, (16589/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨89, true, (377129/1000000)⟩, ⟨45, true, (358727/1000000)⟩, ⟨256, true, (6249/50000)⟩, ⟨79, true, (107733/1000000)⟩, ⟨789, true, (145661/1000000)⟩, ⟨38, true, (5527/40000)⟩, ⟨279, true, (198153/1000000)⟩, ⟨47, true, (16589/100000)⟩, ⟨369, true, (153623/1000000)⟩, ⟨36, true, (78677/500000)⟩, ⟨69, true, (191129/1000000)⟩, ⟨268, true, (50429/500000)⟩, ⟨147, true, (56193/500000)⟩, ⟨568, true, (66919/500000)⟩, ⟨149, true, (28407/250000)⟩, ⟨457, true, (99837/1000000)⟩, ⟨235, true, (25679/200000)⟩, ⟨28, true, (136699/1000000)⟩, ⟨569, true, (18447/62500)⟩, ⟨378, true, (166757/500000)⟩, ⟨347, true, (163009/500000)⟩, ⟨345, true, (350099/1000000)⟩, ⟨125, true, (4029/10000)⟩, ⟨247, true, (91297/250000)⟩, ⟨56, true, (348747/1000000)⟩, ⟨25, true, (200109/500000)⟩, ⟨24, true, (373943/1000000)⟩, ⟨678, true, (12611/125000)⟩, ⟨78, true, (379523/1000000)⟩, ⟨67, true, (162747/1000000)⟩, ⟨27, true, (107109/500000)⟩, ⟨467, true, (2617/20000)⟩, ⟨456, true, (164099/1000000)⟩, ⟨269, true, (209037/1000000)⟩, ⟨267, true, (70669/500000)⟩, ⟨26, true, (187943/1000000)⟩, ⟨236, true, (48377/500000)⟩, ⟨137, true, (110529/500000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 26, 29, 31, 33, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 65, [71, 2, 32], ⟨245, true, (382079/1000000)⟩⟩, ⟨.polynomial 34, [3, 12, 14], ⟨258, true, (89919/250000)⟩⟩, ⟨.polynomial 35, [72, 8, 58], ⟨259, true, (384153/1000000)⟩⟩, ⟨.polynomial 36, [14, 36, 58], ⟨289, true, (80579/200000)⟩⟩, ⟨.polynomial 40, [19, 16, 63], ⟨145, true, (305223/1000000)⟩⟩, ⟨.polynomial 76, [20, 65, 61], ⟨459, true, (285837/1000000)⟩⟩, ⟨.polynomial 66, [3, 59], ⟨59, true, (62523/500000)⟩⟩, ⟨.polynomial 67, [32, 54], ⟨29, true, (52817/500000)⟩⟩]
def state68 : List Endpoint := [⟨29, true, (52817/500000)⟩, ⟨59, true, (62523/500000)⟩, ⟨459, true, (285837/1000000)⟩, ⟨145, true, (305223/1000000)⟩, ⟨289, true, (80579/200000)⟩, ⟨259, true, (384153/1000000)⟩, ⟨258, true, (89919/250000)⟩, ⟨245, true, (382079/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 43, [26, 50], ⟨469, true, (39067/250000)⟩⟩, ⟨.polynomial 44, [4], ⟨134, false, (694777/1000000)⟩⟩, ⟨.polynomial 45, [31], ⟨135, false, (649901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [65, 82, 93, 46, 14, 17, 71], ⟨679, true, (54579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [65, 82, 91, 42, 29, 61], ⟨78, false, (310899/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [66, 83, 92, 43, 96, 88, 2], ⟨137, false, (449641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [67, 84, 93, 44, 23, 50, 79], ⟨367, true, (102179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [68, 85, 94, 45, 16, 14], ⟨457, true, (99847/1000000)⟩⟩]
def state69 : List Endpoint := [⟨457, true, (99847/1000000)⟩, ⟨367, true, (102179/1000000)⟩, ⟨137, false, (449641/1000000)⟩, ⟨78, false, (310899/500000)⟩, ⟨679, true, (54579/500000)⟩, ⟨135, false, (649901/1000000)⟩, ⟨134, false, (694777/1000000)⟩, ⟨469, true, (39067/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [69, 86, 95, 46, 94, 14], ⟨578, true, (142017/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [67, 1, 96, 24, 94, 31, 75], ⟨179, true, (4789/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 31, 94, 42, 104, 34, 92], ⟨236, true, (19351/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 2, 47, 98, 105, 35, 93], ⟨237, true, (54163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 47, 96, 49, 98, 3], ⟨568, true, (133843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [60, 52, 55, 92, 69, 91], ⟨256, false, (52099/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [61, 53, 56, 93, 96, 88, 41], ⟨368, true, (130467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [69, 55, 88, 90, 109, 49, 48], ⟨26, true, (2938/15625)⟩⟩]
def state70 : List Endpoint := [⟨26, true, (2938/15625)⟩, ⟨368, true, (130467/1000000)⟩, ⟨256, false, (52099/125000)⟩, ⟨568, true, (133843/1000000)⟩, ⟨237, true, (54163/500000)⟩, ⟨236, true, (19351/200000)⟩, ⟨179, true, (4789/50000)⟩, ⟨578, true, (142017/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [70, 56, 89, 91, 4, 47, 94], ⟨267, true, (35337/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 84, 62, 89, 71, 15], ⟨347, false, (554813/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [71, 5, 3, 91, 99, 23, 22], ⟨269, true, (209067/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [71, 82, 35, 4, 48, 89, 21], ⟨456, true, (82057/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [72, 83, 36, 5, 48, 66, 88], ⟨467, true, (130857/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [71, 85, 89, 13, 55, 54, 21], ⟨27, true, (214383/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [72, 86, 90, 14, 112, 54, 40], ⟨67, true, (162763/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [73, 87, 91, 15, 112, 109, 31], ⟨78, true, (379531/1000000)⟩⟩]
def state71 : List Endpoint := [⟨78, true, (379531/1000000)⟩, ⟨67, true, (162763/1000000)⟩, ⟨27, true, (214383/1000000)⟩, ⟨467, true, (130857/1000000)⟩, ⟨456, true, (82057/500000)⟩, ⟨269, true, (209067/1000000)⟩, ⟨347, false, (554813/1000000)⟩, ⟨267, true, (35337/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨78, true, (379531/1000000)⟩, ⟨67, true, (162763/1000000)⟩, ⟨27, true, (214383/1000000)⟩, ⟨467, true, (130857/1000000)⟩, ⟨456, true, (82057/500000)⟩, ⟨269, true, (209067/1000000)⟩, ⟨347, false, (554813/1000000)⟩, ⟨267, true, (35337/250000)⟩, ⟨26, true, (2938/15625)⟩, ⟨368, true, (130467/1000000)⟩, ⟨256, false, (52099/125000)⟩, ⟨568, true, (133843/1000000)⟩, ⟨236, true, (19351/200000)⟩, ⟨179, true, (4789/50000)⟩, ⟨578, true, (142017/1000000)⟩, ⟨457, true, (99847/1000000)⟩, ⟨367, true, (102179/1000000)⟩, ⟨137, false, (449641/1000000)⟩, ⟨78, false, (310899/500000)⟩, ⟨679, true, (54579/500000)⟩, ⟨469, true, (39067/250000)⟩, ⟨59, true, (62523/500000)⟩, ⟨259, true, (384153/1000000)⟩, ⟨89, true, (377129/1000000)⟩, ⟨256, true, (6249/50000)⟩, ⟨79, true, (107733/1000000)⟩, ⟨789, true, (145661/1000000)⟩, ⟨38, true, (5527/40000)⟩, ⟨47, true, (16589/100000)⟩, ⟨268, true, (50429/500000)⟩, ⟨147, true, (56193/500000)⟩, ⟨125, true, (4029/10000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 29, 32, 34, 35, 36, 37, 39, 43, 44, 54, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [36, 50, 54, 15, 65, 31, 62], ⟨127, true, (216901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [37, 51, 55, 16, 56, 12, 50], ⟨678, true, (10089/100000)⟩⟩, ⟨.polynomial 47, [10, 77, 66], ⟨24, true, (23377/62500)⟩⟩, ⟨.polynomial 48, [5, 75, 66], ⟨25, true, (400383/1000000)⟩⟩, ⟨.polynomial 68, [32, 76, 19], ⟨45, true, (358737/1000000)⟩⟩, ⟨.polynomial 49, [77, 6, 56], ⟨56, true, (348763/1000000)⟩⟩, ⟨.polynomial 50, [70, 30, 10], ⟨245, true, (191047/500000)⟩⟩, ⟨.polynomial 51, [71, 14, 10], ⟨247, true, (73041/200000)⟩⟩]
def state72 : List Endpoint := [⟨247, true, (73041/200000)⟩, ⟨245, true, (191047/500000)⟩, ⟨56, true, (348763/1000000)⟩, ⟨45, true, (358737/1000000)⟩, ⟨25, true, (400383/1000000)⟩, ⟨24, true, (23377/62500)⟩, ⟨678, true, (10089/100000)⟩, ⟨127, true, (216901/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 52, [72, 13, 28], ⟨249, true, (91667/200000)⟩⟩, ⟨.polynomial 53, [72, 8, 62], ⟨125, true, (402901/1000000)⟩⟩, ⟨.polynomial 54, [39, 15, 59], ⟨289, true, (16117/40000)⟩⟩, ⟨.polynomial 55, [71, 69, 15], ⟨345, true, (175057/500000)⟩⟩, ⟨.polynomial 56, [72, 28, 15], ⟨347, true, (81509/250000)⟩⟩, ⟨.polynomial 57, [71, 22, 24], ⟨358, true, (35731/100000)⟩⟩, ⟨.polynomial 58, [30, 23, 12], ⟨378, true, (10423/31250)⟩⟩, ⟨.polynomial 77, [30, 69, 65], ⟨459, true, (285847/1000000)⟩⟩]
def state73 : List Endpoint := [⟨459, true, (285847/1000000)⟩, ⟨378, true, (10423/31250)⟩, ⟨358, true, (35731/100000)⟩, ⟨347, true, (81509/250000)⟩, ⟨345, true, (175057/500000)⟩, ⟨289, true, (16117/40000)⟩, ⟨125, true, (402901/1000000)⟩, ⟨249, true, (91667/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 59, [67, 66, 35], ⟨569, true, (147579/500000)⟩⟩, ⟨.polynomial 60, [31, 67, 43], ⟨589, true, (190339/500000)⟩⟩, ⟨.polynomial 1, [97, 89, 14, 45, 64], ⟨28, true, (68377/500000)⟩⟩, ⟨.polynomial 2, [97, 90, 0, 92, 66], ⟨18, true, (111971/1000000)⟩⟩, ⟨.polynomial 4, [99, 6, 97, 87, 65], ⟨235, true, (128399/1000000)⟩⟩, ⟨.polynomial 70, [16, 84, 93, 14, 68], ⟨457, true, (99851/1000000)⟩⟩, ⟨.polynomial 61, [83, 35, 79, 52, 39], ⟨149, true, (28413/250000)⟩⟩, ⟨.polynomial 10, [94, 21, 92, 37, 41], ⟨568, true, (66923/500000)⟩⟩]
def state74 : List Endpoint := [⟨568, true, (66923/500000)⟩, ⟨149, true, (28413/250000)⟩, ⟨457, true, (99851/1000000)⟩, ⟨235, true, (128399/1000000)⟩, ⟨18, true, (111971/1000000)⟩, ⟨28, true, (68377/500000)⟩, ⟨589, true, (190339/500000)⟩, ⟨569, true, (147579/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 71, [37, 17, 78, 14, 1, 87, 65], ⟨147, true, (281/2500)⟩⟩, ⟨.polynomial 72, [57, 37, 10, 89, 84, 32, 31], ⟨268, true, (100873/1000000)⟩⟩, ⟨.polynomial 78, [10, 38, 48, 86, 17, 84, 68], ⟨369, true, (30727/200000)⟩⟩, ⟨.polynomial 20, [98, 81, 50, 5, 48, 59, 61], ⟨47, true, (165901/1000000)⟩⟩, ⟨.polynomial 74, [20, 80, 82, 18, 19, 81, 65], ⟨279, true, (99081/500000)⟩⟩, ⟨.polynomial 75, [108, 5, 96, 23, 10, 87, 39], ⟨38, true, (691/5000)⟩⟩, ⟨.polynomial 22, [86, 55, 101, 84, 104, 80, 74], ⟨789, true, (2276/15625)⟩⟩, ⟨.polynomial 23, [104, 0, 11, 81, 102, 44, 66], ⟨79, true, (53871/500000)⟩⟩]
def state75 : List Endpoint := [⟨79, true, (53871/500000)⟩, ⟨789, true, (2276/15625)⟩, ⟨38, true, (691/5000)⟩, ⟨279, true, (99081/500000)⟩, ⟨47, true, (165901/1000000)⟩, ⟨369, true, (30727/200000)⟩, ⟨268, true, (100873/1000000)⟩, ⟨147, true, (281/2500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨79, true, (53871/500000)⟩, ⟨38, true, (691/5000)⟩, ⟨279, true, (99081/500000)⟩, ⟨47, true, (165901/1000000)⟩, ⟨369, true, (30727/200000)⟩, ⟨268, true, (100873/1000000)⟩, ⟨147, true, (281/2500)⟩, ⟨568, true, (66923/500000)⟩, ⟨149, true, (28413/250000)⟩, ⟨457, true, (99851/1000000)⟩, ⟨235, true, (128399/1000000)⟩, ⟨28, true, (68377/500000)⟩, ⟨589, true, (190339/500000)⟩, ⟨569, true, (147579/500000)⟩, ⟨378, true, (10423/31250)⟩, ⟨347, true, (81509/250000)⟩, ⟨345, true, (175057/500000)⟩, ⟨289, true, (16117/40000)⟩, ⟨125, true, (402901/1000000)⟩, ⟨247, true, (73041/200000)⟩, ⟨25, true, (400383/1000000)⟩, ⟨24, true, (23377/62500)⟩, ⟨678, true, (10089/100000)⟩, ⟨78, true, (379531/1000000)⟩, ⟨67, true, (162763/1000000)⟩, ⟨27, true, (214383/1000000)⟩, ⟨467, true, (130857/1000000)⟩, ⟨456, true, (82057/500000)⟩, ⟨269, true, (209067/1000000)⟩, ⟨267, true, (35337/250000)⟩, ⟨26, true, (2938/15625)⟩, ⟨236, true, (19351/200000)⟩, ⟨478, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 24, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 44, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 64, [10, 46, 55, 17, 31, 12, 37], ⟨256, true, (124993/1000000)⟩⟩, ⟨.polynomial 29, [4, 68, 10], ⟨45, true, (11211/31250)⟩⟩, ⟨.polynomial 65, [62, 1, 29], ⟨245, true, (382107/1000000)⟩⟩, ⟨.polynomial 34, [2, 8, 10], ⟨258, true, (11241/31250)⟩⟩, ⟨.polynomial 35, [63, 6, 51], ⟨259, true, (192081/500000)⟩⟩, ⟨.polynomial 36, [10, 33, 51], ⟨289, true, (20147/50000)⟩⟩, ⟨.polynomial 76, [15, 57, 53], ⟨459, true, (285851/1000000)⟩⟩, ⟨.polynomial 67, [27, 47], ⟨29, true, (105677/1000000)⟩⟩]
def state76 : List Endpoint := [⟨29, true, (105677/1000000)⟩, ⟨459, true, (285851/1000000)⟩, ⟨289, true, (20147/50000)⟩, ⟨259, true, (192081/500000)⟩, ⟨258, true, (11241/31250)⟩, ⟨245, true, (382107/1000000)⟩, ⟨45, true, (11211/31250)⟩, ⟨256, true, (124993/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 43, [21, 43], ⟨469, true, (156271/1000000)⟩⟩, ⟨.polynomial 45, [25], ⟨135, false, (324943/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [55, 70, 80, 40, 10, 12, 61], ⟨679, true, (2729/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [55, 70, 78, 36, 22, 52], ⟨78, false, (62179/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [56, 71, 79, 37, 83, 75, 2], ⟨137, false, (44963/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [57, 72, 80, 38, 11, 10], ⟨457, true, (49927/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [58, 73, 81, 39, 80, 10], ⟨578, true, (71011/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [57, 1, 82, 18, 80, 23, 64], ⟨179, true, (95783/1000000)⟩⟩]
def state77 : List Endpoint := [⟨179, true, (95783/1000000)⟩, ⟨578, true, (71011/500000)⟩, ⟨457, true, (49927/500000)⟩, ⟨137, false, (44963/100000)⟩, ⟨78, false, (62179/100000)⟩, ⟨679, true, (2729/25000)⟩, ⟨135, false, (324943/500000)⟩, ⟨469, true, (156271/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 1, 39, 83, 89, 26, 78], ⟨237, true, (13541/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [5, 39, 81, 41, 83, 2], ⟨568, true, (16731/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 44, 47, 78, 80, 74, 32], ⟨368, true, (13047/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [58, 46, 74, 76, 2, 38, 78], ⟨267, true, (17669/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [58, 2, 1, 75, 81, 15, 14], ⟨269, true, (209077/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [58, 67, 25, 2, 37, 74, 14], ⟨456, true, (4103/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [59, 68, 26, 3, 37, 54, 73], ⟨467, true, (6543/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [58, 70, 74, 9, 44, 43, 15], ⟨27, true, (107229/500000)⟩⟩]
def state78 : List Endpoint := [⟨27, true, (107229/500000)⟩, ⟨467, true, (6543/50000)⟩, ⟨456, true, (4103/25000)⟩, ⟨269, true, (209077/1000000)⟩, ⟨267, true, (17669/125000)⟩, ⟨368, true, (13047/100000)⟩, ⟨568, true, (16731/125000)⟩, ⟨237, true, (13541/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨27, true, (107229/500000)⟩, ⟨467, true, (6543/50000)⟩, ⟨456, true, (4103/25000)⟩, ⟨269, true, (209077/1000000)⟩, ⟨267, true, (17669/125000)⟩, ⟨368, true, (13047/100000)⟩, ⟨568, true, (16731/125000)⟩, ⟨179, true, (95783/1000000)⟩, ⟨578, true, (71011/500000)⟩, ⟨457, true, (49927/500000)⟩, ⟨137, false, (44963/100000)⟩, ⟨78, false, (62179/100000)⟩, ⟨679, true, (2729/25000)⟩, ⟨469, true, (156271/1000000)⟩, ⟨256, true, (124993/1000000)⟩, ⟨79, true, (53871/500000)⟩, ⟨38, true, (691/5000)⟩, ⟨47, true, (165901/1000000)⟩, ⟨147, true, (281/2500)⟩, ⟨125, true, (402901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 23, 24, 25, 27, 30, 42, 58, 59, 60, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 96, 97] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [21, 28, 32, 9, 33, 6, 27], ⟨678, true, (100891/1000000)⟩⟩, ⟨.polynomial 48, [1, 46, 40], ⟨25, true, (200229/500000)⟩⟩, ⟨.polynomial 68, [19, 47, 11], ⟨45, true, (71751/200000)⟩⟩, ⟨.polynomial 50, [43, 17, 5], ⟨245, true, (382113/1000000)⟩⟩, ⟨.polynomial 51, [44, 8, 5], ⟨247, true, (91303/250000)⟩⟩, ⟨.polynomial 52, [45, 8, 18], ⟨249, true, (114587/250000)⟩⟩, ⟨.polynomial 59, [35, 34, 18], ⟨569, true, (7379/25000)⟩⟩, ⟨.polynomial 1, [56, 51, 5, 23, 32], ⟨28, true, (68389/500000)⟩⟩]
def state79 : List Endpoint := [⟨28, true, (68389/500000)⟩, ⟨569, true, (7379/25000)⟩, ⟨249, true, (114587/250000)⟩, ⟨247, true, (91303/250000)⟩, ⟨245, true, (382113/1000000)⟩, ⟨45, true, (71751/200000)⟩, ⟨25, true, (200229/500000)⟩, ⟨678, true, (100891/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 2, [56, 52, 0, 54, 34], ⟨18, true, (55987/500000)⟩⟩, ⟨.polynomial 70, [6, 48, 54, 5, 35], ⟨457, true, (6241/62500)⟩⟩, ⟨.polynomial 61, [48, 17, 45, 28, 20], ⟨149, true, (5683/50000)⟩⟩, ⟨.polynomial 10, [55, 10, 53, 19, 22], ⟨568, true, (133849/1000000)⟩⟩, ⟨.polynomial 71, [19, 8, 44, 31, 1, 51, 35], ⟨147, true, (22481/200000)⟩⟩, ⟨.polynomial 74, [8, 43, 45, 32, 7, 44, 35], ⟨279, true, (99083/500000)⟩⟩, ⟨.polynomial 22, [48, 29, 58, 46, 61, 42, 38], ⟨789, true, (29133/200000)⟩⟩, ⟨.polynomial 23, [61, 0, 6, 43, 59, 22, 35], ⟨79, true, (21549/200000)⟩⟩]
def state80 : List Endpoint := [⟨79, true, (21549/200000)⟩, ⟨789, true, (29133/200000)⟩, ⟨279, true, (99083/500000)⟩, ⟨147, true, (22481/200000)⟩, ⟨568, true, (133849/1000000)⟩, ⟨149, true, (5683/50000)⟩, ⟨457, true, (6241/62500)⟩, ⟨18, true, (55987/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨79, true, (21549/200000)⟩, ⟨279, true, (99083/500000)⟩, ⟨147, true, (22481/200000)⟩, ⟨568, true, (133849/1000000)⟩, ⟨457, true, (6241/62500)⟩, ⟨569, true, (7379/25000)⟩, ⟨368, true, (13047/100000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 2, 3, 4, 6, 9, 21, 44, 46, 48, 49, 52, 53, 55, 56, 57, 58, 59, 60, 63, 64, 65] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 35, [13, 1, 7], ⟨259, true, (192083/500000)⟩⟩, ⟨.polynomial 79, [12, 7, 4], ⟨358, true, (357319/1000000)⟩⟩, ⟨.polynomial 76, [6, 11, 9], ⟨459, true, (8933/31250)⟩⟩]
def state81 : List Endpoint := [⟨459, true, (8933/31250)⟩, ⟨358, true, (357319/1000000)⟩, ⟨259, true, (192083/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-192083/500000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-357319/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((22317/31250),[]), (1,[3, 12])]
def factor3 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-7379/25000),[])]
def factor5 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-22481/200000),[])]
def factor6 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-21549/200000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-99083/500000),[])]
def factor11 : Polynomial := [(1,[2]),(-1,[4])]
def factor12 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor20 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation31
def factor31 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
def factor32 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor33 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨259, true, (192083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((192083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (357319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((357319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (8933/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((8933/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (7379/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((7379/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (22481/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((22481/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (21549/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((21549/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (99083/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((99083/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation34.terms (by simpa [CoordinateRelation34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((1861/12500),(507203/1000000)), ((132433/1000000),(31089/62500)), ((25719/50000),(377437/500000)), ((85757/200000),(370093/500000)), ((25719/50000),(377437/500000)), ((85757/200000),(10639/12500)), ((598813/1000000),(211033/250000)), ((239843/1000000),(581061/1000000)), ((150407/500000),(651679/1000000)), ((307119/500000),(220/251)), ((862047/1000000),1), ((1861/12500),(46651/100000)), ((132433/1000000),(196687/500000)), ((640619/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(431747/500000)), ((23343/55000),(771579/1000000)), ((9291/20000),(220/251)), ((23343/55000),(220/251)), ((258709/500000),(428249/500000)), ((90999/500000),(38001/62500)), ((166351/1000000),(74633/100000)), ((258709/500000),(220/251)), ((786693/1000000),1), ((31/251),(553493/1000000)), ((31/251),(57899/125000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,4,true,(9291/20000)⟩, ⟨0,12,false,(492329/1000000)⟩, ⟨1,2,false,(431747/500000)⟩, ⟨1,10,true,(786693/1000000)⟩, ⟨2,3,false,(771579/1000000)⟩, ⟨2,12,false,(57899/125000)⟩, ⟨3,6,false,(428249/500000)⟩, ⟨4,7,false,(38001/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((9291/20000),(431747/500000)), ((23343/55000),(771579/1000000)), ((9291/20000),(431747/500000)), ((23343/55000),(220/251)), ((525509/1000000),(428249/500000)), ((25201/125000),(38001/62500)), ((251731/1000000),(74633/100000)), ((584703/1000000),(220/251)), ((786693/1000000),1), ((31/251),(553493/1000000)), ((31/251),(57899/125000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨5,9,true,(536823/1000000)⟩, ⟨6,7,true,(25201/125000)⟩, ⟨7,6,true,(525509/1000000)⟩, ⟨8,9,true,(584703/1000000)⟩, ⟨9,8,true,(93957/500000)⟩, ⟨10,8,true,(251731/1000000)⟩, ⟨11,2,true,(9291/20000)⟩, ⟨11,4,false,(431747/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125677/1000000),(31657/55000)), ((124437/1000000),(32367/62500)), ((9291/20000),(53501/62500)), ((23343/55000),(771579/1000000)), ((9291/20000),(53501/62500)), ((23343/55000),(10913/12500)), ((525509/1000000),(428249/500000)), ((25201/125000),(38001/62500)), ((251731/1000000),(74633/100000)), ((584703/1000000),(220/251)), ((786693/1000000),1), ((125677/1000000),(553493/1000000)), ((124437/1000000),(57899/125000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨12,0,true,(125677/1000000)⟩, ⟨13,11,true,(125677/1000000)⟩, ⟨14,2,false,(53501/62500)⟩, ⟨15,4,false,(53501/62500)⟩, ⟨16,5,false,(10913/12500)⟩, ⟨17,12,true,(124437/1000000)⟩, ⟨18,1,true,(124437/1000000)⟩, ⟨19,1,false,(32367/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((63561/500000),(565429/1000000)), ((62339/500000),(32367/62500)), ((9291/20000),(53501/62500)), ((424869/1000000),(771579/1000000)), ((9291/20000),(53501/62500)), ((23343/55000),(10913/12500)), ((525509/1000000),(428249/500000)), ((25201/125000),(38001/62500)), ((251731/1000000),(181949/250000)), ((584703/1000000),(220/251)), ((786693/1000000),1), ((31791/250000),(492579/1000000)), ((62339/500000),(57899/125000)), ((611627/1000000),1)]
def cutGroup3 : List Cut := [⟨19,3,true,(424869/1000000)⟩, ⟨20,0,false,(565429/1000000)⟩, ⟨21,8,false,(181949/250000)⟩, ⟨22,0,true,(63561/500000)⟩, ⟨23,1,true,(62339/500000)⟩, ⟨24,11,false,(492579/1000000)⟩, ⟨25,12,true,(62339/500000)⟩, ⟨26,11,true,(31791/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((63561/500000),(565429/1000000)), ((62339/500000),(32367/62500)), ((9291/20000),(778169/1000000)), ((424869/1000000),(754573/1000000)), ((503111/1000000),(53501/62500)), ((23343/55000),(218209/250000)), ((525509/1000000),(428249/500000)), ((25201/125000),(38001/62500)), ((251731/1000000),(181949/250000)), ((584703/1000000),(220/251)), ((206693/250000),1), ((31791/250000),(492579/1000000)), ((62339/500000),(228109/500000)), ((308447/500000),1)]
def cutGroup4 : List Cut := [⟨0,4,true,(503111/1000000)⟩, ⟨27,2,false,(213921/250000)⟩, ⟨1,2,false,(778169/1000000)⟩, ⟨1,10,true,(206693/250000)⟩, ⟨2,3,false,(754573/1000000)⟩, ⟨2,12,false,(228109/500000)⟩, ⟨28,5,false,(218209/250000)⟩, ⟨28,13,true,(308447/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((63561/500000),(565429/1000000)), ((62339/500000),(32367/62500)), ((9291/20000),(778169/1000000)), ((424869/1000000),(754573/1000000)), ((503111/1000000),(53501/62500)), ((424869/1000000),(218209/250000)), ((283019/500000),(212943/250000)), ((13759/62500),(596411/1000000)), ((140223/500000),(360627/500000)), ((59083/100000),(220/251)), ((206693/250000),1), ((31791/250000),(492579/1000000)), ((62339/500000),(228109/500000)), ((308447/500000),1)]
def cutGroup5 : List Cut := [⟨3,6,false,(212943/250000)⟩, ⟨4,7,false,(596411/1000000)⟩, ⟨6,7,true,(13759/62500)⟩, ⟨7,6,true,(283019/500000)⟩, ⟨8,9,true,(59083/100000)⟩, ⟨10,8,true,(140223/500000)⟩, ⟨29,8,false,(360627/500000)⟩, ⟨30,5,true,(424869/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((17789/125000),(565429/1000000)), ((130001/1000000),(253503/500000)), ((503111/1000000),(778169/1000000)), ((424869/1000000),(754573/1000000)), ((503111/1000000),(778169/1000000)), ((424869/1000000),(107211/125000)), ((283019/500000),(212943/250000)), ((13759/62500),(596411/1000000)), ((140223/500000),(360627/500000)), ((59083/100000),(220/251)), ((206693/250000),1), ((17789/125000),(492579/1000000)), ((130001/1000000),(228109/500000)), ((308447/500000),1)]
def cutGroup6 : List Cut := [⟨11,2,true,(503111/1000000)⟩, ⟨11,4,false,(778169/1000000)⟩, ⟨12,0,true,(17789/125000)⟩, ⟨13,11,true,(17789/125000)⟩, ⟨16,5,false,(107211/125000)⟩, ⟨17,12,true,(130001/1000000)⟩, ⟨18,1,true,(130001/1000000)⟩, ⟨19,1,false,(253503/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((143481/1000000),(104391/200000)), ((65107/500000),(253503/500000)), ((503111/1000000),(778169/1000000)), ((213793/500000),(754573/1000000)), ((503111/1000000),(778169/1000000)), ((424869/1000000),(107211/125000)), ((283019/500000),(212943/250000)), ((13759/62500),(596411/1000000)), ((140223/500000),(168619/250000)), ((59083/100000),(220/251)), ((206693/250000),1), ((17789/125000),(46651/100000)), ((130001/1000000),(51681/125000)), ((308447/500000),1)]
def cutGroup7 : List Cut := [⟨19,3,true,(213793/500000)⟩, ⟨20,0,false,(104391/200000)⟩, ⟨21,8,false,(168619/250000)⟩, ⟨31,12,false,(51681/125000)⟩, ⟨22,0,true,(143481/1000000)⟩, ⟨23,1,true,(65107/500000)⟩, ⟨24,11,false,(475573/1000000)⟩, ⟨32,11,false,(46651/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((143481/1000000),(104391/200000)), ((65107/500000),(253503/500000)), ((503111/1000000),(377437/500000)), ((213793/500000),(370093/500000)), ((25719/50000),(778169/1000000)), ((424869/1000000),(107059/125000)), ((283019/500000),(212943/250000)), ((13759/62500),(596411/1000000)), ((140223/500000),(168619/250000)), ((59083/100000),(220/251)), ((862047/1000000),1), ((17941/125000),(46651/100000)), ((65107/500000),(394003/1000000)), ((308447/500000),1)]
def cutGroup8 : List Cut := [⟨25,12,true,(65107/500000)⟩, ⟨26,11,true,(17941/125000)⟩, ⟨0,4,true,(25719/50000)⟩, ⟨0,12,false,(394003/1000000)⟩, ⟨1,2,false,(377437/500000)⟩, ⟨1,10,true,(862047/1000000)⟩, ⟨2,3,false,(370093/500000)⟩, ⟨28,5,false,(107059/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((143481/1000000),(104391/200000)), ((65107/500000),(253503/500000)), ((503111/1000000),(377437/500000)), ((213793/500000),(370093/500000)), ((25719/50000),(778169/1000000)), ((424869/1000000),(107059/125000)), ((598813/1000000),(211033/250000)), ((239843/1000000),(581061/1000000)), ((150407/500000),(168619/250000)), ((307119/500000),(220/251)), ((862047/1000000),1), ((17941/125000),(46651/100000)), ((65107/500000),(394003/1000000)), ((640619/1000000),1)]
def cutGroup9 : List Cut := [⟨28,13,true,(640619/1000000)⟩, ⟨3,6,false,(211033/250000)⟩, ⟨4,7,false,(581061/1000000)⟩, ⟨6,7,true,(236507/1000000)⟩, ⟨33,7,true,(239843/1000000)⟩, ⟨7,6,true,(598813/1000000)⟩, ⟨8,9,true,(307119/500000)⟩, ⟨10,8,true,(150407/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((1861/12500),(104391/200000)), ((65107/500000),(253503/500000)), ((25719/50000),(377437/500000)), ((213793/500000),(370093/500000)), ((25719/50000),(377437/500000)), ((213793/500000),(10639/12500)), ((598813/1000000),(211033/250000)), ((239843/1000000),(581061/1000000)), ((150407/500000),(651679/1000000)), ((307119/500000),(220/251)), ((862047/1000000),1), ((1861/12500),(46651/100000)), ((132433/1000000),(394003/1000000)), ((640619/1000000),1)]
def cutGroup10 : List Cut := [⟨29,8,false,(651679/1000000)⟩, ⟨30,5,true,(213793/500000)⟩, ⟨11,2,true,(25719/50000)⟩, ⟨11,4,false,(377437/500000)⟩, ⟨12,0,true,(1861/12500)⟩, ⟨13,11,true,(1861/12500)⟩, ⟨16,5,false,(10639/12500)⟩, ⟨17,12,true,(132433/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨18,1,true,(132433/1000000)⟩, ⟨19,1,false,(31089/62500)⟩, ⟨19,3,true,(85757/200000)⟩, ⟨20,0,false,(507203/1000000)⟩, ⟨31,12,false,(196687/500000)⟩, ⟨34,5,true,(85757/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP hEQS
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
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (8,9,6) true, Bracket.fact (3,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (7,2,9) false, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-101896637399/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-103815213271/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((44795128457/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-12709354579/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-104510224747/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-14855399919/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-162777746797/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1079672029/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-89907383941/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-9500237639/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (3,5,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (308932805463/500000000000)⟩, ⟨158, false, (78250800697/100000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨139, false, (239947289/400000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨135, false, (377437/500000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨125, false, (179136211/250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10639/12500)⟩, ⟨59, false, (6622149799/12500000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨15, false, (1656570993/3125000000)⟩, ⟨48, false, (295653/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨29, false, (120483259/250000000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨349, true, (156019075247/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨345, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (1079672029/7812500000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (362635028947/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨245, true, (3120151143/10000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (158462095429/500000000000)⟩, ⟨38, true, (1604269467/12500000000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨34, true, (2928575339/10000000000)⟩, ⟨27, true, (53206972167/500000000000)⟩, ⟨26, true, (101197782419/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (308932805463/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((308932805463/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (78250800697/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((78250800697/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (443641262821/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((443641262821/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (114243/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((114243/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (66380209497/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((66380209497/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (239947289/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((239947289/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (622441/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((622441/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (24281/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((24281/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (377437/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((377437/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (24281/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((24281/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (622441/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((622441/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10133784133/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10133784133/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (179136211/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((179136211/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,8,9) true (10639/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((10639/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (6622149799/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((6622149799/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (10639/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((10639/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (1656570993/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((1656570993/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (295653/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((295653/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (24313566733/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((24313566733/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (377437/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((377437/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (120483259/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((120483259/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (501813903931/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((501813903931/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (12560068247/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((12560068247/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (38943395987/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((38943395987/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (25719/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-25719/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (156019075247/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-156019075247/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (85757/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-85757/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (1079672029/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1079672029/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (362635028947/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-362635028947/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (85757/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-85757/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (3120151143/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-3120151143/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (158462095429/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-158462095429/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (1604269467/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-1604269467/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (25719/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-25719/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (2928575339/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-2928575339/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (53206972167/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-53206972167/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (101197782419/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-101197782419/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,8,9⟩
def clause : Clause := [[(-1,[45, 89]), (-1,[48, 59]), (1,[49, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,5,8,9⟩
def clause : Clause := [[(1,[45, 489]), (-1,[48, 459]), (-1,[49, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,2,3,6,9⟩
def clause : Clause := [[(-1,[235, 569]), (1,[256, 359]), (-1,[259, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨6,4,5,8,9⟩
def clause : Clause := [[(-1,[456, 689]), (-1,[468, 569]), (1,[469, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (-1,[569, 234]), (1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (1,[69, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 2 4 6 8
def clause : Clause := [[(-1,[246, 358]), (-1,[468, 235]), (1,[268, 345]), (-1,[248, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(1,[267, 358]), (-1,[678, 235]), (-1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (-1,[57, 249]), (1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 8 9 3 4 5 6
def clause : Clause := [[(-1,[345, 689]), (1,[456, 389]), (-1,[356, 489]), (-1,[346, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (5,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,2,4,1,7⟩
def clause : Clause := [[(-1,[24, 17]), (-1,[12, 47]), (1,[27, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(-1,[356, 389]), (1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,2,4,1,7⟩
def clause : Clause := [[(-1,[249, 179]), (-1,[129, 479]), (1,[279, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 5 4 6 8 9
def clause : Clause := [[(-1,[468, 359]), (-1,[689, 345]), (-1,[489, 356]), (1,[469, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 8 0 5 7 9
def clause : Clause := [[(-1,[57, 689]), (-1,[579, 68]), (1,[79, 568]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 2 3 5 6
def clause : Clause := [[(-1,[235, 678]), (-1,[356, 278]), (1,[256, 378]), (-1,[236, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (5,4,8,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C95

namespace C96
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C96

namespace C97
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (-1,[127, 479]), (1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,2,3,4,7⟩
def clause : Clause := [[(-1,[238, 478]), (1,[248, 378]), (-1,[278, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 5 2 4 7 9
def clause : Clause := [[(-1,[247, 59]), (-1,[479, 25]), (1,[279, 45]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 5 1 2 4 7 9
def clause : Clause := [[(-1,[247, 159]), (-1,[479, 125]), (1,[279, 145]), (-1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def terms : SignedPoly := earSupportTerms (1,3,4,7,9) true (552049/250000)
def clause : Clause := [(terms.index facts).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(1,[568]), (-1,[589]), (1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 6 0 2 5 8
def clause : Clause := [[(-1,[25, 368]), (1,[258, 36]), (-1,[58, 236]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 6 0 2 5 1
def clause : Clause := [[(1,[25, 146]), (-1,[125, 46]), (-1,[15, 246]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,6,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C95.terms (by simpa [C95.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C96.terms (by simpa [C96.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C97.terms (by
      have h := p.upper_area.2
      norm_num [C97.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 1 3 4 7 9 true (327/500) (66/125) (38/125) (552049/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,3,4) true (327/500) (85757/200000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,3,4) true (85757/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 3 4 false
              [(-1,[2, 3]), (1,[2, 5]), (-1,[5])] ((-85757/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,7,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 75, 60], ⟨24, true, (287197/1000000)⟩⟩, ⟨.polynomial 1, [82, 73, 58], ⟨25, true, (292413/1000000)⟩⟩, ⟨.polynomial 1, [26, 74, 59], ⟨27, false, (110501/250000)⟩⟩, ⟨.polynomial 2, [19, 75, 33], ⟨78, false, (4157/6250)⟩⟩, ⟨.polynomial 3, [61, 58, 38], ⟨125, true, (162099/500000)⟩⟩, ⟨.polynomial 4, [12, 49, 46], ⟨568, false, (14981/50000)⟩⟩, ⟨.polynomial 5, [90, 77, 4, 83, 27], ⟨28, true, (27043/200000)⟩⟩, ⟨.polynomial 6, [90, 78, 0, 80, 31], ⟨18, true, (122797/1000000)⟩⟩]
def state0 : List Endpoint := [⟨18, true, (122797/1000000)⟩, ⟨28, true, (27043/200000)⟩, ⟨568, false, (14981/50000)⟩, ⟨125, true, (162099/500000)⟩, ⟨78, false, (4157/6250)⟩, ⟨27, false, (110501/250000)⟩, ⟨25, true, (292413/1000000)⟩, ⟨24, true, (287197/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [84, 74, 82, 78, 24], ⟨49, true, (67187/500000)⟩⟩, ⟨.polynomial 8, [93, 52, 88, 73, 29], ⟨235, true, (75867/500000)⟩⟩, ⟨.polynomial 9, [90, 54, 89, 59, 19], ⟨36, true, (4831/31250)⟩⟩, ⟨.polynomial 10, [61, 55, 60, 56, 20], ⟨136, true, (180623/1000000)⟩⟩, ⟨.polynomial 11, [88, 72, 87, 74, 37], ⟨456, true, (5867/62500)⟩⟩, ⟨.polynomial 12, [87, 51, 4, 52, 32], ⟨489, true, (32731/250000)⟩⟩, ⟨.polynomial 13, [93, 71, 86, 4, 38], ⟨357, true, (98643/1000000)⟩⟩, ⟨.polynomial 14, [91, 72, 87, 77, 39], ⟨457, true, (46569/500000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (46569/500000)⟩, ⟨357, true, (98643/1000000)⟩, ⟨489, true, (32731/250000)⟩, ⟨456, true, (5867/62500)⟩, ⟨136, true, (180623/1000000)⟩, ⟨36, true, (4831/31250)⟩, ⟨235, true, (75867/500000)⟩, ⟨49, true, (67187/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [88, 72, 87, 73, 40], ⟨578, true, (144089/1000000)⟩⟩, ⟨.polynomial 16, [96, 50, 90, 59, 25], ⟨59, true, (97743/1000000)⟩⟩, ⟨.polynomial 17, [89, 56, 0, 57, 37], ⟨589, true, (293791/1000000)⟩⟩, ⟨.polynomial 18, [92, 0, 90, 52, 20], ⟨59, true, (117397/1000000)⟩⟩, ⟨.polynomial 19, [10, 51, 75, 64, 26], ⟨256, true, (54849/500000)⟩⟩, ⟨.polynomial 20, [72, 54, 66, 59, 24], ⟨359, true, (37083/125000)⟩⟩, ⟨.polynomial 21, [100, 55, 91, 67, 27], ⟨15, true, (23541/250000)⟩⟩, ⟨.polynomial 21, [101, 56, 92, 68, 40], ⟨139, true, (106557/1000000)⟩⟩]
def state2 : List Endpoint := [⟨139, true, (106557/1000000)⟩, ⟨15, true, (23541/250000)⟩, ⟨359, true, (37083/125000)⟩, ⟨256, true, (54849/500000)⟩, ⟨59, true, (117397/1000000)⟩, ⟨589, true, (293791/1000000)⟩, ⟨59, true, (97743/1000000)⟩, ⟨578, true, (144089/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [11, 50, 61, 55, 18], ⟨469, true, (14467/125000)⟩⟩, ⟨.polynomial 23, [96, 52, 93, 8, 21], ⟨568, true, (23437/200000)⟩⟩, ⟨.polynomial 24, [97, 52, 94, 7, 20], ⟨89, true, (306603/1000000)⟩⟩, ⟨.polynomial 25, [7, 13, 0, 65, 27], ⟨49, true, (40831/250000)⟩⟩, ⟨.polynomial 26, [72, 86, 59, 93, 6, 88, 41], ⟨369, true, (63233/500000)⟩⟩, ⟨.polynomial 27, [13, 82, 58, 90, 64, 24, 31], ⟨127, true, (177371/1000000)⟩⟩, ⟨.polynomial 28, [29, 74, 90, 109, 105, 20, 39], ⟨26, true, (91283/500000)⟩⟩, ⟨.polynomial 29, [58, 110, 98, 75, 99, 16, 38], ⟨67, true, (170829/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (170829/1000000)⟩, ⟨26, true, (91283/500000)⟩, ⟨127, true, (177371/1000000)⟩, ⟨369, true, (63233/500000)⟩, ⟨49, true, (40831/250000)⟩, ⟨89, true, (306603/1000000)⟩, ⟨568, true, (23437/200000)⟩, ⟨469, true, (14467/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [100, 10, 58, 111, 5, 76, 39], ⟨69, true, (107019/500000)⟩⟩, ⟨.polynomial 31, [93, 76, 70, 23, 92, 77, 42], ⟨268, true, (100299/1000000)⟩⟩, ⟨.polynomial 32, [94, 12, 9, 24, 92, 78, 43], ⟨269, true, (162423/1000000)⟩⟩, ⟨.polynomial 33, [62, 25, 87, 79, 1, 20, 42], ⟨267, true, (51431/500000)⟩⟩, ⟨.polynomial 34, [107, 71, 9, 20, 16, 72, 36], ⟨47, true, (168347/1000000)⟩⟩, ⟨.polynomial 35, [35, 72, 94, 9, 109, 95, 39], ⟨27, true, (85777/500000)⟩⟩, ⟨.polynomial 36, [86, 71, 73, 83, 84, 72, 41], ⟨379, true, (89987/500000)⟩⟩, ⟨.polynomial 37, [118, 66, 24, 107, 111, 80, 33], ⟨37, true, (27393/125000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (27393/125000)⟩, ⟨379, true, (89987/500000)⟩, ⟨27, true, (85777/500000)⟩, ⟨47, true, (168347/1000000)⟩, ⟨267, true, (51431/500000)⟩, ⟨269, true, (162423/1000000)⟩, ⟨268, true, (100299/1000000)⟩, ⟨69, true, (107019/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (27393/125000)⟩, ⟨379, true, (89987/500000)⟩, ⟨27, true, (85777/500000)⟩, ⟨47, true, (168347/1000000)⟩, ⟨267, true, (51431/500000)⟩, ⟨269, true, (162423/1000000)⟩, ⟨268, true, (100299/1000000)⟩, ⟨69, true, (107019/500000)⟩, ⟨67, true, (170829/1000000)⟩, ⟨26, true, (91283/500000)⟩, ⟨127, true, (177371/1000000)⟩, ⟨369, true, (63233/500000)⟩, ⟨568, true, (23437/200000)⟩, ⟨139, true, (106557/1000000)⟩, ⟨15, true, (23541/250000)⟩, ⟨256, true, (54849/500000)⟩, ⟨589, true, (293791/1000000)⟩, ⟨457, true, (46569/500000)⟩, ⟨357, true, (98643/1000000)⟩, ⟨489, true, (32731/250000)⟩, ⟨136, true, (180623/1000000)⟩, ⟨36, true, (4831/31250)⟩, ⟨235, true, (75867/500000)⟩, ⟨18, true, (122797/1000000)⟩, ⟨125, true, (162099/500000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨135, false, (377437/500000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨125, false, (179136211/250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10639/12500)⟩, ⟨59, false, (6622149799/12500000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨48, false, (295653/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨29, false, (120483259/250000000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨245, true, (3120151143/10000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (1604269467/12500000000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 19, 21, 24, 25, 26, 28, 29, 30, 32, 35, 37, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 80, 81, 84, 85, 87, 88, 89, 90, 91, 93, 97, 100, 101, 102, 103, 104, 108, 109, 111, 112, 114, 115, 117, 118, 119, 123, 124] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [84, 51, 14, 1, 83, 52, 32], ⟨79, true, (97279/1000000)⟩⟩, ⟨.polynomial 39, [60, 0, 79, 58, 81, 53, 43], ⟨789, true, (72127/500000)⟩⟩, ⟨.polynomial 40, [75, 53, 26, 59, 74, 54, 30], ⟨279, true, (173393/1000000)⟩⟩, ⟨.polynomial 41, [71, 54, 66, 60, 70, 55, 31], ⟨379, true, (198981/1000000)⟩⟩, ⟨.polynomial 42, [72, 53, 66, 23, 70, 20, 33], ⟨456, true, (98591/1000000)⟩⟩, ⟨.polynomial 43, [14, 86, 76], ⟨24, true, (184283/500000)⟩⟩, ⟨.polynomial 44, [8, 85, 76], ⟨25, true, (178777/500000)⟩⟩, ⟨.polynomial 45, [28, 88, 73], ⟨34, true, (21287/62500)⟩⟩]
def state5 : List Endpoint := [⟨34, true, (21287/62500)⟩, ⟨25, true, (178777/500000)⟩, ⟨24, true, (184283/500000)⟩, ⟨456, true, (98591/1000000)⟩, ⟨379, true, (198981/1000000)⟩, ⟨279, true, (173393/1000000)⟩, ⟨789, true, (72127/500000)⟩, ⟨79, true, (97279/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [11, 87, 25], ⟨45, true, (70897/200000)⟩⟩, ⟨.polynomial 47, [88, 17, 63], ⟨56, true, (356829/1000000)⟩⟩, ⟨.polynomial 48, [18, 86, 60], ⟨78, true, (356829/1000000)⟩⟩, ⟨.polynomial 49, [87, 18, 60], ⟨89, true, (200019/500000)⟩⟩, ⟨.polynomial 50, [82, 22, 68], ⟨125, true, (363371/1000000)⟩⟩, ⟨.polynomial 51, [28, 19, 25], ⟨258, true, (163591/500000)⟩⟩, ⟨.polynomial 52, [84, 11, 66], ⟨259, true, (359393/1000000)⟩⟩, ⟨.polynomial 53, [19, 21, 65], ⟨278, true, (296161/1000000)⟩⟩]
def state6 : List Endpoint := [⟨278, true, (296161/1000000)⟩, ⟨259, true, (359393/1000000)⟩, ⟨258, true, (163591/500000)⟩, ⟨125, true, (363371/1000000)⟩, ⟨89, true, (200019/500000)⟩, ⟨78, true, (356829/1000000)⟩, ⟨56, true, (356829/1000000)⟩, ⟨45, true, (70897/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [22, 21, 65], ⟨289, true, (177861/500000)⟩⟩, ⟨.polynomial 55, [83, 79, 12], ⟨345, true, (284591/1000000)⟩⟩, ⟨.polynomial 56, [36, 14, 70], ⟨359, true, (12207/31250)⟩⟩, ⟨.polynomial 57, [80, 30, 68], ⟨389, true, (156233/500000)⟩⟩, ⟨.polynomial 58, [37, 77, 72], ⟨459, true, (139569/500000)⟩⟩, ⟨.polynomial 59, [15, 62], ⟨28, true, (15553/100000)⟩⟩, ⟨.polynomial 60, [102, 70], ⟨248, true, (21813/200000)⟩⟩, ⟨.polynomial 61, [13, 70], ⟨256, true, (137777/1000000)⟩⟩]
def state7 : List Endpoint := [⟨256, true, (137777/1000000)⟩, ⟨248, true, (21813/200000)⟩, ⟨28, true, (15553/100000)⟩, ⟨459, true, (139569/500000)⟩, ⟨389, true, (156233/500000)⟩, ⟨359, true, (12207/31250)⟩, ⟨345, true, (284591/1000000)⟩, ⟨289, true, (177861/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [9, 71], ⟨59, true, (138767/1000000)⟩⟩, ⟨.polynomial 63, [18, 59], ⟨29, true, (140001/1000000)⟩⟩, ⟨.polynomial 64, [110, 56], ⟨39, true, (201407/1000000)⟩⟩, ⟨.polynomial 65, [80, 54], ⟨469, true, (79003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [76, 99, 109, 37, 75, 70], ⟨56, false, (577761/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [76, 99, 108, 31, 7, 69], ⟨78, false, (288003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [77, 100, 109, 32, 78, 67], ⟨247, false, (72239/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [78, 101, 110, 33, 5, 65], ⟨279, false, (104339/250000)⟩⟩]
def state8 : List Endpoint := [⟨279, false, (104339/250000)⟩, ⟨247, false, (72239/125000)⟩, ⟨78, false, (288003/500000)⟩, ⟨56, false, (577761/1000000)⟩, ⟨469, true, (79003/500000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨29, true, (140001/1000000)⟩, ⟨59, true, (138767/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [79, 102, 111, 34, 23, 105], ⟨457, true, (987/10000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [80, 103, 112, 35, 111, 19], ⟨578, true, (6049/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [78, 52, 113, 34, 77, 65], ⟨378, false, (213087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 53, 114, 35, 112, 48, 90], ⟨179, true, (9467/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [7, 90, 44, 115, 116, 95, 94], ⟨478, true, (122939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 49, 113, 27, 123, 59, 112], ⟨236, true, (99417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [78, 4, 27, 117, 124, 60, 113], ⟨237, true, (14703/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 89, 115, 47, 117, 5], ⟨568, true, (136467/1000000)⟩⟩]
def state9 : List Endpoint := [⟨568, true, (136467/1000000)⟩, ⟨237, true, (14703/125000)⟩, ⟨236, true, (99417/1000000)⟩, ⟨478, true, (122939/1000000)⟩, ⟨179, true, (9467/100000)⟩, ⟨378, false, (213087/500000)⟩, ⟨578, true, (6049/40000)⟩, ⟨457, true, (987/10000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨568, true, (136467/1000000)⟩, ⟨237, true, (14703/125000)⟩, ⟨236, true, (99417/1000000)⟩, ⟨478, true, (122939/1000000)⟩, ⟨179, true, (9467/100000)⟩, ⟨378, false, (213087/500000)⟩, ⟨578, true, (6049/40000)⟩, ⟨457, true, (987/10000)⟩, ⟨279, false, (104339/250000)⟩, ⟨247, false, (72239/125000)⟩, ⟨78, false, (288003/500000)⟩, ⟨469, true, (79003/500000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨29, true, (140001/1000000)⟩, ⟨59, true, (138767/1000000)⟩, ⟨256, true, (137777/1000000)⟩, ⟨248, true, (21813/200000)⟩, ⟨459, true, (139569/500000)⟩, ⟨389, true, (156233/500000)⟩, ⟨359, true, (12207/31250)⟩, ⟨345, true, (284591/1000000)⟩, ⟨289, true, (177861/500000)⟩, ⟨278, true, (296161/1000000)⟩, ⟨259, true, (359393/1000000)⟩, ⟨125, true, (363371/1000000)⟩, ⟨89, true, (200019/500000)⟩, ⟨56, true, (356829/1000000)⟩, ⟨45, true, (70897/200000)⟩, ⟨34, true, (21287/62500)⟩, ⟨25, true, (178777/500000)⟩, ⟨24, true, (184283/500000)⟩, ⟨789, true, (72127/500000)⟩, ⟨47, true, (168347/1000000)⟩, ⟨267, true, (51431/500000)⟩, ⟨268, true, (100299/1000000)⟩, ⟨69, true, (107019/500000)⟩, ⟨127, true, (177371/1000000)⟩, ⟨15, true, (23541/250000)⟩, ⟨136, true, (180623/1000000)⟩, ⟨18, true, (122797/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨125, false, (179136211/250000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (10639/12500)⟩, ⟨59, false, (6622149799/12500000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨48, false, (295653/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨29, false, (120483259/250000000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (1604269467/12500000000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 38, 43, 44, 46, 47, 50, 54, 60, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [52, 63, 35, 84, 27, 70, 17], ⟨456, true, (14191/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,7, false⟩, [53, 64, 36, 85, 33, 4, 69], ⟨467, true, (54381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [11, 0, 35, 82, 85, 76, 73], ⟨368, true, (122931/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [53, 70, 39, 82, 5, 75, 41], ⟨367, true, (21041/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [51, 3, 76, 80, 97, 34, 33], ⟨26, true, (196437/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [51, 5, 2, 77, 6, 84, 27], ⟨267, true, (69413/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [52, 6, 3, 78, 88, 29, 27], ⟨269, true, (52687/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [53, 7, 4, 79, 26, 25], ⟨369, true, (158723/1000000)⟩⟩]
def state10 : List Endpoint := [⟨369, true, (158723/1000000)⟩, ⟨269, true, (52687/250000)⟩, ⟨267, true, (69413/500000)⟩, ⟨26, true, (196437/1000000)⟩, ⟨367, true, (21041/200000)⟩, ⟨368, true, (122931/1000000)⟩, ⟨467, true, (54381/500000)⟩, ⟨456, true, (14191/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [54, 8, 5, 80, 54], ⟨568, false, (269689/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [55, 9, 6, 81, 54, 50], ⟨569, false, (463999/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [54, 73, 2, 7, 30, 80, 27], ⟨456, true, (154313/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [55, 74, 3, 8, 86, 14, 79], ⟨467, true, (126217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [54, 76, 80, 19, 42, 41, 25], ⟨27, true, (2919/12500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [55, 77, 81, 20, 41, 104, 25], ⟨37, true, (4628/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [56, 78, 82, 21, 103, 40, 49], ⟨67, true, (87617/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [57, 79, 83, 22, 103, 101, 40], ⟨78, true, (98231/250000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (98231/250000)⟩, ⟨67, true, (87617/500000)⟩, ⟨37, true, (4628/15625)⟩, ⟨27, true, (2919/12500)⟩, ⟨467, true, (126217/1000000)⟩, ⟨456, true, (154313/1000000)⟩, ⟨569, false, (463999/1000000)⟩, ⟨568, false, (269689/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [58, 80, 84, 23, 97, 40, 94], ⟨127, true, (220067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [59, 81, 85, 24, 86, 17, 80], ⟨678, true, (102111/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [59, 49, 82, 24, 55, 57, 103], ⟨17, true, (24439/250000)⟩⟩, ⟨.polynomial 0, [14, 108, 99], ⟨24, true, (382437/1000000)⟩⟩, ⟨.polynomial 1, [7, 107, 99], ⟨25, true, (1311/3125)⟩⟩, ⟨.polynomial 66, [108, 6, 86], ⟨56, true, (180617/500000)⟩⟩, ⟨.polynomial 67, [102, 37, 11], ⟨245, true, (38509/100000)⟩⟩, ⟨.polynomial 68, [103, 17, 11], ⟨247, true, (358043/1000000)⟩⟩]
def state12 : List Endpoint := [⟨247, true, (358043/1000000)⟩, ⟨245, true, (38509/100000)⟩, ⟨56, true, (180617/500000)⟩, ⟨25, true, (1311/3125)⟩, ⟨24, true, (382437/1000000)⟩, ⟨17, true, (24439/250000)⟩, ⟨678, true, (102111/1000000)⟩, ⟨127, true, (220067/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [104, 17, 35], ⟨249, true, (230877/500000)⟩⟩, ⟨.polynomial 3, [104, 8, 92], ⟨125, true, (406067/1000000)⟩⟩, ⟨.polynomial 70, [41, 60, 26], ⟨258, true, (374543/1000000)⟩⟩, ⟨.polynomial 71, [21, 61, 9], ⟨278, true, (85309/250000)⟩⟩, ⟨.polynomial 72, [104, 100, 17], ⟨345, true, (340313/1000000)⟩⟩, ⟨.polynomial 73, [105, 25, 17], ⟨347, true, (162211/500000)⟩⟩, ⟨.polynomial 4, [102, 27, 30], ⟨358, true, (176199/500000)⟩⟩, ⟨.polynomial 74, [27, 28, 13], ⟨378, true, (330247/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (330247/1000000)⟩, ⟨358, true, (176199/500000)⟩, ⟨347, true, (162211/500000)⟩, ⟨345, true, (340313/1000000)⟩, ⟨278, true, (85309/250000)⟩, ⟨258, true, (374543/1000000)⟩, ⟨125, true, (406067/1000000)⟩, ⟨249, true, (230877/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨378, true, (330247/1000000)⟩, ⟨358, true, (176199/500000)⟩, ⟨347, true, (162211/500000)⟩, ⟨345, true, (340313/1000000)⟩, ⟨278, true, (85309/250000)⟩, ⟨258, true, (374543/1000000)⟩, ⟨125, true, (406067/1000000)⟩, ⟨249, true, (230877/500000)⟩, ⟨247, true, (358043/1000000)⟩, ⟨245, true, (38509/100000)⟩, ⟨56, true, (180617/500000)⟩, ⟨25, true, (1311/3125)⟩, ⟨24, true, (382437/1000000)⟩, ⟨17, true, (24439/250000)⟩, ⟨678, true, (102111/1000000)⟩, ⟨78, true, (98231/250000)⟩, ⟨37, true, (4628/15625)⟩, ⟨27, true, (2919/12500)⟩, ⟨467, true, (126217/1000000)⟩, ⟨456, true, (154313/1000000)⟩, ⟨569, false, (463999/1000000)⟩, ⟨568, false, (269689/1000000)⟩, ⟨369, true, (158723/1000000)⟩, ⟨267, true, (69413/500000)⟩, ⟨368, true, (122931/1000000)⟩, ⟨236, true, (99417/1000000)⟩, ⟨478, true, (122939/1000000)⟩, ⟨179, true, (9467/100000)⟩, ⟨378, false, (213087/500000)⟩, ⟨578, true, (6049/40000)⟩, ⟨279, false, (104339/250000)⟩, ⟨247, false, (72239/125000)⟩, ⟨78, false, (288003/500000)⟩, ⟨469, true, (79003/500000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨59, true, (138767/1000000)⟩, ⟨248, true, (21813/200000)⟩, ⟨359, true, (12207/31250)⟩, ⟨89, true, (200019/500000)⟩, ⟨789, true, (72127/500000)⟩, ⟨47, true, (168347/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (6622149799/12500000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨48, false, (295653/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨29, false, (120483259/250000000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (1604269467/12500000000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 26, 29, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 48, 51, 57, 63, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [24, 22, 62], ⟨389, true, (187327/500000)⟩⟩, ⟨.polynomial 76, [30, 64, 40], ⟨589, true, (388479/1000000)⟩⟩, ⟨.polynomial 5, [91, 84, 13, 88, 59], ⟨28, true, (6273/40000)⟩⟩, ⟨.polynomial 77, [15, 16, 91, 43, 44], ⟨14, true, (60001/500000)⟩⟩, ⟨.polynomial 78, [15, 85, 92, 39, 62], ⟨15, true, (53867/500000)⟩⟩, ⟨.polynomial 8, [94, 6, 92, 84, 61], ⟨235, true, (41443/250000)⟩⟩, ⟨.polynomial 79, [95, 6, 22, 85, 62], ⟨237, true, (119807/1000000)⟩⟩, ⟨.polynomial 80, [96, 6, 41, 86, 63], ⟨239, true, (27543/250000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (27543/250000)⟩, ⟨237, true, (119807/1000000)⟩, ⟨235, true, (41443/250000)⟩, ⟨15, true, (53867/500000)⟩, ⟨14, true, (60001/500000)⟩, ⟨28, true, (6273/40000)⟩, ⟨589, true, (388479/1000000)⟩, ⟨389, true, (187327/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [1, 80, 87, 10, 36], ⟨234, true, (96939/1000000)⟩⟩, ⟨.polynomial 82, [79, 8, 46, 33, 56], ⟨369, true, (21329/125000)⟩⟩, ⟨.polynomial 13, [97, 86, 93, 4, 70], ⟨357, true, (50361/500000)⟩⟩, ⟨.polynomial 15, [94, 16, 93, 87, 71], ⟨578, true, (79119/500000)⟩⟩, ⟨.polynomial 83, [52, 88, 95, 20, 53], ⟨457, true, (22151/200000)⟩⟩, ⟨.polynomial 84, [10, 14, 95, 92, 63], ⟨38, true, (147781/1000000)⟩⟩, ⟨.polynomial 85, [98, 12, 52, 83, 67], ⟨489, true, (34211/200000)⟩⟩, ⟨.polynomial 23, [97, 29, 95, 3, 47], ⟨568, true, (4643/31250)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (4643/31250)⟩, ⟨489, true, (34211/200000)⟩, ⟨38, true, (147781/1000000)⟩, ⟨457, true, (22151/200000)⟩, ⟨578, true, (79119/500000)⟩, ⟨357, true, (50361/500000)⟩, ⟨369, true, (21329/125000)⟩, ⟨234, true, (96939/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [97, 14, 54, 81, 68], ⟨189, true, (138421/1000000)⟩⟩, ⟨.polynomial 87, [24, 44, 92, 84, 47], ⟨149, true, (15683/125000)⟩⟩, ⟨.polynomial 88, [105, 95, 88, 30, 28, 9, 69], ⟨36, true, (1373/8000)⟩⟩, ⟨.polynomial 28, [31, 89, 96, 106, 104, 13, 67], ⟨26, true, (101747/500000)⟩⟩, ⟨.polynomial 29, [34, 107, 35, 90, 100, 9, 67], ⟨67, true, (40539/200000)⟩⟩, ⟨.polynomial 30, [101, 58, 83, 108, 59, 91, 68], ⟨69, true, (9997/40000)⟩⟩, ⟨.polynomial 31, [99, 23, 90, 16, 58, 92, 70], ⟨268, true, (3003/25000)⟩⟩, ⟨.polynomial 32, [100, 60, 56, 17, 30, 93, 71], ⟨269, true, (108587/500000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (108587/500000)⟩, ⟨268, true, (3003/25000)⟩, ⟨69, true, (9997/40000)⟩, ⟨67, true, (40539/200000)⟩, ⟨26, true, (101747/500000)⟩, ⟨36, true, (1373/8000)⟩, ⟨149, true, (15683/125000)⟩, ⟨189, true, (138421/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 89, [51, 27, 91, 95, 6, 13, 70], ⟨147, true, (37229/250000)⟩⟩, ⟨.polynomial 90, [93, 62, 87, 28, 10, 95, 72], ⟨469, true, (86369/500000)⟩⟩, ⟨.polynomial 34, [108, 93, 64, 13, 61, 52, 68], ⟨47, true, (203779/1000000)⟩⟩, ⟨.polynomial 91, [110, 89, 90, 107, 62, 41, 48], ⟨79, true, (116681/1000000)⟩⟩, ⟨.polynomial 92, [22, 42, 98, 32, 53, 16, 56], ⟨256, true, (151097/1000000)⟩⟩, ⟨.polynomial 39, [98, 1, 111, 96, 113, 92, 84], ⟨789, true, (14687/100000)⟩⟩, ⟨.polynomial 40, [39, 57, 36, 97, 108, 93, 74], ⟨279, true, (39949/200000)⟩⟩, ⟨.polynomial 41, [34, 58, 102, 98, 105, 94, 75], ⟨379, true, (209959/1000000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (209959/1000000)⟩, ⟨279, true, (39949/200000)⟩, ⟨789, true, (14687/100000)⟩, ⟨256, true, (151097/1000000)⟩, ⟨79, true, (116681/1000000)⟩, ⟨47, true, (203779/1000000)⟩, ⟨469, true, (86369/500000)⟩, ⟨147, true, (37229/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨379, true, (209959/1000000)⟩, ⟨279, true, (39949/200000)⟩, ⟨789, true, (14687/100000)⟩, ⟨256, true, (151097/1000000)⟩, ⟨47, true, (203779/1000000)⟩, ⟨469, true, (86369/500000)⟩, ⟨147, true, (37229/250000)⟩, ⟨269, true, (108587/500000)⟩, ⟨268, true, (3003/25000)⟩, ⟨69, true, (9997/40000)⟩, ⟨67, true, (40539/200000)⟩, ⟨26, true, (101747/500000)⟩, ⟨36, true, (1373/8000)⟩, ⟨189, true, (138421/1000000)⟩, ⟨568, true, (4643/31250)⟩, ⟨38, true, (147781/1000000)⟩, ⟨457, true, (22151/200000)⟩, ⟨357, true, (50361/500000)⟩, ⟨369, true, (21329/125000)⟩, ⟨234, true, (96939/1000000)⟩, ⟨239, true, (27543/250000)⟩, ⟨235, true, (41443/250000)⟩, ⟨15, true, (53867/500000)⟩, ⟨14, true, (60001/500000)⟩, ⟨378, true, (330247/1000000)⟩, ⟨347, true, (162211/500000)⟩, ⟨345, true, (340313/1000000)⟩, ⟨125, true, (406067/1000000)⟩, ⟨247, true, (358043/1000000)⟩, ⟨25, true, (1311/3125)⟩, ⟨678, true, (102111/1000000)⟩, ⟨37, true, (4628/15625)⟩, ⟨27, true, (2919/12500)⟩, ⟨467, true, (126217/1000000)⟩, ⟨456, true, (154313/1000000)⟩, ⟨569, false, (463999/1000000)⟩, ⟨267, true, (69413/500000)⟩, ⟨368, true, (122931/1000000)⟩, ⟨478, true, (122939/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (6622149799/12500000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨48, false, (295653/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨29, false, (120483259/250000000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 28, 32, 34, 35, 38, 40, 43, 46, 48, 49, 50, 51, 52, 55, 56, 58, 63, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [11, 85, 77], ⟨24, true, (194747/500000)⟩⟩, ⟨.polynomial 45, [13, 86, 74], ⟨34, true, (2861/8000)⟩⟩, ⟨.polynomial 46, [6, 85, 18], ⟨45, true, (203767/500000)⟩⟩, ⟨.polynomial 47, [86, 13, 67], ⟨56, true, (77739/200000)⟩⟩, ⟨.polynomial 48, [14, 84, 34], ⟨78, true, (198903/500000)⟩⟩, ⟨.polynomial 49, [85, 14, 67], ⟨89, true, (17437/40000)⟩⟩, ⟨.polynomial 93, [83, 9, 40], ⟨245, true, (39841/100000)⟩⟩, ⟨.polynomial 51, [10, 15, 21], ⟨258, true, (419793/1000000)⟩⟩]
def state18 : List Endpoint := [⟨258, true, (419793/1000000)⟩, ⟨245, true, (39841/100000)⟩, ⟨89, true, (17437/40000)⟩, ⟨78, true, (198903/500000)⟩, ⟨56, true, (77739/200000)⟩, ⟨45, true, (203767/500000)⟩, ⟨34, true, (2861/8000)⟩, ⟨24, true, (194747/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 52, [84, 9, 71], ⟨259, true, (77149/200000)⟩⟩, ⟨.polynomial 54, [17, 16, 71], ⟨289, true, (215147/500000)⟩⟩, ⟨.polynomial 56, [27, 10, 73], ⟨359, true, (403681/1000000)⟩⟩, ⟨.polynomial 57, [48, 29, 73], ⟨389, true, (386563/1000000)⟩⟩, ⟨.polynomial 58, [28, 79, 75], ⟨459, true, (59351/200000)⟩⟩, ⟨.polynomial 59, [12, 67], ⟨28, true, (164361/1000000)⟩⟩, ⟨.polynomial 62, [5, 74], ⟨59, true, (74471/500000)⟩⟩, ⟨.polynomial 63, [44, 64], ⟨29, true, (20533/125000)⟩⟩]
def state19 : List Endpoint := [⟨29, true, (20533/125000)⟩, ⟨59, true, (74471/500000)⟩, ⟨28, true, (164361/1000000)⟩, ⟨459, true, (59351/200000)⟩, ⟨389, true, (386563/1000000)⟩, ⟨359, true, (403681/1000000)⟩, ⟨289, true, (215147/500000)⟩, ⟨259, true, (77149/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 94, [3, 51], ⟨456, true, (40539/250000)⟩⟩, ⟨.polynomial 95, [36], ⟨123, true, (96939/1000000)⟩⟩, ⟨.polynomial 96, [40], ⟨13, true, (53867/500000)⟩⟩, ⟨.polynomial 97, [45], ⟨135, false, (659687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [80, 96, 103, 52, 6, 73], ⟨78, false, (574699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [81, 97, 104, 53, 5, 70], ⟨279, false, (413763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [82, 98, 105, 54, 3, 4, 2], ⟨137, false, (216997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [83, 99, 106, 55, 20, 16], ⟨457, true, (2387/20000)⟩⟩]
def state20 : List Endpoint := [⟨457, true, (2387/20000)⟩, ⟨137, false, (216997/500000)⟩, ⟨279, false, (413763/1000000)⟩, ⟨78, false, (574699/1000000)⟩, ⟨135, false, (659687/1000000)⟩, ⟨13, true, (53867/500000)⟩, ⟨123, true, (96939/1000000)⟩, ⟨456, true, (40539/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [84, 100, 107, 56, 47, 102, 68], ⟨147, false, (160383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [85, 101, 108, 57, 107, 17], ⟨578, true, (164939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [83, 43, 109, 57, 82, 73], ⟨378, false, (106527/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 41, 107, 23, 115, 48, 106], ⟨236, true, (100951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [81, 2, 23, 111, 116, 49, 107], ⟨237, true, (31753/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 3, 24, 112, 110, 94, 42], ⟨179, true, (97963/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [9, 60, 110, 40, 112, 4], ⟨568, true, (149999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [70, 64, 67, 108, 82, 107], ⟨256, false, (4133/10000)⟩⟩]
def state21 : List Endpoint := [⟨256, false, (4133/10000)⟩, ⟨568, true, (149999/1000000)⟩, ⟨179, true, (97963/1000000)⟩, ⟨237, true, (31753/250000)⟩, ⟨236, true, (100951/1000000)⟩, ⟨378, false, (106527/250000)⟩, ⟨578, true, (164939/1000000)⟩, ⟨147, false, (160383/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [71, 65, 68, 109, 111, 104, 56], ⟨368, true, (65589/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [82, 96, 34, 109, 5, 103, 51], ⟨367, true, (105787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [82, 17, 104, 107, 122, 33, 63], ⟨26, true, (26539/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [83, 18, 105, 108, 6, 63, 111], ⟨267, true, (77557/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [83, 5, 3, 106, 56, 27, 26], ⟨269, true, (61479/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [84, 6, 4, 107, 26, 25], ⟨369, true, (91537/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [85, 7, 5, 108, 84, 80], ⟨569, false, (453429/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [84, 101, 1, 6, 65, 108, 26], ⟨456, true, (83957/500000)⟩⟩]
def state22 : List Endpoint := [⟨456, true, (83957/500000)⟩, ⟨569, false, (453429/1000000)⟩, ⟨369, true, (91537/500000)⟩, ⟨269, true, (61479/250000)⟩, ⟨267, true, (77557/500000)⟩, ⟨26, true, (26539/125000)⟩, ⟨367, true, (105787/1000000)⟩, ⟨368, true, (65589/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨456, true, (83957/500000)⟩, ⟨569, false, (453429/1000000)⟩, ⟨369, true, (91537/500000)⟩, ⟨269, true, (61479/250000)⟩, ⟨267, true, (77557/500000)⟩, ⟨26, true, (26539/125000)⟩, ⟨367, true, (105787/1000000)⟩, ⟨368, true, (65589/500000)⟩, ⟨256, false, (4133/10000)⟩, ⟨568, true, (149999/1000000)⟩, ⟨179, true, (97963/1000000)⟩, ⟨236, true, (100951/1000000)⟩, ⟨378, false, (106527/250000)⟩, ⟨578, true, (164939/1000000)⟩, ⟨147, false, (160383/500000)⟩, ⟨457, true, (2387/20000)⟩, ⟨137, false, (216997/500000)⟩, ⟨279, false, (413763/1000000)⟩, ⟨78, false, (574699/1000000)⟩, ⟨135, false, (659687/1000000)⟩, ⟨13, true, (53867/500000)⟩, ⟨29, true, (20533/125000)⟩, ⟨59, true, (74471/500000)⟩, ⟨359, true, (403681/1000000)⟩, ⟨259, true, (77149/200000)⟩, ⟨89, true, (17437/40000)⟩, ⟨56, true, (77739/200000)⟩, ⟨34, true, (2861/8000)⟩, ⟨24, true, (194747/500000)⟩, ⟨789, true, (14687/100000)⟩, ⟨47, true, (203779/1000000)⟩, ⟨469, true, (86369/500000)⟩, ⟨147, true, (37229/250000)⟩, ⟨268, true, (3003/25000)⟩, ⟨38, true, (147781/1000000)⟩, ⟨15, true, (53867/500000)⟩, ⟨14, true, (60001/500000)⟩, ⟨347, true, (162211/500000)⟩, ⟨125, true, (406067/1000000)⟩, ⟨25, true, (1311/3125)⟩, ⟨478, true, (122939/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (6622149799/12500000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨29, false, (120483259/250000000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 29, 31, 34, 36, 38, 39, 42, 44, 45, 46, 48, 55, 62, 63, 65, 67, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [47, 63, 2, 7, 37, 40, 68], ⟨467, true, (133679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [46, 65, 69, 16, 29, 40, 22], ⟨27, true, (264987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [47, 66, 70, 17, 29, 89, 44], ⟨37, true, (149881/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [48, 67, 71, 18, 39, 38, 85], ⟨17, true, (101749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [49, 68, 72, 19, 89, 87, 29], ⟨78, true, (102053/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [50, 69, 73, 20, 84, 43, 81], ⟨127, true, (114509/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [51, 70, 74, 21, 75, 15, 69], ⟨678, true, (26237/250000)⟩⟩, ⟨.polynomial 0, [12, 93, 85], ⟨24, true, (49789/125000)⟩⟩]
def state23 : List Endpoint := [⟨24, true, (49789/125000)⟩, ⟨678, true, (26237/250000)⟩, ⟨127, true, (114509/500000)⟩, ⟨78, true, (102053/250000)⟩, ⟨17, true, (101749/1000000)⟩, ⟨37, true, (149881/500000)⟩, ⟨27, true, (264987/1000000)⟩, ⟨467, true, (133679/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 1, [6, 92, 85], ⟨25, true, (450987/1000000)⟩⟩, ⟨.polynomial 68, [87, 13, 8], ⟨247, true, (381793/1000000)⟩⟩, ⟨.polynomial 69, [88, 13, 41], ⟨249, true, (255827/500000)⟩⟩, ⟨.polynomial 3, [88, 5, 78], ⟨125, true, (207509/500000)⟩⟩, ⟨.polynomial 71, [16, 45, 5], ⟨278, true, (190091/500000)⟩⟩, ⟨.polynomial 72, [87, 84, 13], ⟨345, true, (176957/500000)⟩⟩, ⟨.polynomial 73, [88, 20, 13], ⟨347, true, (166233/500000)⟩⟩, ⟨.polynomial 98, [89, 17, 46], ⟨349, true, (112203/250000)⟩⟩]
def state24 : List Endpoint := [⟨349, true, (112203/250000)⟩, ⟨347, true, (166233/500000)⟩, ⟨345, true, (176957/500000)⟩, ⟨278, true, (190091/500000)⟩, ⟨125, true, (207509/500000)⟩, ⟨249, true, (255827/500000)⟩, ⟨247, true, (381793/1000000)⟩, ⟨25, true, (450987/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 4, [87, 23, 25], ⟨358, true, (374177/1000000)⟩⟩, ⟨.polynomial 74, [23, 24, 10], ⟨378, true, (341913/1000000)⟩⟩, ⟨.polynomial 75, [25, 20, 81], ⟨389, true, (101813/250000)⟩⟩, ⟨.polynomial 76, [32, 83, 48], ⟨589, true, (404809/1000000)⟩⟩, ⟨.polynomial 5, [109, 103, 11, 54, 78], ⟨28, true, (173789/1000000)⟩⟩, ⟨.polynomial 78, [12, 103, 109, 43, 80], ⟨15, true, (11577/100000)⟩⟩, ⟨.polynomial 8, [111, 5, 109, 102, 79], ⟨235, true, (169937/1000000)⟩⟩, ⟨.polynomial 80, [112, 4, 65, 103, 80], ⟨239, true, (58203/500000)⟩⟩]
def state25 : List Endpoint := [⟨239, true, (58203/500000)⟩, ⟨235, true, (169937/1000000)⟩, ⟨15, true, (11577/100000)⟩, ⟨28, true, (173789/1000000)⟩, ⟨589, true, (404809/1000000)⟩, ⟨389, true, (101813/250000)⟩, ⟨378, true, (341913/1000000)⟩, ⟨358, true, (374177/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 99, [1, 97, 104, 10, 73], ⟨234, true, (100321/1000000)⟩⟩, ⟨.polynomial 82, [96, 6, 48, 32, 74], ⟨369, true, (46759/250000)⟩⟩, ⟨.polynomial 13, [113, 103, 110, 3, 87], ⟨357, true, (101339/1000000)⟩⟩, ⟨.polynomial 100, [47, 59, 23, 102, 43], ⟨14, true, (68747/500000)⟩⟩, ⟨.polynomial 83, [58, 105, 112, 18, 71], ⟨457, true, (123207/1000000)⟩⟩, ⟨.polynomial 101, [113, 16, 24, 106, 72], ⟨578, true, (82941/500000)⟩⟩, ⟨.polynomial 102, [47, 44, 24, 98, 20], ⟨179, false, (912/3125)⟩⟩, ⟨.polynomial 85, [116, 11, 56, 101, 86], ⟨489, true, (18033/100000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (18033/100000)⟩, ⟨179, false, (912/3125)⟩, ⟨578, true, (82941/500000)⟩, ⟨457, true, (123207/1000000)⟩, ⟨14, true, (68747/500000)⟩, ⟨357, true, (101339/1000000)⟩, ⟨369, true, (46759/250000)⟩, ⟨234, true, (100321/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 23, [115, 25, 113, 2, 50], ⟨568, true, (153577/1000000)⟩⟩, ⟨.polynomial 103, [113, 73, 20, 106, 45], ⟨248, true, (6863/62500)⟩⟩, ⟨.polynomial 104, [55, 100, 116, 58, 88], ⟨129, true, (12069/125000)⟩⟩, ⟨.polynomial 87, [24, 45, 0, 103, 52], ⟨149, true, (142841/1000000)⟩⟩, ⟨.polynomial 105, [53, 92, 104, 27, 25, 120, 26], ⟨59, false, (513291/1000000)⟩⟩, ⟨.polynomial 88, [124, 115, 108, 29, 63, 12, 90], ⟨36, true, (22441/125000)⟩⟩, ⟨.polynomial 29, [31, 125, 33, 109, 119, 11, 87], ⟨67, true, (104373/500000)⟩⟩, ⟨.polynomial 30, [120, 62, 102, 126, 64, 110, 88], ⟨69, true, (129649/500000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (129649/500000)⟩, ⟨67, true, (104373/500000)⟩, ⟨36, true, (22441/125000)⟩, ⟨59, false, (513291/1000000)⟩, ⟨149, true, (142841/1000000)⟩, ⟨129, true, (12069/125000)⟩, ⟨248, true, (6863/62500)⟩, ⟨568, true, (153577/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨69, true, (129649/500000)⟩, ⟨67, true, (104373/500000)⟩, ⟨36, true, (22441/125000)⟩, ⟨59, false, (513291/1000000)⟩, ⟨149, true, (142841/1000000)⟩, ⟨129, true, (12069/125000)⟩, ⟨248, true, (6863/62500)⟩, ⟨568, true, (153577/1000000)⟩, ⟨489, true, (18033/100000)⟩, ⟨179, false, (912/3125)⟩, ⟨578, true, (82941/500000)⟩, ⟨457, true, (123207/1000000)⟩, ⟨14, true, (68747/500000)⟩, ⟨357, true, (101339/1000000)⟩, ⟨369, true, (46759/250000)⟩, ⟨234, true, (100321/1000000)⟩, ⟨239, true, (58203/500000)⟩, ⟨235, true, (169937/1000000)⟩, ⟨15, true, (11577/100000)⟩, ⟨28, true, (173789/1000000)⟩, ⟨378, true, (341913/1000000)⟩, ⟨358, true, (374177/1000000)⟩, ⟨349, true, (112203/250000)⟩, ⟨347, true, (166233/500000)⟩, ⟨345, true, (176957/500000)⟩, ⟨278, true, (190091/500000)⟩, ⟨125, true, (207509/500000)⟩, ⟨249, true, (255827/500000)⟩, ⟨247, true, (381793/1000000)⟩, ⟨25, true, (450987/1000000)⟩, ⟨24, true, (49789/125000)⟩, ⟨678, true, (26237/250000)⟩, ⟨78, true, (102053/250000)⟩, ⟨37, true, (149881/500000)⟩, ⟨27, true, (264987/1000000)⟩, ⟨467, true, (133679/1000000)⟩, ⟨456, true, (83957/500000)⟩, ⟨569, false, (453429/1000000)⟩, ⟨269, true, (61479/250000)⟩, ⟨267, true, (77557/500000)⟩, ⟨368, true, (65589/500000)⟩, ⟨256, false, (4133/10000)⟩, ⟨179, true, (97963/1000000)⟩, ⟨236, true, (100951/1000000)⟩, ⟨378, false, (106527/250000)⟩, ⟨135, false, (659687/1000000)⟩, ⟨13, true, (53867/500000)⟩, ⟨59, true, (74471/500000)⟩, ⟨359, true, (403681/1000000)⟩, ⟨89, true, (17437/40000)⟩, ⟨56, true, (77739/200000)⟩, ⟨478, true, (122939/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 43, 44, 47, 48, 50, 51, 52, 59, 60, 62, 63, 65, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [86, 21, 78, 17, 6, 80, 61], ⟨268, true, (125231/1000000)⟩⟩, ⟨.polynomial 89, [43, 25, 78, 82, 5, 14, 60], ⟨147, true, (155811/1000000)⟩⟩, ⟨.polynomial 90, [80, 50, 74, 26, 10, 82, 62], ⟨469, true, (179619/1000000)⟩⟩, ⟨.polynomial 34, [94, 80, 52, 14, 50, 54, 58], ⟨47, true, (221021/1000000)⟩⟩, ⟨.polynomial 106, [32, 79, 81, 30, 31, 80, 61], ⟨279, true, (26629/125000)⟩⟩, ⟨.polynomial 36, [28, 80, 82, 86, 27, 81, 62], ⟨379, true, (210947/1000000)⟩⟩, ⟨.polynomial 107, [103, 13, 94, 56, 25, 86, 47], ⟨38, true, (80563/500000)⟩⟩, ⟨.polynomial 92, [24, 38, 87, 32, 50, 17, 51], ⟨256, true, (16413/100000)⟩⟩]
def state28 : List Endpoint := [⟨256, true, (16413/100000)⟩, ⟨38, true, (80563/500000)⟩, ⟨379, true, (210947/1000000)⟩, ⟨279, true, (26629/125000)⟩, ⟨47, true, (221021/1000000)⟩, ⟨469, true, (179619/1000000)⟩, ⟨147, true, (155811/1000000)⟩, ⟨268, true, (125231/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [103, 50, 26, 2, 54, 81, 53], ⟨79, true, (8037/62500)⟩⟩, ⟨.polynomial 39, [88, 0, 100, 86, 102, 82, 75], ⟨789, true, (5939/40000)⟩⟩, ⟨.polynomial 41, [34, 52, 91, 87, 94, 83, 67], ⟨379, true, (214253/1000000)⟩⟩, ⟨.polynomial 45, [13, 105, 94], ⟨34, true, (45691/125000)⟩⟩, ⟨.polynomial 46, [8, 104, 23], ⟨45, true, (109307/250000)⟩⟩, ⟨.polynomial 47, [105, 14, 87], ⟨56, true, (197373/500000)⟩⟩, ⟨.polynomial 49, [103, 14, 86], ⟨89, true, (222649/500000)⟩⟩, ⟨.polynomial 93, [101, 7, 51], ⟨245, true, (106261/250000)⟩⟩]
def state29 : List Endpoint := [⟨245, true, (106261/250000)⟩, ⟨89, true, (222649/500000)⟩, ⟨56, true, (197373/500000)⟩, ⟨45, true, (109307/250000)⟩, ⟨34, true, (45691/125000)⟩, ⟨379, true, (214253/1000000)⟩, ⟨789, true, (5939/40000)⟩, ⟨79, true, (8037/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [8, 15, 23], ⟨258, true, (221469/500000)⟩⟩, ⟨.polynomial 52, [102, 12, 90], ⟨259, true, (49879/125000)⟩⟩, ⟨.polynomial 54, [17, 56, 90], ⟨289, true, (464147/1000000)⟩⟩, ⟨.polynomial 56, [32, 8, 92], ⟨359, true, (25537/62500)⟩⟩, ⟨.polynomial 57, [60, 34, 92], ⟨389, true, (205607/500000)⟩⟩, ⟨.polynomial 58, [32, 98, 94], ⟨459, true, (309207/1000000)⟩⟩, ⟨.polynomial 62, [4, 92], ⟨59, true, (19259/125000)⟩⟩, ⟨.polynomial 63, [52, 85], ⟨29, true, (35317/200000)⟩⟩]
def state30 : List Endpoint := [⟨29, true, (35317/200000)⟩, ⟨59, true, (19259/125000)⟩, ⟨459, true, (309207/1000000)⟩, ⟨389, true, (205607/500000)⟩, ⟨359, true, (25537/62500)⟩, ⟨289, true, (464147/1000000)⟩, ⟨259, true, (49879/125000)⟩, ⟨258, true, (221469/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 94, [2, 61], ⟨456, true, (34431/200000)⟩⟩, ⟨.polynomial 95, [40], ⟨123, true, (100321/1000000)⟩⟩, ⟨.polynomial 96, [44], ⟨13, true, (11577/100000)⟩⟩, ⟨.polynomial 97, [51], ⟨135, false, (323043/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [98, 113, 120, 62, 47, 93], ⟨78, false, (286651/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [99, 114, 121, 63, 5, 91], ⟨279, false, (411939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [100, 115, 122, 64, 3, 4, 2], ⟨137, false, (42273/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [101, 116, 123, 65, 18, 15], ⟨457, true, (31923/250000)⟩⟩]
def state31 : List Endpoint := [⟨457, true, (31923/250000)⟩, ⟨137, false, (42273/100000)⟩, ⟨279, false, (411939/1000000)⟩, ⟨78, false, (286651/500000)⟩, ⟨135, false, (323043/500000)⟩, ⟨13, true, (11577/100000)⟩, ⟨123, true, (100321/1000000)⟩, ⟨456, true, (34431/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [102, 117, 124, 66, 44, 119, 89], ⟨147, false, (9943/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [103, 118, 125, 67, 126, 39, 112], ⟨478, true, (123033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [104, 119, 126, 68, 125, 17], ⟨578, true, (168367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [103, 48, 127, 68, 102, 95], ⟨378, false, (85221/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [102, 4, 128, 32, 126, 40, 111], ⟨179, true, (99717/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [102, 44, 126, 23, 134, 54, 125], ⟨236, true, (50703/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [103, 3, 70, 130, 135, 55, 126], ⟨237, true, (1299/10000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [10, 70, 128, 40, 130, 4], ⟨568, true, (30871/200000)⟩⟩]
def state32 : List Endpoint := [⟨568, true, (30871/200000)⟩, ⟨237, true, (1299/10000)⟩, ⟨236, true, (50703/500000)⟩, ⟨179, true, (99717/1000000)⟩, ⟨378, false, (85221/200000)⟩, ⟨578, true, (168367/1000000)⟩, ⟨478, true, (123033/1000000)⟩, ⟨147, false, (9943/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨568, true, (30871/200000)⟩, ⟨237, true, (1299/10000)⟩, ⟨236, true, (50703/500000)⟩, ⟨179, true, (99717/1000000)⟩, ⟨378, false, (85221/200000)⟩, ⟨578, true, (168367/1000000)⟩, ⟨478, true, (123033/1000000)⟩, ⟨147, false, (9943/31250)⟩, ⟨457, true, (31923/250000)⟩, ⟨137, false, (42273/100000)⟩, ⟨279, false, (411939/1000000)⟩, ⟨78, false, (286651/500000)⟩, ⟨135, false, (323043/500000)⟩, ⟨13, true, (11577/100000)⟩, ⟨456, true, (34431/200000)⟩, ⟨29, true, (35317/200000)⟩, ⟨59, true, (19259/125000)⟩, ⟨459, true, (309207/1000000)⟩, ⟨389, true, (205607/500000)⟩, ⟨359, true, (25537/62500)⟩, ⟨289, true, (464147/1000000)⟩, ⟨259, true, (49879/125000)⟩, ⟨89, true, (222649/500000)⟩, ⟨56, true, (197373/500000)⟩, ⟨34, true, (45691/125000)⟩, ⟨379, true, (214253/1000000)⟩, ⟨789, true, (5939/40000)⟩, ⟨256, true, (16413/100000)⟩, ⟨38, true, (80563/500000)⟩, ⟨279, true, (26629/125000)⟩, ⟨47, true, (221021/1000000)⟩, ⟨469, true, (179619/1000000)⟩, ⟨147, true, (155811/1000000)⟩, ⟨268, true, (125231/1000000)⟩, ⟨59, false, (513291/1000000)⟩, ⟨129, true, (12069/125000)⟩, ⟨179, false, (912/3125)⟩, ⟨14, true, (68747/500000)⟩, ⟨369, true, (46759/250000)⟩, ⟨239, true, (58203/500000)⟩, ⟨15, true, (11577/100000)⟩, ⟨378, true, (341913/1000000)⟩, ⟨347, true, (166233/500000)⟩, ⟨345, true, (176957/500000)⟩, ⟨125, true, (207509/500000)⟩, ⟨247, true, (381793/1000000)⟩, ⟨25, true, (450987/1000000)⟩, ⟨24, true, (49789/125000)⟩, ⟨467, true, (133679/1000000)⟩, ⟨267, true, (77557/500000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 43, 45, 49, 52, 54, 56, 58, 60, 63, 64, 66, 68, 69, 70, 75, 79, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [50, 48, 49, 84, 62, 83], ⟨256, false, (40439/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 49, 50, 85, 87, 81, 42], ⟨368, true, (2079/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [62, 73, 31, 85, 4, 80, 40], ⟨367, true, (54153/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [62, 17, 81, 84, 98, 50, 49], ⟨26, true, (110013/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [63, 18, 82, 85, 5, 49, 87], ⟨267, true, (161387/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [63, 5, 3, 83, 44, 26, 25], ⟨269, true, (130219/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [64, 6, 4, 84, 25, 24], ⟨369, true, (190701/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [65, 7, 5, 85, 65], ⟨568, false, (64891/250000)⟩⟩]
def state33 : List Endpoint := [⟨568, false, (64891/250000)⟩, ⟨369, true, (190701/1000000)⟩, ⟨269, true, (130219/500000)⟩, ⟨267, true, (161387/1000000)⟩, ⟨26, true, (110013/500000)⟩, ⟨367, true, (54153/500000)⟩, ⟨368, true, (2079/15625)⟩, ⟨256, false, (40439/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [66, 8, 6, 86, 65, 61], ⟨569, false, (451021/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,5, false⟩, [65, 79, 2, 7, 52, 86, 26], ⟨456, true, (43223/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [66, 80, 3, 8, 52, 16, 85], ⟨467, true, (135177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [65, 82, 86, 19, 58, 57, 26], ⟨27, true, (280587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [66, 83, 87, 20, 36, 105, 63], ⟨37, true, (301419/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [67, 84, 88, 21, 50, 53, 101], ⟨17, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [68, 85, 89, 22, 105, 103, 36], ⟨78, true, (413861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [69, 86, 90, 23, 100, 59, 50], ⟨127, true, (232957/1000000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (232957/1000000)⟩, ⟨78, true, (413861/1000000)⟩, ⟨17, true, (1071/10000)⟩, ⟨37, true, (301419/1000000)⟩, ⟨27, true, (280587/1000000)⟩, ⟨467, true, (135177/1000000)⟩, ⟨456, true, (43223/250000)⟩, ⟨569, false, (451021/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [70, 87, 91, 24, 92, 16, 86], ⟨678, true, (105861/1000000)⟩⟩, ⟨.polynomial 108, [26, 53], ⟨139, false, (121777/250000)⟩⟩, ⟨.polynomial 0, [14, 110, 102], ⟨24, true, (203013/500000)⟩⟩, ⟨.polynomial 1, [7, 109, 102], ⟨25, true, (466587/1000000)⟩⟩, ⟨.polynomial 109, [50, 110, 28], ⟨45, true, (441713/1000000)⟩⟩, ⟨.polynomial 67, [105, 48, 11], ⟨245, true, (215011/500000)⟩⟩, ⟨.polynomial 68, [106, 17, 11], ⟨247, true, (97391/250000)⟩⟩, ⟨.polynomial 69, [107, 17, 54], ⟨249, true, (533057/1000000)⟩⟩]
def state35 : List Endpoint := [⟨249, true, (533057/1000000)⟩, ⟨247, true, (97391/250000)⟩, ⟨245, true, (215011/500000)⟩, ⟨45, true, (441713/1000000)⟩, ⟨25, true, (466587/1000000)⟩, ⟨24, true, (203013/500000)⟩, ⟨139, false, (121777/250000)⟩, ⟨678, true, (105861/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 3, [107, 8, 98], ⟨125, true, (418957/1000000)⟩⟩, ⟨.polynomial 71, [20, 58, 8], ⟨278, true, (392479/1000000)⟩⟩, ⟨.polynomial 110, [59, 20, 96], ⟨289, true, (478669/1000000)⟩⟩, ⟨.polynomial 72, [108, 105, 17], ⟨345, true, (89723/250000)⟩⟩, ⟨.polynomial 73, [109, 25, 17], ⟨347, true, (336483/1000000)⟩⟩, ⟨.polynomial 4, [107, 27, 29], ⟨358, true, (380411/1000000)⟩⟩, ⟨.polynomial 74, [27, 28, 13], ⟨378, true, (347223/1000000)⟩⟩, ⟨.polynomial 75, [29, 24, 101], ⟨389, true, (416757/1000000)⟩⟩]
def state36 : List Endpoint := [⟨389, true, (416757/1000000)⟩, ⟨378, true, (347223/1000000)⟩, ⟨358, true, (380411/1000000)⟩, ⟨347, true, (336483/1000000)⟩, ⟨345, true, (89723/250000)⟩, ⟨289, true, (478669/1000000)⟩, ⟨278, true, (392479/1000000)⟩, ⟨125, true, (418957/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 76, [37, 103, 58], ⟨589, true, (204921/500000)⟩⟩, ⟨.polynomial 5, [128, 122, 13, 61, 99], ⟨28, true, (46273/250000)⟩⟩, ⟨.polynomial 111, [129, 7, 49, 120, 101], ⟨239, true, (30359/250000)⟩⟩, ⟨.polynomial 8, [130, 5, 128, 121, 100], ⟨235, true, (171129/1000000)⟩⟩, ⟨.polynomial 81, [37, 116, 122, 7, 40], ⟨234, true, (10179/100000)⟩⟩, ⟨.polynomial 82, [115, 5, 56, 35, 95], ⟨369, true, (191763/1000000)⟩⟩, ⟨.polynomial 13, [131, 121, 128, 2, 106], ⟨357, true, (20303/200000)⟩⟩, ⟨.polynomial 14, [18, 122, 129, 17, 107], ⟨457, true, (129093/1000000)⟩⟩]
def state37 : List Endpoint := [⟨457, true, (129093/1000000)⟩, ⟨357, true, (20303/200000)⟩, ⟨369, true, (191763/1000000)⟩, ⟨234, true, (10179/100000)⟩, ⟨235, true, (171129/1000000)⟩, ⟨239, true, (30359/250000)⟩, ⟨28, true, (46273/250000)⟩, ⟨589, true, (204921/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨457, true, (129093/1000000)⟩, ⟨357, true, (20303/200000)⟩, ⟨369, true, (191763/1000000)⟩, ⟨234, true, (10179/100000)⟩, ⟨235, true, (171129/1000000)⟩, ⟨239, true, (30359/250000)⟩, ⟨28, true, (46273/250000)⟩, ⟨589, true, (204921/500000)⟩, ⟨378, true, (347223/1000000)⟩, ⟨358, true, (380411/1000000)⟩, ⟨347, true, (336483/1000000)⟩, ⟨345, true, (89723/250000)⟩, ⟨278, true, (392479/1000000)⟩, ⟨125, true, (418957/1000000)⟩, ⟨249, true, (533057/1000000)⟩, ⟨247, true, (97391/250000)⟩, ⟨25, true, (466587/1000000)⟩, ⟨24, true, (203013/500000)⟩, ⟨139, false, (121777/250000)⟩, ⟨678, true, (105861/1000000)⟩, ⟨127, true, (232957/1000000)⟩, ⟨78, true, (413861/1000000)⟩, ⟨17, true, (1071/10000)⟩, ⟨37, true, (301419/1000000)⟩, ⟨27, true, (280587/1000000)⟩, ⟨467, true, (135177/1000000)⟩, ⟨456, true, (43223/250000)⟩, ⟨569, false, (451021/1000000)⟩, ⟨568, false, (64891/250000)⟩, ⟨269, true, (130219/500000)⟩, ⟨267, true, (161387/1000000)⟩, ⟨368, true, (2079/15625)⟩, ⟨256, false, (40439/100000)⟩, ⟨236, true, (50703/500000)⟩, ⟨179, true, (99717/1000000)⟩, ⟨378, false, (85221/200000)⟩, ⟨478, true, (123033/1000000)⟩, ⟨147, false, (9943/31250)⟩, ⟨137, false, (42273/100000)⟩, ⟨279, false, (411939/1000000)⟩, ⟨78, false, (286651/500000)⟩, ⟨135, false, (323043/500000)⟩, ⟨13, true, (11577/100000)⟩, ⟨29, true, (35317/200000)⟩, ⟨59, true, (19259/125000)⟩, ⟨359, true, (25537/62500)⟩, ⟨259, true, (49879/125000)⟩, ⟨89, true, (222649/500000)⟩, ⟨56, true, (197373/500000)⟩, ⟨379, true, (214253/1000000)⟩, ⟨147, true, (155811/1000000)⟩, ⟨59, false, (513291/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨589, false, (308932805463/500000000000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 38, 39, 42, 43, 44, 46, 47, 49, 50, 51, 52, 53, 55, 56, 59, 61, 62, 63, 65, 72, 74, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 100, [42, 50, 22, 84, 38], ⟨14, true, (18913/125000)⟩⟩, ⟨.polynomial 21, [43, 76, 91, 82, 19], ⟨15, true, (120309/1000000)⟩⟩, ⟨.polynomial 101, [94, 14, 23, 87, 56], ⟨578, true, (84829/500000)⟩⟩, ⟨.polynomial 102, [42, 40, 23, 80, 18], ⟨179, false, (140419/500000)⟩⟩, ⟨.polynomial 85, [97, 11, 51, 83, 69], ⟨489, true, (45751/250000)⟩⟩, ⟨.polynomial 23, [96, 24, 94, 2, 45], ⟨568, true, (155669/1000000)⟩⟩, ⟨.polynomial 103, [94, 42, 18, 88, 41], ⟨248, true, (112513/1000000)⟩⟩, ⟨.polynomial 104, [50, 82, 97, 53, 58], ⟨129, true, (26073/250000)⟩⟩]
def state38 : List Endpoint := [⟨129, true, (26073/250000)⟩, ⟨248, true, (112513/1000000)⟩, ⟨568, true, (155669/1000000)⟩, ⟨489, true, (45751/250000)⟩, ⟨179, false, (140419/500000)⟩, ⟨578, true, (84829/500000)⟩, ⟨15, true, (120309/1000000)⟩, ⟨14, true, (18913/125000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 87, [22, 42, 0, 85, 47], ⟨149, true, (7629/50000)⟩⟩, ⟨.polynomial 105, [48, 75, 86, 25, 23, 101, 24], ⟨59, false, (122747/250000)⟩⟩, ⟨.polynomial 105, [25, 54, 87, 26, 24, 102, 76], ⟨279, true, (221721/1000000)⟩⟩, ⟨.polynomial 29, [30, 106, 32, 91, 100, 12, 71], ⟨67, true, (52707/250000)⟩⟩, ⟨.polynomial 30, [101, 57, 84, 107, 59, 92, 72], ⟨69, true, (131017/500000)⟩⟩, ⟨.polynomial 31, [99, 22, 91, 17, 6, 93, 74], ⟨268, true, (127171/1000000)⟩⟩, ⟨.polynomial 89, [48, 25, 91, 95, 5, 15, 73], ⟨147, true, (79617/500000)⟩⟩, ⟨.polynomial 90, [93, 60, 87, 26, 10, 95, 75], ⟨469, true, (7281/40000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (7281/40000)⟩, ⟨147, true, (79617/500000)⟩, ⟨268, true, (127171/1000000)⟩, ⟨69, true, (131017/500000)⟩, ⟨67, true, (52707/250000)⟩, ⟨279, true, (221721/1000000)⟩, ⟨59, false, (122747/250000)⟩, ⟨149, true, (7629/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 34, [107, 93, 63, 16, 60, 52, 71], ⟨47, true, (228177/1000000)⟩⟩, ⟨.polynomial 107, [114, 11, 105, 65, 23, 97, 49], ⟨38, true, (42287/250000)⟩⟩, ⟨.polynomial 112, [34, 37, 103, 107, 110, 4, 72], ⟨568, true, (158073/1000000)⟩⟩, ⟨.polynomial 92, [23, 38, 99, 31, 52, 16, 54], ⟨256, true, (168551/1000000)⟩⟩, ⟨.polynomial 38, [115, 54, 18, 69, 62, 93, 61], ⟨79, true, (2719/20000)⟩⟩, ⟨.polynomial 39, [100, 0, 112, 98, 114, 94, 87], ⟨789, true, (149467/1000000)⟩⟩, ⟨.polynomial 41, [33, 56, 103, 99, 106, 95, 79], ⟨379, true, (216209/1000000)⟩⟩, ⟨.polynomial 46, [6, 115, 23], ⟨45, true, (45027/100000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (45027/100000)⟩, ⟨379, true, (216209/1000000)⟩, ⟨789, true, (149467/1000000)⟩, ⟨79, true, (2719/20000)⟩, ⟨256, true, (168551/1000000)⟩, ⟨568, true, (158073/1000000)⟩, ⟨38, true, (42287/250000)⟩, ⟨47, true, (228177/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨45, true, (45027/100000)⟩, ⟨379, true, (216209/1000000)⟩, ⟨789, true, (149467/1000000)⟩, ⟨256, true, (168551/1000000)⟩, ⟨568, true, (158073/1000000)⟩, ⟨38, true, (42287/250000)⟩, ⟨47, true, (228177/1000000)⟩, ⟨469, true, (7281/40000)⟩, ⟨147, true, (79617/500000)⟩, ⟨268, true, (127171/1000000)⟩, ⟨69, true, (131017/500000)⟩, ⟨67, true, (52707/250000)⟩, ⟨279, true, (221721/1000000)⟩, ⟨59, false, (122747/250000)⟩, ⟨149, true, (7629/50000)⟩, ⟨129, true, (26073/250000)⟩, ⟨248, true, (112513/1000000)⟩, ⟨179, false, (140419/500000)⟩, ⟨15, true, (120309/1000000)⟩, ⟨14, true, (18913/125000)⟩, ⟨457, true, (129093/1000000)⟩, ⟨357, true, (20303/200000)⟩, ⟨369, true, (191763/1000000)⟩, ⟨234, true, (10179/100000)⟩, ⟨235, true, (171129/1000000)⟩, ⟨239, true, (30359/250000)⟩, ⟨378, true, (347223/1000000)⟩, ⟨347, true, (336483/1000000)⟩, ⟨345, true, (89723/250000)⟩, ⟨125, true, (418957/1000000)⟩, ⟨247, true, (97391/250000)⟩, ⟨25, true, (466587/1000000)⟩, ⟨24, true, (203013/500000)⟩, ⟨78, true, (413861/1000000)⟩, ⟨37, true, (301419/1000000)⟩, ⟨27, true, (280587/1000000)⟩, ⟨467, true, (135177/1000000)⟩, ⟨456, true, (43223/250000)⟩, ⟨569, false, (451021/1000000)⟩, ⟨568, false, (64891/250000)⟩, ⟨269, true, (130219/500000)⟩, ⟨267, true, (161387/1000000)⟩, ⟨368, true, (2079/15625)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 37, 39, 40, 41, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [82, 11, 64], ⟨56, true, (99207/250000)⟩⟩, ⟨.polynomial 49, [80, 11, 63], ⟨89, true, (224017/500000)⟩⟩, ⟨.polynomial 93, [78, 5, 39], ⟨245, true, (434443/1000000)⟩⟩, ⟨.polynomial 51, [6, 12, 7], ⟨258, true, (90759/200000)⟩⟩, ⟨.polynomial 52, [79, 16, 67], ⟨259, true, (407721/1000000)⟩⟩, ⟨.polynomial 54, [14, 45, 67], ⟨289, true, (480609/1000000)⟩⟩, ⟨.polynomial 56, [27, 7, 69], ⟨359, true, (102681/250000)⟩⟩, ⟨.polynomial 57, [49, 29, 69], ⟨389, true, (417819/1000000)⟩⟩]
def state41 : List Endpoint := [⟨389, true, (417819/1000000)⟩, ⟨359, true, (102681/250000)⟩, ⟨289, true, (480609/1000000)⟩, ⟨259, true, (407721/1000000)⟩, ⟨258, true, (90759/200000)⟩, ⟨245, true, (434443/1000000)⟩, ⟨89, true, (224017/500000)⟩, ⟨56, true, (99207/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 58, [28, 75, 71], ⟨459, true, (315093/1000000)⟩⟩, ⟨.polynomial 113, [48, 47, 71], ⟨589, false, (123517/200000)⟩⟩, ⟨.polynomial 62, [5, 70], ⟨59, true, (157427/1000000)⟩⟩, ⟨.polynomial 63, [42, 63], ⟨29, true, (182693/1000000)⟩⟩, ⟨.polynomial 94, [3, 50], ⟨456, true, (88087/500000)⟩⟩, ⟨.polynomial 95, [36], ⟨123, true, (10179/100000)⟩⟩, ⟨.polynomial 96, [32], ⟨13, true, (120309/1000000)⟩⟩, ⟨.polynomial 97, [43], ⟨135, false, (160277/250000)⟩⟩]
def state42 : List Endpoint := [⟨135, false, (160277/250000)⟩, ⟨13, true, (120309/1000000)⟩, ⟨123, true, (10179/100000)⟩, ⟨456, true, (88087/500000)⟩, ⟨29, true, (182693/1000000)⟩, ⟨59, true, (157427/1000000)⟩, ⟨589, false, (123517/200000)⟩, ⟨459, true, (315093/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [76, 91, 98, 51, 4, 68], ⟨279, false, (205517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [77, 92, 99, 52, 2, 3, 1], ⟨137, false, (418337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [78, 93, 100, 53, 18, 15], ⟨457, true, (26203/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [79, 94, 101, 54, 38, 96, 66], ⟨147, false, (31613/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 95, 102, 55, 103, 36, 89], ⟨478, true, (61717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [81, 96, 103, 56, 102, 17], ⟨578, true, (6799/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [80, 43, 104, 56, 79, 72], ⟨378, false, (426103/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 4, 105, 29, 103, 37, 88], ⟨179, true, (10103/100000)⟩⟩]
def state43 : List Endpoint := [⟨179, true, (10103/100000)⟩, ⟨378, false, (426103/1000000)⟩, ⟨578, true, (6799/40000)⟩, ⟨478, true, (61717/500000)⟩, ⟨147, false, (31613/100000)⟩, ⟨457, true, (26203/200000)⟩, ⟨137, false, (418337/1000000)⟩, ⟨279, false, (205517/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 28, 103, 23, 111, 48, 102], ⟨236, true, (3173/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [80, 3, 58, 107, 112, 49, 103], ⟨237, true, (13099/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [69, 62, 67, 102, 80, 101], ⟨256, false, (201301/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [70, 63, 68, 103, 105, 99, 53], ⟨368, true, (13391/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [80, 91, 40, 103, 3, 98, 50], ⟨367, true, (109031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [80, 16, 99, 102, 116, 61, 60], ⟨26, true, (224491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [81, 17, 100, 103, 4, 60, 105], ⟨267, true, (20447/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [81, 35, 3, 101, 56, 26, 25], ⟨269, true, (269163/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (269163/1000000)⟩, ⟨267, true, (20447/125000)⟩, ⟨26, true, (224491/1000000)⟩, ⟨367, true, (109031/1000000)⟩, ⟨368, true, (13391/100000)⟩, ⟨256, false, (201301/500000)⟩, ⟨237, true, (13099/100000)⟩, ⟨236, true, (3173/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [82, 36, 4, 102, 25, 24], ⟨369, true, (24159/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [83, 37, 5, 103, 83], ⟨568, false, (25871/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [84, 38, 6, 104, 83, 24], ⟨569, false, (449873/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [83, 97, 2, 7, 62, 14, 102], ⟨467, true, (135973/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [82, 99, 103, 17, 68, 67, 24], ⟨27, true, (144511/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [83, 100, 104, 18, 56, 55, 117], ⟨17, true, (55473/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [84, 101, 105, 19, 121, 119, 36], ⟨78, true, (207957/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [85, 102, 106, 20, 116, 68, 54], ⟨127, true, (238277/1000000)⟩⟩]
def state45 : List Endpoint := [⟨127, true, (238277/1000000)⟩, ⟨78, true, (207957/500000)⟩, ⟨17, true, (55473/500000)⟩, ⟨27, true, (144511/500000)⟩, ⟨467, true, (135973/1000000)⟩, ⟨569, false, (449873/1000000)⟩, ⟨568, false, (25871/100000)⟩, ⟨369, true, (24159/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨127, true, (238277/1000000)⟩, ⟨78, true, (207957/500000)⟩, ⟨17, true, (55473/500000)⟩, ⟨27, true, (144511/500000)⟩, ⟨467, true, (135973/1000000)⟩, ⟨569, false, (449873/1000000)⟩, ⟨568, false, (25871/100000)⟩, ⟨369, true, (24159/125000)⟩, ⟨269, true, (269163/1000000)⟩, ⟨267, true, (20447/125000)⟩, ⟨26, true, (224491/1000000)⟩, ⟨367, true, (109031/1000000)⟩, ⟨368, true, (13391/100000)⟩, ⟨256, false, (201301/500000)⟩, ⟨237, true, (13099/100000)⟩, ⟨236, true, (3173/31250)⟩, ⟨179, true, (10103/100000)⟩, ⟨378, false, (426103/1000000)⟩, ⟨578, true, (6799/40000)⟩, ⟨478, true, (61717/500000)⟩, ⟨147, false, (31613/100000)⟩, ⟨457, true, (26203/200000)⟩, ⟨137, false, (418337/1000000)⟩, ⟨279, false, (205517/500000)⟩, ⟨135, false, (160277/250000)⟩, ⟨13, true, (120309/1000000)⟩, ⟨456, true, (88087/500000)⟩, ⟨29, true, (182693/1000000)⟩, ⟨59, true, (157427/1000000)⟩, ⟨589, false, (123517/200000)⟩, ⟨359, true, (102681/250000)⟩, ⟨259, true, (407721/1000000)⟩, ⟨258, true, (90759/200000)⟩, ⟨89, true, (224017/500000)⟩, ⟨56, true, (99207/250000)⟩, ⟨379, true, (216209/1000000)⟩, ⟨789, true, (149467/1000000)⟩, ⟨256, true, (168551/1000000)⟩, ⟨568, true, (158073/1000000)⟩, ⟨38, true, (42287/250000)⟩, ⟨47, true, (228177/1000000)⟩, ⟨469, true, (7281/40000)⟩, ⟨147, true, (79617/500000)⟩, ⟨268, true, (127171/1000000)⟩, ⟨59, false, (122747/250000)⟩, ⟨179, false, (140419/500000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 33, 35, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 57, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [49, 66, 70, 21, 71, 38, 65], ⟨678, true, (106641/1000000)⟩⟩, ⟨.polynomial 108, [23, 46], ⟨139, false, (239647/500000)⟩⟩, ⟨.polynomial 0, [12, 89, 81], ⟨24, true, (410491/1000000)⟩⟩, ⟨.polynomial 1, [6, 88, 81], ⟨25, true, (237511/500000)⟩⟩, ⟨.polynomial 109, [44, 89, 25], ⟨45, true, (14131/31250)⟩⟩, ⟨.polynomial 67, [84, 42, 31], ⟨245, true, (17509/40000)⟩⟩, ⟨.polynomial 68, [85, 15, 10], ⟨247, true, (392549/1000000)⟩⟩, ⟨.polynomial 69, [86, 15, 48], ⟨249, true, (136047/250000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (136047/250000)⟩, ⟨247, true, (392549/1000000)⟩, ⟨245, true, (17509/40000)⟩, ⟨45, true, (14131/31250)⟩, ⟨25, true, (237511/500000)⟩, ⟨24, true, (410491/1000000)⟩, ⟨139, false, (239647/500000)⟩, ⟨678, true, (106641/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [86, 8, 77], ⟨125, true, (424277/1000000)⟩⟩, ⟨.polynomial 71, [18, 52, 8], ⟨278, true, (99347/250000)⟩⟩, ⟨.polynomial 110, [53, 18, 75], ⟨289, true, (244667/500000)⟩⟩, ⟨.polynomial 72, [87, 84, 37], ⟨345, true, (181087/500000)⟩⟩, ⟨.polynomial 73, [88, 23, 16], ⟨347, true, (84501/250000)⟩⟩, ⟨.polynomial 4, [86, 25, 51], ⟨358, true, (384983/1000000)⟩⟩, ⟨.polynomial 74, [25, 26, 13], ⟨378, true, (174791/500000)⟩⟩, ⟨.polynomial 75, [27, 22, 80], ⟨389, true, (210091/500000)⟩⟩]
def state47 : List Endpoint := [⟨389, true, (210091/500000)⟩, ⟨378, true, (174791/500000)⟩, ⟨358, true, (384983/1000000)⟩, ⟨347, true, (84501/250000)⟩, ⟨345, true, (181087/500000)⟩, ⟨289, true, (244667/500000)⟩, ⟨278, true, (99347/250000)⟩, ⟨125, true, (424277/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 76, [34, 82, 52], ⟨589, true, (206221/500000)⟩⟩, ⟨.polynomial 5, [107, 101, 13, 56, 78], ⟨28, true, (9597/50000)⟩⟩, ⟨.polynomial 114, [108, 50, 14, 99, 80], ⟨235, true, (34427/200000)⟩⟩, ⟨.polynomial 111, [109, 8, 46, 100, 81], ⟨239, true, (24909/200000)⟩⟩, ⟨.polynomial 81, [34, 95, 101, 7, 37], ⟨234, true, (102361/1000000)⟩⟩, ⟨.polynomial 82, [94, 5, 51, 33, 74], ⟨369, true, (7749/40000)⟩⟩, ⟨.polynomial 13, [110, 100, 107, 3, 85], ⟨357, true, (3177/31250)⟩⟩, ⟨.polynomial 14, [18, 101, 108, 17, 86], ⟨457, true, (65893/500000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (65893/500000)⟩, ⟨357, true, (3177/31250)⟩, ⟨369, true, (7749/40000)⟩, ⟨234, true, (102361/1000000)⟩, ⟨239, true, (24909/200000)⟩, ⟨235, true, (34427/200000)⟩, ⟨28, true, (9597/50000)⟩, ⟨589, true, (206221/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 100, [49, 66, 26, 101, 46], ⟨14, true, (15951/100000)⟩⟩, ⟨.polynomial 21, [50, 93, 108, 99, 23], ⟨15, true, (7697/62500)⟩⟩, ⟨.polynomial 101, [111, 16, 27, 104, 74], ⟨578, true, (171123/1000000)⟩⟩, ⟨.polynomial 102, [50, 47, 27, 97, 20], ⟨179, false, (137283/500000)⟩⟩, ⟨.polynomial 85, [114, 11, 61, 100, 86], ⟨489, true, (36831/200000)⟩⟩, ⟨.polynomial 103, [110, 48, 19, 104, 46], ⟨248, true, (113673/1000000)⟩⟩, ⟨.polynomial 104, [57, 98, 113, 61, 74], ⟨129, true, (13979/125000)⟩⟩, ⟨.polynomial 87, [23, 47, 0, 101, 54], ⟨149, true, (159061/1000000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (159061/1000000)⟩, ⟨129, true, (13979/125000)⟩, ⟨248, true, (113673/1000000)⟩, ⟨489, true, (36831/200000)⟩, ⟨179, false, (137283/500000)⟩, ⟨578, true, (171123/1000000)⟩, ⟨15, true, (7697/62500)⟩, ⟨14, true, (15951/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 105, [55, 91, 102, 28, 24, 117, 25], ⟨59, false, (120257/250000)⟩⟩, ⟨.polynomial 105, [26, 61, 103, 29, 25, 118, 92], ⟨279, true, (226933/1000000)⟩⟩, ⟨.polynomial 29, [33, 122, 35, 107, 116, 11, 87], ⟨67, true, (53019/250000)⟩⟩, ⟨.polynomial 30, [117, 65, 100, 123, 68, 108, 88], ⟨69, true, (131483/500000)⟩⟩, ⟨.polynomial 31, [115, 22, 107, 17, 6, 109, 90], ⟨268, true, (128461/1000000)⟩⟩, ⟨.polynomial 89, [53, 25, 107, 111, 5, 14, 89], ⟨147, true, (161619/1000000)⟩⟩, ⟨.polynomial 90, [109, 68, 103, 26, 9, 111, 91], ⟨469, true, (183283/1000000)⟩⟩, ⟨.polynomial 115, [35, 51, 123, 54, 21, 112, 95], ⟨36, true, (187401/1000000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (187401/1000000)⟩, ⟨469, true, (183283/1000000)⟩, ⟨147, true, (161619/1000000)⟩, ⟨268, true, (128461/1000000)⟩, ⟨69, true, (131483/500000)⟩, ⟨67, true, (53019/250000)⟩, ⟨279, true, (226933/1000000)⟩, ⟨59, false, (120257/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨36, true, (187401/1000000)⟩, ⟨469, true, (183283/1000000)⟩, ⟨147, true, (161619/1000000)⟩, ⟨268, true, (128461/1000000)⟩, ⟨69, true, (131483/500000)⟩, ⟨67, true, (53019/250000)⟩, ⟨279, true, (226933/1000000)⟩, ⟨59, false, (120257/250000)⟩, ⟨149, true, (159061/1000000)⟩, ⟨129, true, (13979/125000)⟩, ⟨248, true, (113673/1000000)⟩, ⟨179, false, (137283/500000)⟩, ⟨578, true, (171123/1000000)⟩, ⟨15, true, (7697/62500)⟩, ⟨14, true, (15951/100000)⟩, ⟨457, true, (65893/500000)⟩, ⟨357, true, (3177/31250)⟩, ⟨369, true, (7749/40000)⟩, ⟨234, true, (102361/1000000)⟩, ⟨239, true, (24909/200000)⟩, ⟨235, true, (34427/200000)⟩, ⟨28, true, (9597/50000)⟩, ⟨378, true, (174791/500000)⟩, ⟨347, true, (84501/250000)⟩, ⟨345, true, (181087/500000)⟩, ⟨278, true, (99347/250000)⟩, ⟨125, true, (424277/1000000)⟩, ⟨247, true, (392549/1000000)⟩, ⟨25, true, (237511/500000)⟩, ⟨24, true, (410491/1000000)⟩, ⟨678, true, (106641/1000000)⟩, ⟨78, true, (207957/500000)⟩, ⟨27, true, (144511/500000)⟩, ⟨467, true, (135973/1000000)⟩, ⟨569, false, (449873/1000000)⟩, ⟨568, false, (25871/100000)⟩, ⟨269, true, (269163/1000000)⟩, ⟨267, true, (20447/125000)⟩, ⟨368, true, (13391/100000)⟩, ⟨256, false, (201301/500000)⟩, ⟨236, true, (3173/31250)⟩, ⟨179, true, (10103/100000)⟩, ⟨378, false, (426103/1000000)⟩, ⟨478, true, (61717/500000)⟩, ⟨135, false, (160277/250000)⟩, ⟨13, true, (120309/1000000)⟩, ⟨456, true, (88087/500000)⟩, ⟨59, true, (157427/1000000)⟩, ⟨589, false, (123517/200000)⟩, ⟨89, true, (224017/500000)⟩, ⟨56, true, (99207/250000)⟩, ⟨379, true, (216209/1000000)⟩, ⟨568, true, (158073/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 27, 28, 30, 31, 33, 36, 37, 39, 41, 43, 44, 45, 46, 48, 49, 52, 53, 55, 56, 57, 59, 64, 65, 66, 68, 69, 73, 74, 75, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 34, [91, 77, 49, 15, 47, 43, 48], ⟨47, true, (28947/125000)⟩⟩, ⟨.polynomial 107, [98, 53, 89, 51, 22, 81, 40], ⟨38, true, (86259/500000)⟩⟩, ⟨.polynomial 112, [30, 32, 87, 91, 94, 5, 57], ⟨568, true, (161203/1000000)⟩⟩, ⟨.polynomial 92, [23, 33, 83, 28, 43, 15, 45], ⟨256, true, (170589/1000000)⟩⟩, ⟨.polynomial 38, [99, 45, 17, 55, 49, 77, 48], ⟨79, true, (140043/1000000)⟩⟩, ⟨.polynomial 39, [84, 0, 96, 82, 98, 78, 71], ⟨789, true, (75009/500000)⟩⟩, ⟨.polynomial 41, [30, 47, 87, 83, 90, 79, 63], ⟨379, true, (108807/500000)⟩⟩, ⟨.polynomial 45, [7, 101, 90], ⟨34, true, (373401/1000000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (373401/1000000)⟩, ⟨379, true, (108807/500000)⟩, ⟨789, true, (75009/500000)⟩, ⟨79, true, (140043/1000000)⟩, ⟨256, true, (170589/1000000)⟩, ⟨568, true, (161203/1000000)⟩, ⟨38, true, (86259/500000)⟩, ⟨47, true, (28947/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 46, [7, 100, 23], ⟨45, true, (228181/500000)⟩⟩, ⟨.polynomial 47, [101, 14, 83], ⟨56, true, (99519/250000)⟩⟩, ⟨.polynomial 49, [99, 14, 82], ⟨89, true, (224483/500000)⟩⟩, ⟨.polynomial 93, [97, 7, 57], ⟨245, true, (439763/1000000)⟩⟩, ⟨.polynomial 51, [8, 15, 9], ⟨258, true, (460253/1000000)⟩⟩, ⟨.polynomial 52, [98, 19, 86], ⟨259, true, (412933/1000000)⟩⟩, ⟨.polynomial 54, [17, 50, 86], ⟨289, true, (7666/15625)⟩⟩, ⟨.polynomial 56, [31, 8, 88], ⟨359, true, (206139/500000)⟩⟩]
def state52 : List Endpoint := [⟨359, true, (206139/500000)⟩, ⟨289, true, (7666/15625)⟩, ⟨259, true, (412933/1000000)⟩, ⟨258, true, (460253/1000000)⟩, ⟨245, true, (439763/1000000)⟩, ⟨89, true, (224483/500000)⟩, ⟨56, true, (99519/250000)⟩, ⟨45, true, (228181/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 57, [54, 33, 88], ⟨389, true, (84127/200000)⟩⟩, ⟨.polynomial 58, [32, 94, 90], ⟨459, true, (158893/500000)⟩⟩, ⟨.polynomial 113, [53, 52, 90], ⟨589, false, (615583/1000000)⟩⟩, ⟨.polynomial 116, [31, 92, 13], ⟨589, true, (414141/1000000)⟩⟩, ⟨.polynomial 62, [6, 90], ⟨59, true, (1993/12500)⟩⟩, ⟨.polynomial 63, [49, 83], ⟨29, true, (46499/250000)⟩⟩, ⟨.polynomial 94, [4, 56], ⟨456, true, (44509/250000)⟩⟩, ⟨.polynomial 95, [41], ⟨123, true, (102361/1000000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (102361/1000000)⟩, ⟨456, true, (44509/250000)⟩, ⟨29, true, (46499/250000)⟩, ⟨59, true, (1993/12500)⟩, ⟨589, true, (414141/1000000)⟩, ⟨589, false, (615583/1000000)⟩, ⟨459, true, (158893/500000)⟩, ⟨389, true, (84127/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 96, [37], ⟨13, true, (7697/62500)⟩⟩, ⟨.polynomial 97, [49], ⟨135, false, (318913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [96, 111, 118, 58, 4, 88], ⟨279, false, (82109/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [97, 112, 119, 59, 2, 3, 1], ⟨137, false, (415521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [98, 113, 120, 60, 19, 16], ⟨457, true, (26541/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [99, 114, 121, 61, 43, 116, 86], ⟨147, false, (62983/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [100, 115, 122, 62, 123, 40, 109], ⟨478, true, (24721/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 2, 123, 30, 121, 39, 106], ⟨179, true, (101903/1000000)⟩⟩]
def state54 : List Endpoint := [⟨179, true, (101903/1000000)⟩, ⟨478, true, (24721/200000)⟩, ⟨147, false, (62983/200000)⟩, ⟨457, true, (26541/200000)⟩, ⟨137, false, (415521/1000000)⟩, ⟨279, false, (82109/200000)⟩, ⟨135, false, (318913/500000)⟩, ⟨13, true, (7697/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨179, true, (101903/1000000)⟩, ⟨478, true, (24721/200000)⟩, ⟨147, false, (62983/200000)⟩, ⟨457, true, (26541/200000)⟩, ⟨137, false, (415521/1000000)⟩, ⟨279, false, (82109/200000)⟩, ⟨135, false, (318913/500000)⟩, ⟨13, true, (7697/62500)⟩, ⟨456, true, (44509/250000)⟩, ⟨29, true, (46499/250000)⟩, ⟨59, true, (1993/12500)⟩, ⟨589, true, (414141/1000000)⟩, ⟨589, false, (615583/1000000)⟩, ⟨389, true, (84127/200000)⟩, ⟨359, true, (206139/500000)⟩, ⟨289, true, (7666/15625)⟩, ⟨259, true, (412933/1000000)⟩, ⟨258, true, (460253/1000000)⟩, ⟨89, true, (224483/500000)⟩, ⟨56, true, (99519/250000)⟩, ⟨34, true, (373401/1000000)⟩, ⟨379, true, (108807/500000)⟩, ⟨256, true, (170589/1000000)⟩, ⟨568, true, (161203/1000000)⟩, ⟨38, true, (86259/500000)⟩, ⟨47, true, (28947/125000)⟩, ⟨469, true, (183283/1000000)⟩, ⟨147, true, (161619/1000000)⟩, ⟨268, true, (128461/1000000)⟩, ⟨279, true, (226933/1000000)⟩, ⟨59, false, (120257/250000)⟩, ⟨129, true, (13979/125000)⟩, ⟨179, false, (137283/500000)⟩, ⟨578, true, (171123/1000000)⟩, ⟨15, true, (7697/62500)⟩, ⟨14, true, (15951/100000)⟩, ⟨369, true, (7749/40000)⟩, ⟨239, true, (24909/200000)⟩, ⟨235, true, (34427/200000)⟩, ⟨378, true, (174791/500000)⟩, ⟨347, true, (84501/250000)⟩, ⟨125, true, (424277/1000000)⟩, ⟨247, true, (392549/1000000)⟩, ⟨25, true, (237511/500000)⟩, ⟨24, true, (410491/1000000)⟩, ⟨78, true, (207957/500000)⟩, ⟨467, true, (135973/1000000)⟩, ⟨267, true, (20447/125000)⟩, ⟨378, false, (426103/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 24, 25, 28, 29, 30, 31, 33, 34, 35, 38, 39, 41, 43, 44, 45, 46, 49, 51, 52, 54, 55, 58, 59, 60, 61, 63, 65, 69, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 23, 85, 19, 93, 38, 84], ⟨236, true, (50823/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [62, 34, 46, 89, 94, 39, 85], ⟨237, true, (13167/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [51, 48, 49, 84, 62, 83], ⟨256, false, (401651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 49, 50, 85, 87, 81, 42], ⟨368, true, (13429/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [62, 73, 33, 85, 3, 80, 40], ⟨367, true, (109341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [62, 13, 81, 84, 98, 49, 48], ⟨26, true, (113481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [63, 14, 82, 85, 4, 48, 87], ⟨267, true, (82271/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [63, 30, 3, 83, 44, 23, 22], ⟨269, true, (343/1250)⟩⟩]
def state55 : List Endpoint := [⟨269, true, (343/1250)⟩, ⟨267, true, (82271/500000)⟩, ⟨26, true, (113481/500000)⟩, ⟨367, true, (109341/1000000)⟩, ⟨368, true, (13429/100000)⟩, ⟨256, false, (401651/1000000)⟩, ⟨237, true, (13167/100000)⟩, ⟨236, true, (50823/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [64, 31, 4, 84, 22, 21], ⟨369, true, (194563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [65, 32, 5, 85, 65], ⟨568, false, (25833/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [66, 33, 6, 86, 65, 22], ⟨569, false, (449003/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [65, 79, 2, 7, 51, 12, 84], ⟨467, true, (27259/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [64, 81, 85, 15, 56, 55, 21], ⟨27, true, (73411/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [65, 82, 86, 16, 33, 104, 63], ⟨37, true, (30307/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [66, 83, 87, 17, 49, 48, 100], ⟨17, true, (113263/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [67, 84, 88, 18, 104, 102, 33], ⟨78, true, (416837/1000000)⟩⟩]
def state56 : List Endpoint := [⟨78, true, (416837/1000000)⟩, ⟨17, true, (113263/1000000)⟩, ⟨37, true, (30307/100000)⟩, ⟨27, true, (73411/250000)⟩, ⟨467, true, (27259/200000)⟩, ⟨569, false, (449003/1000000)⟩, ⟨568, false, (25833/100000)⟩, ⟨369, true, (194563/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [68, 85, 89, 19, 99, 57, 47], ⟨127, true, (243771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [69, 86, 90, 20, 91, 40, 85], ⟨678, true, (107297/1000000)⟩⟩, ⟨.polynomial 108, [22, 50], ⟨139, false, (474523/1000000)⟩⟩, ⟨.polynomial 0, [13, 109, 101], ⟨24, true, (206481/500000)⟩⟩, ⟨.polynomial 1, [7, 108, 101], ⟨25, true, (119911/250000)⟩⟩, ⟨.polynomial 109, [46, 109, 24], ⟨45, true, (457281/1000000)⟩⟩, ⟨.polynomial 67, [104, 44, 30], ⟨245, true, (3533/8000)⟩⟩, ⟨.polynomial 68, [105, 16, 11], ⟨247, true, (393837/1000000)⟩⟩]
def state57 : List Endpoint := [⟨247, true, (393837/1000000)⟩, ⟨245, true, (3533/8000)⟩, ⟨45, true, (457281/1000000)⟩, ⟨25, true, (119911/250000)⟩, ⟨24, true, (206481/500000)⟩, ⟨139, false, (474523/1000000)⟩, ⟨678, true, (107297/1000000)⟩, ⟨127, true, (243771/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [106, 16, 50], ⟨249, true, (550683/1000000)⟩⟩, ⟨.polynomial 3, [106, 8, 97], ⟨125, true, (429771/1000000)⟩⟩, ⟨.polynomial 71, [19, 54, 8], ⟨278, true, (4003/10000)⟩⟩, ⟨.polynomial 110, [55, 19, 95], ⟨289, true, (495861/1000000)⟩⟩, ⟨.polynomial 72, [107, 104, 36], ⟨345, true, (91009/250000)⟩⟩, ⟨.polynomial 73, [108, 24, 17], ⟨347, true, (84659/250000)⟩⟩, ⟨.polynomial 4, [106, 26, 53], ⟨358, true, (388493/1000000)⟩⟩, ⟨.polynomial 74, [26, 27, 13], ⟨378, true, (21933/62500)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (21933/62500)⟩, ⟨358, true, (388493/1000000)⟩, ⟨347, true, (84659/250000)⟩, ⟨345, true, (91009/250000)⟩, ⟨289, true, (495861/1000000)⟩, ⟨278, true, (4003/10000)⟩, ⟨125, true, (429771/1000000)⟩, ⟨249, true, (550683/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 75, [28, 23, 100], ⟨389, true, (421853/1000000)⟩⟩, ⟨.polynomial 5, [126, 120, 12, 57, 97], ⟨28, true, (195117/1000000)⟩⟩, ⟨.polynomial 114, [127, 51, 13, 118, 99], ⟨235, true, (43547/250000)⟩⟩, ⟨.polynomial 111, [128, 7, 44, 119, 100], ⟨239, true, (63183/500000)⟩⟩, ⟨.polynomial 99, [1, 114, 120, 7, 92], ⟨234, true, (51537/500000)⟩⟩, ⟨.polynomial 82, [113, 4, 51, 33, 93], ⟨369, true, (48699/250000)⟩⟩, ⟨.polynomial 13, [129, 119, 126, 3, 104], ⟨357, true, (6373/62500)⟩⟩, ⟨.polynomial 14, [17, 120, 127, 16, 105], ⟨457, true, (133117/1000000)⟩⟩]
def state59 : List Endpoint := [⟨457, true, (133117/1000000)⟩, ⟨357, true, (6373/62500)⟩, ⟨369, true, (48699/250000)⟩, ⟨234, true, (51537/500000)⟩, ⟨239, true, (63183/500000)⟩, ⟨235, true, (43547/250000)⟩, ⟨28, true, (195117/1000000)⟩, ⟨389, true, (421853/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨457, true, (133117/1000000)⟩, ⟨357, true, (6373/62500)⟩, ⟨369, true, (48699/250000)⟩, ⟨234, true, (51537/500000)⟩, ⟨239, true, (63183/500000)⟩, ⟨235, true, (43547/250000)⟩, ⟨28, true, (195117/1000000)⟩, ⟨378, true, (21933/62500)⟩, ⟨358, true, (388493/1000000)⟩, ⟨347, true, (84659/250000)⟩, ⟨345, true, (91009/250000)⟩, ⟨278, true, (4003/10000)⟩, ⟨125, true, (429771/1000000)⟩, ⟨249, true, (550683/1000000)⟩, ⟨247, true, (393837/1000000)⟩, ⟨25, true, (119911/250000)⟩, ⟨24, true, (206481/500000)⟩, ⟨139, false, (474523/1000000)⟩, ⟨678, true, (107297/1000000)⟩, ⟨127, true, (243771/1000000)⟩, ⟨78, true, (416837/1000000)⟩, ⟨17, true, (113263/1000000)⟩, ⟨37, true, (30307/100000)⟩, ⟨27, true, (73411/250000)⟩, ⟨467, true, (27259/200000)⟩, ⟨569, false, (449003/1000000)⟩, ⟨568, false, (25833/100000)⟩, ⟨269, true, (343/1250)⟩, ⟨267, true, (82271/500000)⟩, ⟨368, true, (13429/100000)⟩, ⟨256, false, (401651/1000000)⟩, ⟨236, true, (50823/500000)⟩, ⟨179, true, (101903/1000000)⟩, ⟨478, true, (24721/200000)⟩, ⟨147, false, (62983/200000)⟩, ⟨137, false, (415521/1000000)⟩, ⟨279, false, (82109/200000)⟩, ⟨135, false, (318913/500000)⟩, ⟨13, true, (7697/62500)⟩, ⟨456, true, (44509/250000)⟩, ⟨29, true, (46499/250000)⟩, ⟨59, true, (1993/12500)⟩, ⟨589, true, (414141/1000000)⟩, ⟨589, false, (615583/1000000)⟩, ⟨359, true, (206139/500000)⟩, ⟨259, true, (412933/1000000)⟩, ⟨89, true, (224483/500000)⟩, ⟨56, true, (99519/250000)⟩, ⟨379, true, (108807/500000)⟩, ⟨568, true, (161203/1000000)⟩, ⟨147, true, (161619/1000000)⟩, ⟨59, false, (120257/250000)⟩, ⟨378, false, (426103/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 37, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 58, 59, 61, 63, 67, 70, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 100, [38, 50, 21, 84, 35], ⟨14, true, (164779/1000000)⟩⟩, ⟨.polynomial 21, [39, 76, 91, 82, 18], ⟨15, true, (124947/1000000)⟩⟩, ⟨.polynomial 101, [94, 13, 22, 87, 57], ⟨578, true, (171929/1000000)⟩⟩, ⟨.polynomial 102, [39, 37, 22, 80, 17], ⟨179, false, (33839/125000)⟩⟩, ⟨.polynomial 85, [97, 46, 50, 83, 69], ⟨489, true, (92407/500000)⟩⟩, ⟨.polynomial 103, [93, 38, 16, 87, 57], ⟨248, true, (22869/200000)⟩⟩, ⟨.polynomial 104, [46, 81, 96, 51, 57], ⟨129, true, (57897/500000)⟩⟩, ⟨.polynomial 87, [20, 39, 0, 84, 43], ⟨149, true, (162917/1000000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (162917/1000000)⟩, ⟨129, true, (57897/500000)⟩, ⟨248, true, (22869/200000)⟩, ⟨489, true, (92407/500000)⟩, ⟨179, false, (33839/125000)⟩, ⟨578, true, (171929/1000000)⟩, ⟨15, true, (124947/1000000)⟩, ⟨14, true, (164779/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 105, [44, 74, 85, 23, 21, 100, 22], ⟨59, false, (475973/1000000)⟩⟩, ⟨.polynomial 105, [23, 50, 86, 24, 22, 101, 75], ⟨279, true, (1839/8000)⟩⟩, ⟨.polynomial 29, [28, 105, 30, 90, 99, 11, 70], ⟨67, true, (106503/500000)⟩⟩, ⟨.polynomial 30, [100, 55, 83, 106, 57, 91, 71], ⟨69, true, (131721/500000)⟩⟩, ⟨.polynomial 31, [98, 20, 90, 17, 6, 92, 73], ⟨268, true, (25931/200000)⟩⟩, ⟨.polynomial 89, [45, 23, 90, 94, 5, 14, 72], ⟨147, true, (163141/1000000)⟩⟩, ⟨.polynomial 90, [92, 58, 86, 24, 9, 94, 74], ⟨469, true, (184063/1000000)⟩⟩, ⟨.polynomial 34, [106, 92, 61, 15, 56, 48, 58], ⟨47, true, (58487/250000)⟩⟩]
def state61 : List Endpoint := [⟨47, true, (58487/250000)⟩, ⟨469, true, (184063/1000000)⟩, ⟨147, true, (163141/1000000)⟩, ⟨268, true, (25931/200000)⟩, ⟨69, true, (131721/500000)⟩, ⟨67, true, (106503/500000)⟩, ⟨279, true, (1839/8000)⟩, ⟨59, false, (475973/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 107, [113, 65, 104, 63, 22, 96, 46], ⟨38, true, (43669/250000)⟩⟩, ⟨.polynomial 112, [32, 35, 102, 106, 109, 4, 72], ⟨568, true, (163281/1000000)⟩⟩, ⟨.polynomial 92, [23, 36, 98, 29, 49, 15, 70], ⟨256, true, (172243/1000000)⟩⟩, ⟨.polynomial 38, [114, 51, 17, 67, 57, 92, 56], ⟨79, true, (71383/500000)⟩⟩, ⟨.polynomial 39, [99, 0, 111, 97, 113, 93, 86], ⟨789, true, (30077/200000)⟩⟩, ⟨.polynomial 41, [31, 53, 102, 98, 105, 94, 78], ⟨379, true, (437/2000)⟩⟩, ⟨.polynomial 46, [6, 114, 22], ⟨45, true, (92013/200000)⟩⟩, ⟨.polynomial 47, [115, 12, 97], ⟨56, true, (199503/500000)⟩⟩]
def state62 : List Endpoint := [⟨56, true, (199503/500000)⟩, ⟨45, true, (92013/200000)⟩, ⟨379, true, (437/2000)⟩, ⟨789, true, (30077/200000)⟩, ⟨79, true, (71383/500000)⟩, ⟨256, true, (172243/1000000)⟩, ⟨568, true, (163281/1000000)⟩, ⟨38, true, (43669/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨56, true, (199503/500000)⟩, ⟨45, true, (92013/200000)⟩, ⟨379, true, (437/2000)⟩, ⟨789, true, (30077/200000)⟩, ⟨256, true, (172243/1000000)⟩, ⟨568, true, (163281/1000000)⟩, ⟨38, true, (43669/250000)⟩, ⟨47, true, (58487/250000)⟩, ⟨469, true, (184063/1000000)⟩, ⟨147, true, (163141/1000000)⟩, ⟨268, true, (25931/200000)⟩, ⟨69, true, (131721/500000)⟩, ⟨279, true, (1839/8000)⟩, ⟨59, false, (475973/1000000)⟩, ⟨149, true, (162917/1000000)⟩, ⟨129, true, (57897/500000)⟩, ⟨248, true, (22869/200000)⟩, ⟨179, false, (33839/125000)⟩, ⟨578, true, (171929/1000000)⟩, ⟨15, true, (124947/1000000)⟩, ⟨14, true, (164779/1000000)⟩, ⟨457, true, (133117/1000000)⟩, ⟨357, true, (6373/62500)⟩, ⟨369, true, (48699/250000)⟩, ⟨234, true, (51537/500000)⟩, ⟨239, true, (63183/500000)⟩, ⟨235, true, (43547/250000)⟩, ⟨378, true, (21933/62500)⟩, ⟨347, true, (84659/250000)⟩, ⟨345, true, (91009/250000)⟩, ⟨125, true, (429771/1000000)⟩, ⟨25, true, (119911/250000)⟩, ⟨24, true, (206481/500000)⟩, ⟨678, true, (107297/1000000)⟩, ⟨78, true, (416837/1000000)⟩, ⟨37, true, (30307/100000)⟩, ⟨27, true, (73411/250000)⟩, ⟨467, true, (27259/200000)⟩, ⟨569, false, (449003/1000000)⟩, ⟨568, false, (25833/100000)⟩, ⟨269, true, (343/1250)⟩, ⟨267, true, (82271/500000)⟩, ⟨368, true, (13429/100000)⟩, ⟨137, false, (415521/1000000)⟩, ⟨456, true, (44509/250000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 39, 40, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 59, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 49, [81, 11, 64], ⟨89, true, (224721/500000)⟩⟩, ⟨.polynomial 93, [79, 5, 45], ⟨245, true, (443279/1000000)⟩⟩, ⟨.polynomial 51, [6, 12, 7], ⟨258, true, (465179/1000000)⟩⟩, ⟨.polynomial 52, [80, 15, 68], ⟨259, true, (3327/8000)⟩⟩, ⟨.polynomial 53, [45, 14, 37], ⟨278, true, (200747/500000)⟩⟩, ⟨.polynomial 54, [15, 45, 69], ⟨289, true, (99411/200000)⟩⟩, ⟨.polynomial 56, [28, 8, 71], ⟨359, true, (103367/250000)⟩⟩, ⟨.polynomial 117, [50, 9, 24], ⟨139, false, (467733/1000000)⟩⟩]
def state63 : List Endpoint := [⟨139, false, (467733/1000000)⟩, ⟨359, true, (103367/250000)⟩, ⟨289, true, (99411/200000)⟩, ⟨278, true, (200747/500000)⟩, ⟨259, true, (3327/8000)⟩, ⟨258, true, (465179/1000000)⟩, ⟨245, true, (443279/1000000)⟩, ⟨89, true, (224721/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 57, [50, 31, 72], ⟨389, true, (211043/500000)⟩⟩, ⟨.polynomial 58, [30, 78, 74], ⟨459, true, (319117/1000000)⟩⟩, ⟨.polynomial 113, [49, 48, 74], ⟨589, false, (614333/1000000)⟩⟩, ⟨.polynomial 116, [29, 76, 14], ⟨589, true, (207657/500000)⟩⟩, ⟨.polynomial 62, [8, 74], ⟨59, true, (6423/40000)⟩⟩, ⟨.polynomial 63, [44, 67], ⟨29, true, (93903/500000)⟩⟩, ⟨.polynomial 94, [4, 52], ⟨456, true, (179053/1000000)⟩⟩, ⟨.polynomial 95, [39], ⟨123, true, (51537/500000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (51537/500000)⟩, ⟨456, true, (179053/1000000)⟩, ⟨29, true, (93903/500000)⟩, ⟨59, true, (6423/40000)⟩, ⟨589, true, (207657/500000)⟩, ⟨589, false, (614333/1000000)⟩, ⟨459, true, (319117/1000000)⟩, ⟨389, true, (211043/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 96, [35], ⟨13, true, (124947/1000000)⟩⟩, ⟨.polynomial 97, [46], ⟨135, false, (158991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [80, 95, 102, 54, 4, 72], ⟨279, false, (410277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [81, 96, 103, 55, 2, 3, 1], ⟨137, false, (5173/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [82, 97, 104, 56, 21, 18], ⟨457, true, (66887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [83, 98, 105, 57, 41, 100, 70], ⟨147, false, (62827/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [84, 99, 106, 58, 107, 38, 93], ⟨478, true, (24741/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [83, 45, 107, 58, 82, 75], ⟨378, false, (213051/500000)⟩⟩]
def state65 : List Endpoint := [⟨378, false, (213051/500000)⟩, ⟨478, true, (24741/200000)⟩, ⟨147, false, (62827/200000)⟩, ⟨457, true, (66887/500000)⟩, ⟨137, false, (5173/12500)⟩, ⟨279, false, (410277/1000000)⟩, ⟨135, false, (158991/250000)⟩, ⟨13, true, (124947/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [82, 3, 108, 31, 106, 38, 91], ⟨179, true, (102423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [82, 30, 106, 25, 114, 51, 105], ⟨236, true, (101871/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [83, 44, 60, 110, 115, 52, 106], ⟨237, true, (132761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [72, 64, 68, 105, 83, 104], ⟨256, false, (401267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [73, 65, 69, 106, 108, 102, 55], ⟨368, true, (67253/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [83, 94, 41, 106, 3, 101, 52], ⟨367, true, (54767/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [83, 15, 102, 105, 119, 62, 61], ⟨26, true, (1427/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [84, 16, 103, 106, 15, 110, 61], ⟨126, true, (45603/200000)⟩⟩]
def state66 : List Endpoint := [⟨126, true, (45603/200000)⟩, ⟨26, true, (1427/6250)⟩, ⟨367, true, (54767/500000)⟩, ⟨368, true, (67253/500000)⟩, ⟨256, false, (401267/1000000)⟩, ⟨237, true, (132761/1000000)⟩, ⟨236, true, (101871/1000000)⟩, ⟨179, true, (102423/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [84, 37, 3, 104, 5, 109, 27], ⟨267, true, (165447/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [85, 38, 4, 105, 58, 29, 27], ⟨269, true, (277543/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [86, 39, 5, 106, 27, 25], ⟨369, true, (97677/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [87, 40, 6, 107, 87], ⟨568, false, (129057/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [88, 41, 7, 108, 87, 25], ⟨569, false, (224243/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [87, 101, 2, 8, 65, 14, 106], ⟨467, true, (2729/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [86, 103, 107, 17, 70, 69, 24], ⟨27, true, (148091/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [87, 104, 108, 18, 59, 58, 121], ⟨17, true, (114743/1000000)⟩⟩]
def state67 : List Endpoint := [⟨17, true, (114743/1000000)⟩, ⟨27, true, (148091/500000)⟩, ⟨467, true, (2729/20000)⟩, ⟨569, false, (224243/500000)⟩, ⟨568, false, (129057/500000)⟩, ⟨369, true, (97677/500000)⟩, ⟨269, true, (277543/1000000)⟩, ⟨267, true, (165447/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨17, true, (114743/1000000)⟩, ⟨27, true, (148091/500000)⟩, ⟨467, true, (2729/20000)⟩, ⟨569, false, (224243/500000)⟩, ⟨568, false, (129057/500000)⟩, ⟨369, true, (97677/500000)⟩, ⟨269, true, (277543/1000000)⟩, ⟨267, true, (165447/1000000)⟩, ⟨126, true, (45603/200000)⟩, ⟨26, true, (1427/6250)⟩, ⟨367, true, (54767/500000)⟩, ⟨368, true, (67253/500000)⟩, ⟨256, false, (401267/1000000)⟩, ⟨236, true, (101871/1000000)⟩, ⟨179, true, (102423/1000000)⟩, ⟨378, false, (213051/500000)⟩, ⟨478, true, (24741/200000)⟩, ⟨147, false, (62827/200000)⟩, ⟨457, true, (66887/500000)⟩, ⟨137, false, (5173/12500)⟩, ⟨279, false, (410277/1000000)⟩, ⟨135, false, (158991/250000)⟩, ⟨13, true, (124947/1000000)⟩, ⟨456, true, (179053/1000000)⟩, ⟨29, true, (93903/500000)⟩, ⟨59, true, (6423/40000)⟩, ⟨589, true, (207657/500000)⟩, ⟨589, false, (614333/1000000)⟩, ⟨139, false, (467733/1000000)⟩, ⟨359, true, (103367/250000)⟩, ⟨259, true, (3327/8000)⟩, ⟨258, true, (465179/1000000)⟩, ⟨89, true, (224721/500000)⟩, ⟨56, true, (199503/500000)⟩, ⟨379, true, (437/2000)⟩, ⟨256, true, (172243/1000000)⟩, ⟨568, true, (163281/1000000)⟩, ⟨38, true, (43669/250000)⟩, ⟨47, true, (58487/250000)⟩, ⟨469, true, (184063/1000000)⟩, ⟨147, true, (163141/1000000)⟩, ⟨268, true, (25931/200000)⟩, ⟨59, false, (475973/1000000)⟩, ⟨129, true, (57897/500000)⟩, ⟨125, true, (429771/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85757/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 32, 33, 36, 37, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 53, 55, 70, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [48, 65, 69, 18, 85, 83, 32], ⟨78, true, (41739/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [49, 66, 70, 19, 80, 45, 44], ⟨127, true, (30903/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [50, 67, 71, 20, 72, 38, 66], ⟨678, true, (26933/250000)⟩⟩, ⟨.polynomial 0, [12, 89, 81], ⟨24, true, (5179/12500)⟩⟩, ⟨.polynomial 1, [5, 88, 81], ⟨25, true, (241091/500000)⟩⟩, ⟨.polynomial 109, [43, 89, 23], ⟨45, true, (230361/500000)⟩⟩, ⟨.polynomial 67, [84, 41, 29], ⟨245, true, (55537/125000)⟩⟩, ⟨.polynomial 68, [85, 14, 9], ⟨247, true, (394897/1000000)⟩⟩]
def state68 : List Endpoint := [⟨247, true, (394897/1000000)⟩, ⟨245, true, (55537/125000)⟩, ⟨45, true, (230361/500000)⟩, ⟨25, true, (241091/500000)⟩, ⟨24, true, (5179/12500)⟩, ⟨678, true, (26933/250000)⟩, ⟨127, true, (30903/125000)⟩, ⟨78, true, (41739/100000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 69, [86, 14, 47], ⟨249, true, (277303/500000)⟩⟩, ⟨.polynomial 3, [86, 7, 77], ⟨125, true, (54153/125000)⟩⟩, ⟨.polynomial 71, [17, 51, 7], ⟨278, true, (201417/500000)⟩⟩, ⟨.polynomial 110, [52, 17, 75], ⟨289, true, (250099/500000)⟩⟩, ⟨.polynomial 72, [87, 84, 35], ⟨345, true, (365053/1000000)⟩⟩, ⟨.polynomial 73, [88, 23, 15], ⟨347, true, (42373/125000)⟩⟩, ⟨.polynomial 4, [86, 25, 50], ⟨358, true, (390787/1000000)⟩⟩, ⟨.polynomial 74, [25, 26, 12], ⟨378, true, (87943/250000)⟩⟩]
def state69 : List Endpoint := [⟨378, true, (87943/250000)⟩, ⟨358, true, (390787/1000000)⟩, ⟨347, true, (42373/125000)⟩, ⟨345, true, (365053/1000000)⟩, ⟨289, true, (250099/500000)⟩, ⟨278, true, (201417/500000)⟩, ⟨125, true, (54153/125000)⟩, ⟨249, true, (277303/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 75, [27, 21, 80], ⟨389, true, (21143/50000)⟩⟩, ⟨.polynomial 5, [106, 100, 12, 54, 77], ⟨28, true, (49269/250000)⟩⟩, ⟨.polynomial 114, [107, 49, 13, 98, 79], ⟨235, true, (43893/250000)⟩⟩, ⟨.polynomial 111, [108, 7, 43, 99, 80], ⟨239, true, (63753/500000)⟩⟩, ⟨.polynomial 99, [1, 94, 100, 7, 72], ⟨234, true, (103533/1000000)⟩⟩, ⟨.polynomial 82, [93, 4, 50, 32, 73], ⟨369, true, (97751/500000)⟩⟩, ⟨.polynomial 13, [109, 99, 106, 3, 84], ⟨357, true, (102173/1000000)⟩⟩, ⟨.polynomial 14, [17, 100, 107, 16, 85], ⟨457, true, (67011/500000)⟩⟩]
def state70 : List Endpoint := [⟨457, true, (67011/500000)⟩, ⟨357, true, (102173/1000000)⟩, ⟨369, true, (97751/500000)⟩, ⟨234, true, (103533/1000000)⟩, ⟨239, true, (63753/500000)⟩, ⟨235, true, (43893/250000)⟩, ⟨28, true, (49269/250000)⟩, ⟨389, true, (21143/50000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 100, [46, 64, 24, 100, 43], ⟨14, true, (84071/500000)⟩⟩, ⟨.polynomial 21, [47, 92, 107, 98, 53], ⟨15, true, (63559/500000)⟩⟩, ⟨.polynomial 101, [110, 15, 25, 103, 73], ⟨578, true, (172579/1000000)⟩⟩, ⟨.polynomial 102, [47, 44, 25, 96, 19], ⟨179, false, (67037/250000)⟩⟩, ⟨.polynomial 85, [113, 54, 60, 99, 85], ⟨489, true, (741/4000)⟩⟩, ⟨.polynomial 103, [109, 45, 18, 103, 44], ⟨248, true, (114921/1000000)⟩⟩, ⟨.polynomial 104, [54, 97, 112, 60, 72], ⟨129, true, (1843/15625)⟩⟩, ⟨.polynomial 87, [22, 45, 0, 100, 51], ⟨149, true, (16519/100000)⟩⟩]
def state71 : List Endpoint := [⟨149, true, (16519/100000)⟩, ⟨129, true, (1843/15625)⟩, ⟨248, true, (114921/1000000)⟩, ⟨489, true, (741/4000)⟩, ⟨179, false, (67037/250000)⟩, ⟨578, true, (172579/1000000)⟩, ⟨15, true, (63559/500000)⟩, ⟨14, true, (84071/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 105, [52, 90, 101, 27, 23, 116, 24], ⟨59, false, (236353/500000)⟩⟩, ⟨.polynomial 105, [25, 58, 102, 28, 24, 117, 91], ⟨279, true, (5791/25000)⟩⟩, ⟨.polynomial 29, [31, 121, 33, 106, 115, 11, 86], ⟨67, true, (53403/250000)⟩⟩, ⟨.polynomial 30, [116, 64, 99, 122, 67, 107, 87], ⟨69, true, (263761/1000000)⟩⟩, ⟨.polynomial 31, [114, 21, 106, 17, 6, 108, 89], ⟨268, true, (13047/100000)⟩⟩, ⟨.polynomial 89, [51, 24, 106, 110, 5, 14, 88], ⟨147, true, (164039/1000000)⟩⟩, ⟨.polynomial 90, [108, 67, 102, 25, 9, 110, 90], ⟨469, true, (184569/1000000)⟩⟩, ⟨.polynomial 118, [29, 125, 13, 117, 127, 62, 101], ⟨146, true, (21899/200000)⟩⟩]
def state72 : List Endpoint := [⟨146, true, (21899/200000)⟩, ⟨469, true, (184569/1000000)⟩, ⟨147, true, (164039/1000000)⟩, ⟨268, true, (13047/100000)⟩, ⟨69, true, (263761/1000000)⟩, ⟨67, true, (53403/250000)⟩, ⟨279, true, (5791/25000)⟩, ⟨59, false, (236353/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨146, true, (21899/200000)⟩, ⟨469, true, (184569/1000000)⟩, ⟨147, true, (164039/1000000)⟩, ⟨268, true, (13047/100000)⟩, ⟨69, true, (263761/1000000)⟩, ⟨67, true, (53403/250000)⟩, ⟨279, true, (5791/25000)⟩, ⟨59, false, (236353/500000)⟩, ⟨149, true, (16519/100000)⟩, ⟨129, true, (1843/15625)⟩, ⟨248, true, (114921/1000000)⟩, ⟨179, false, (67037/250000)⟩, ⟨578, true, (172579/1000000)⟩, ⟨15, true, (63559/500000)⟩, ⟨14, true, (84071/500000)⟩, ⟨457, true, (67011/500000)⟩, ⟨357, true, (102173/1000000)⟩, ⟨369, true, (97751/500000)⟩, ⟨234, true, (103533/1000000)⟩, ⟨239, true, (63753/500000)⟩, ⟨235, true, (43893/250000)⟩, ⟨28, true, (49269/250000)⟩, ⟨378, true, (87943/250000)⟩, ⟨347, true, (42373/125000)⟩, ⟨345, true, (365053/1000000)⟩, ⟨278, true, (201417/500000)⟩, ⟨125, true, (54153/125000)⟩, ⟨25, true, (241091/500000)⟩, ⟨24, true, (5179/12500)⟩, ⟨678, true, (26933/250000)⟩, ⟨78, true, (41739/100000)⟩, ⟨27, true, (148091/500000)⟩, ⟨467, true, (2729/20000)⟩, ⟨569, false, (224243/500000)⟩, ⟨568, false, (129057/500000)⟩, ⟨269, true, (277543/1000000)⟩, ⟨267, true, (165447/1000000)⟩, ⟨126, true, (45603/200000)⟩, ⟨368, true, (67253/500000)⟩, ⟨256, false, (401267/1000000)⟩, ⟨236, true, (101871/1000000)⟩, ⟨179, true, (102423/1000000)⟩, ⟨378, false, (213051/500000)⟩, ⟨478, true, (24741/200000)⟩, ⟨137, false, (5173/12500)⟩, ⟨135, false, (158991/250000)⟩, ⟨13, true, (124947/1000000)⟩, ⟨456, true, (179053/1000000)⟩, ⟨59, true, (6423/40000)⟩, ⟨589, false, (614333/1000000)⟩, ⟨89, true, (224721/500000)⟩, ⟨56, true, (199503/500000)⟩, ⟨379, true, (437/2000)⟩, ⟨568, true, (163281/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 30, 35, 36, 37, 39, 41, 42, 43, 44, 46, 47, 48, 51, 52, 53, 54, 55, 56, 59, 61, 62, 63, 65, 67, 72, 73, 74, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 34, [91, 78, 50, 15, 48, 43, 49], ⟨47, true, (58861/250000)⟩⟩, ⟨.polynomial 107, [98, 54, 89, 52, 22, 82, 40], ⟨38, true, (87997/500000)⟩⟩, ⟨.polynomial 112, [29, 31, 88, 91, 94, 5, 58], ⟨568, true, (2571/15625)⟩⟩, ⟨.polynomial 92, [23, 32, 84, 28, 43, 15, 45], ⟨256, true, (173571/1000000)⟩⟩, ⟨.polynomial 38, [99, 45, 17, 56, 50, 78, 49], ⟨79, true, (144787/1000000)⟩⟩, ⟨.polynomial 39, [85, 0, 96, 83, 98, 79, 72], ⟨789, true, (75329/500000)⟩⟩, ⟨.polynomial 41, [30, 47, 88, 84, 91, 80, 64], ⟨379, true, (109507/500000)⟩⟩, ⟨.polynomial 46, [6, 99, 22], ⟨45, true, (231233/500000)⟩⟩]
def state73 : List Endpoint := [⟨45, true, (231233/500000)⟩, ⟨379, true, (109507/500000)⟩, ⟨789, true, (75329/500000)⟩, ⟨79, true, (144787/1000000)⟩, ⟨256, true, (173571/1000000)⟩, ⟨568, true, (2571/15625)⟩, ⟨38, true, (87997/500000)⟩, ⟨47, true, (58861/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 47, [100, 13, 83], ⟨56, true, (99903/250000)⟩⟩, ⟨.polynomial 49, [98, 13, 82], ⟨89, true, (449761/1000000)⟩⟩, ⟨.polynomial 93, [97, 6, 57], ⟨245, true, (55703/125000)⟩⟩, ⟨.polynomial 119, [98, 48, 11], ⟨124, true, (43051/100000)⟩⟩, ⟨.polynomial 51, [8, 15, 9], ⟨258, true, (93717/200000)⟩⟩, ⟨.polynomial 52, [99, 19, 87], ⟨259, true, (10441/25000)⟩⟩, ⟨.polynomial 53, [50, 17, 43], ⟨278, true, (403649/1000000)⟩⟩, ⟨.polynomial 54, [18, 50, 88], ⟨289, true, (501013/1000000)⟩⟩]
def state74 : List Endpoint := [⟨289, true, (501013/1000000)⟩, ⟨278, true, (403649/1000000)⟩, ⟨259, true, (10441/25000)⟩, ⟨258, true, (93717/200000)⟩, ⟨124, true, (43051/100000)⟩, ⟨245, true, (55703/125000)⟩, ⟨89, true, (449761/1000000)⟩, ⟨56, true, (99903/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 56, [32, 9, 90], ⟨359, true, (414187/1000000)⟩⟩, ⟨.polynomial 117, [61, 10, 28], ⟨139, false, (231487/500000)⟩⟩, ⟨.polynomial 57, [56, 35, 91], ⟨389, true, (13219/31250)⟩⟩, ⟨.polynomial 58, [34, 97, 93], ⟨459, true, (160011/500000)⟩⟩, ⟨.polynomial 113, [54, 53, 93], ⟨589, false, (767/1250)⟩⟩, ⟨.polynomial 116, [33, 95, 15], ⟨589, true, (416237/1000000)⟩⟩, ⟨.polynomial 62, [8, 93], ⟨59, true, (161257/1000000)⟩⟩, ⟨.polynomial 63, [50, 86], ⟨29, true, (188799/1000000)⟩⟩]
def state75 : List Endpoint := [⟨29, true, (188799/1000000)⟩, ⟨59, true, (161257/1000000)⟩, ⟨589, true, (416237/1000000)⟩, ⟨589, false, (767/1250)⟩, ⟨459, true, (160011/500000)⟩, ⟨389, true, (13219/31250)⟩, ⟨139, false, (231487/500000)⟩, ⟨359, true, (414187/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 94, [4, 57], ⟨456, true, (179723/1000000)⟩⟩, ⟨.polynomial 95, [43], ⟨123, true, (103533/1000000)⟩⟩, ⟨.polynomial 96, [39], ⟨13, true, (63559/500000)⟩⟩, ⟨.polynomial 97, [51], ⟨135, false, (634947/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [99, 114, 120, 59, 4, 91], ⟨279, false, (41013/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [100, 115, 121, 60, 2, 3, 1], ⟨137, false, (206367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [101, 116, 122, 61, 22, 19], ⟨457, true, (134477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [102, 117, 123, 62, 45, 19, 89], ⟨147, false, (156691/500000)⟩⟩]
def state76 : List Endpoint := [⟨147, false, (156691/500000)⟩, ⟨457, true, (134477/1000000)⟩, ⟨137, false, (206367/500000)⟩, ⟨279, false, (41013/100000)⟩, ⟨135, false, (634947/1000000)⟩, ⟨13, true, (63559/500000)⟩, ⟨123, true, (103533/1000000)⟩, ⟨456, true, (179723/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨147, false, (156691/500000)⟩, ⟨457, true, (134477/1000000)⟩, ⟨137, false, (206367/500000)⟩, ⟨279, false, (41013/100000)⟩, ⟨135, false, (634947/1000000)⟩, ⟨13, true, (63559/500000)⟩, ⟨123, true, (103533/1000000)⟩, ⟨456, true, (179723/1000000)⟩, ⟨29, true, (188799/1000000)⟩, ⟨59, true, (161257/1000000)⟩, ⟨589, true, (416237/1000000)⟩, ⟨589, false, (767/1250)⟩, ⟨389, true, (13219/31250)⟩, ⟨139, false, (231487/500000)⟩, ⟨359, true, (414187/1000000)⟩, ⟨289, true, (501013/1000000)⟩, ⟨278, true, (403649/1000000)⟩, ⟨259, true, (10441/25000)⟩, ⟨258, true, (93717/200000)⟩, ⟨124, true, (43051/100000)⟩, ⟨89, true, (449761/1000000)⟩, ⟨56, true, (99903/250000)⟩, ⟨379, true, (109507/500000)⟩, ⟨256, true, (173571/1000000)⟩, ⟨568, true, (2571/15625)⟩, ⟨38, true, (87997/500000)⟩, ⟨47, true, (58861/250000)⟩, ⟨469, true, (184569/1000000)⟩, ⟨147, true, (164039/1000000)⟩, ⟨268, true, (13047/100000)⟩, ⟨279, true, (5791/25000)⟩, ⟨59, false, (236353/500000)⟩, ⟨149, true, (16519/100000)⟩, ⟨129, true, (1843/15625)⟩, ⟨248, true, (114921/1000000)⟩, ⟨578, true, (172579/1000000)⟩, ⟨15, true, (63559/500000)⟩, ⟨14, true, (84071/500000)⟩, ⟨369, true, (97751/500000)⟩, ⟨239, true, (63753/500000)⟩, ⟨235, true, (43893/250000)⟩, ⟨378, true, (87943/250000)⟩, ⟨347, true, (42373/125000)⟩, ⟨125, true, (54153/125000)⟩, ⟨25, true, (241091/500000)⟩, ⟨24, true, (5179/12500)⟩, ⟨78, true, (41739/100000)⟩, ⟨27, true, (148091/500000)⟩, ⟨467, true, (2729/20000)⟩, ⟨267, true, (165447/1000000)⟩, ⟨378, false, (213051/500000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 28, 29, 30, 31, 33, 34, 35, 38, 39, 40, 41, 42, 44, 45, 46, 49, 51, 52, 54, 55, 58, 59, 60, 62, 63, 64, 68, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 83, 89, 47, 90, 34, 77], ⟨478, true, (12379/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [65, 2, 90, 27, 88, 33, 74], ⟨179, true, (102729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 26, 88, 23, 96, 42, 87], ⟨236, true, (51011/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 38, 49, 92, 97, 43, 88], ⟨237, true, (133493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [55, 52, 53, 88, 66, 87], ⟨256, false, (200541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [56, 53, 54, 89, 90, 85, 46], ⟨368, true, (67321/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [66, 77, 36, 89, 3, 84, 44], ⟨367, true, (54831/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [66, 14, 85, 88, 101, 52, 51], ⟨26, true, (114533/500000)⟩⟩]
def state77 : List Endpoint := [⟨26, true, (114533/500000)⟩, ⟨367, true, (54831/500000)⟩, ⟨368, true, (67321/500000)⟩, ⟨256, false, (200541/500000)⟩, ⟨237, true, (133493/1000000)⟩, ⟨236, true, (51011/500000)⟩, ⟨179, true, (102729/1000000)⟩, ⟨478, true, (12379/100000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [67, 15, 86, 89, 14, 27, 51], ⟨126, true, (22929/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [67, 33, 3, 87, 5, 92, 25], ⟨267, true, (41553/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [68, 34, 4, 88, 49, 27, 25], ⟨269, true, (279477/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [69, 35, 5, 89, 25, 23], ⟨369, true, (39169/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [70, 36, 6, 90, 70], ⟨568, false, (128989/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [71, 37, 7, 91, 70, 24], ⟨569, false, (112043/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [70, 84, 2, 8, 56, 13, 89], ⟨467, true, (68273/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [69, 86, 90, 16, 60, 59, 23], ⟨27, true, (37197/125000)⟩⟩]
def state78 : List Endpoint := [⟨27, true, (37197/125000)⟩, ⟨467, true, (68273/500000)⟩, ⟨569, false, (112043/250000)⟩, ⟨568, false, (128989/500000)⟩, ⟨369, true, (39169/200000)⟩, ⟨269, true, (279477/1000000)⟩, ⟨267, true, (41553/250000)⟩, ⟨126, true, (22929/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [70, 87, 91, 17, 53, 52, 103], ⟨17, true, (1811/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [71, 88, 92, 18, 107, 105, 37], ⟨78, true, (417757/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [72, 89, 93, 19, 37, 61, 51], ⟨127, true, (249563/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [73, 90, 94, 20, 95, 43, 89], ⟨678, true, (107997/1000000)⟩⟩, ⟨.polynomial 0, [12, 111, 104], ⟨24, true, (207533/500000)⟩⟩, ⟨.polynomial 1, [5, 110, 104], ⟨25, true, (60447/125000)⟩⟩, ⟨.polynomial 109, [48, 111, 23], ⟨45, true, (462921/1000000)⟩⟩, ⟨.polynomial 67, [107, 46, 30], ⟨245, true, (223147/500000)⟩⟩]
def state79 : List Endpoint := [⟨245, true, (223147/500000)⟩, ⟨45, true, (462921/1000000)⟩, ⟨25, true, (60447/125000)⟩, ⟨24, true, (207533/500000)⟩, ⟨678, true, (107997/1000000)⟩, ⟨127, true, (249563/1000000)⟩, ⟨78, true, (417757/1000000)⟩, ⟨17, true, (1811/15625)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 68, [108, 14, 9], ⟨247, true, (197879/500000)⟩⟩, ⟨.polynomial 69, [109, 14, 52], ⟨249, true, (278523/500000)⟩⟩, ⟨.polynomial 3, [109, 7, 100], ⟨125, true, (435563/1000000)⟩⟩, ⟨.polynomial 71, [17, 56, 7], ⟨278, true, (404679/1000000)⟩⟩, ⟨.polynomial 110, [57, 17, 98], ⟨289, true, (502947/1000000)⟩⟩, ⟨.polynomial 72, [110, 107, 36], ⟨345, true, (365723/1000000)⟩⟩, ⟨.polynomial 73, [111, 23, 15], ⟨347, true, (42401/125000)⟩⟩, ⟨.polynomial 4, [109, 25, 55], ⟨358, true, (196093/500000)⟩⟩]
def state80 : List Endpoint := [⟨358, true, (196093/500000)⟩, ⟨347, true, (42401/125000)⟩, ⟨345, true, (365723/1000000)⟩, ⟨289, true, (502947/1000000)⟩, ⟨278, true, (404679/1000000)⟩, ⟨125, true, (435563/1000000)⟩, ⟨249, true, (278523/500000)⟩, ⟨247, true, (197879/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨358, true, (196093/500000)⟩, ⟨347, true, (42401/125000)⟩, ⟨345, true, (365723/1000000)⟩, ⟨289, true, (502947/1000000)⟩, ⟨278, true, (404679/1000000)⟩, ⟨125, true, (435563/1000000)⟩, ⟨249, true, (278523/500000)⟩, ⟨247, true, (197879/500000)⟩, ⟨245, true, (223147/500000)⟩, ⟨45, true, (462921/1000000)⟩, ⟨25, true, (60447/125000)⟩, ⟨24, true, (207533/500000)⟩, ⟨678, true, (107997/1000000)⟩, ⟨127, true, (249563/1000000)⟩, ⟨78, true, (417757/1000000)⟩, ⟨17, true, (1811/15625)⟩, ⟨27, true, (37197/125000)⟩, ⟨467, true, (68273/500000)⟩, ⟨569, false, (112043/250000)⟩, ⟨568, false, (128989/500000)⟩, ⟨369, true, (39169/200000)⟩, ⟨269, true, (279477/1000000)⟩, ⟨267, true, (41553/250000)⟩, ⟨126, true, (22929/100000)⟩, ⟨367, true, (54831/500000)⟩, ⟨368, true, (67321/500000)⟩, ⟨256, false, (200541/500000)⟩, ⟨236, true, (51011/500000)⟩, ⟨179, true, (102729/1000000)⟩, ⟨478, true, (12379/100000)⟩, ⟨147, false, (156691/500000)⟩, ⟨137, false, (206367/500000)⟩, ⟨279, false, (41013/100000)⟩, ⟨135, false, (634947/1000000)⟩, ⟨13, true, (63559/500000)⟩, ⟨456, true, (179723/1000000)⟩, ⟨29, true, (188799/1000000)⟩, ⟨59, true, (161257/1000000)⟩, ⟨589, true, (416237/1000000)⟩, ⟨589, false, (767/1250)⟩, ⟨139, false, (231487/500000)⟩, ⟨359, true, (414187/1000000)⟩, ⟨259, true, (10441/25000)⟩, ⟨258, true, (93717/200000)⟩, ⟨89, true, (449761/1000000)⟩, ⟨56, true, (99903/250000)⟩, ⟨379, true, (109507/500000)⟩, ⟨568, true, (2571/15625)⟩, ⟨38, true, (87997/500000)⟩, ⟨147, true, (164039/1000000)⟩, ⟨59, false, (236353/500000)⟩, ⟨378, false, (213051/500000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨258, false, (10133784133/12500000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 49, 50, 52, 53, 54, 56, 57, 60, 63, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 74, [24, 25, 12], ⟨378, true, (352301/1000000)⟩⟩, ⟨.polynomial 75, [26, 21, 72], ⟨389, true, (423487/1000000)⟩⟩, ⟨.polynomial 5, [96, 90, 12, 50, 69], ⟨28, true, (99121/500000)⟩⟩, ⟨.polynomial 114, [97, 46, 13, 88, 71], ⟨235, true, (176461/1000000)⟩⟩, ⟨.polynomial 111, [98, 7, 40, 89, 72], ⟨239, true, (128199/1000000)⟩⟩, ⟨.polynomial 99, [1, 85, 90, 7, 64], ⟨234, true, (12979/125000)⟩⟩, ⟨.polynomial 82, [84, 4, 47, 31, 65], ⟨369, true, (195937/1000000)⟩⟩, ⟨.polynomial 13, [99, 90, 96, 3, 76], ⟨357, true, (20461/200000)⟩⟩]
def state81 : List Endpoint := [⟨357, true, (20461/200000)⟩, ⟨369, true, (195937/1000000)⟩, ⟨234, true, (12979/125000)⟩, ⟨239, true, (128199/1000000)⟩, ⟨235, true, (176461/1000000)⟩, ⟨28, true, (99121/500000)⟩, ⟨389, true, (423487/1000000)⟩, ⟨378, true, (352301/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 14, [17, 91, 97, 16, 77], ⟨457, true, (33661/250000)⟩⟩, ⟨.polynomial 100, [43, 58, 24, 91, 40], ⟨14, true, (170933/1000000)⟩⟩, ⟨.polynomial 21, [44, 84, 97, 89, 50], ⟨15, true, (128861/1000000)⟩⟩, ⟨.polynomial 101, [100, 15, 25, 94, 65], ⟨578, true, (43261/250000)⟩⟩, ⟨.polynomial 102, [44, 42, 25, 87, 19], ⟨179, false, (133059/500000)⟩⟩, ⟨.polynomial 85, [103, 51, 57, 90, 77], ⟨489, true, (46397/250000)⟩⟩, ⟨.polynomial 103, [99, 43, 18, 94, 65], ⟨248, true, (57671/500000)⟩⟩, ⟨.polynomial 104, [51, 89, 102, 57, 65], ⟨129, true, (11931/100000)⟩⟩]
def state82 : List Endpoint := [⟨129, true, (11931/100000)⟩, ⟨248, true, (57671/500000)⟩, ⟨489, true, (46397/250000)⟩, ⟨179, false, (133059/500000)⟩, ⟨578, true, (43261/250000)⟩, ⟨15, true, (128861/1000000)⟩, ⟨14, true, (170933/1000000)⟩, ⟨457, true, (33661/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 87, [22, 44, 0, 91, 48], ⟨149, true, (83291/500000)⟩⟩, ⟨.polynomial 105, [49, 82, 92, 27, 23, 106, 24], ⟨59, false, (11763/25000)⟩⟩, ⟨.polynomial 105, [25, 55, 93, 28, 24, 107, 83], ⟨279, true, (58187/250000)⟩⟩, ⟨.polynomial 29, [31, 111, 33, 97, 105, 11, 78], ⟨67, true, (53497/250000)⟩⟩, ⟨.polynomial 30, [106, 61, 91, 112, 64, 98, 79], ⟨69, true, (6599/25000)⟩⟩, ⟨.polynomial 31, [105, 21, 97, 17, 6, 99, 81], ⟨268, true, (130989/1000000)⟩⟩, ⟨.polynomial 90, [98, 63, 93, 24, 8, 100, 81], ⟨469, true, (1849/10000)⟩⟩, ⟨.polynomial 115, [33, 48, 111, 50, 20, 101, 85], ⟨36, true, (190389/1000000)⟩⟩]
def state83 : List Endpoint := [⟨36, true, (190389/1000000)⟩, ⟨469, true, (1849/10000)⟩, ⟨268, true, (130989/1000000)⟩, ⟨69, true, (6599/25000)⟩, ⟨67, true, (53497/250000)⟩, ⟨279, true, (58187/250000)⟩, ⟨59, false, (11763/25000)⟩, ⟨149, true, (83291/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 118, [29, 115, 13, 108, 117, 59, 93], ⟨146, true, (110199/1000000)⟩⟩, ⟨.polynomial 34, [113, 100, 69, 16, 62, 54, 64], ⟨47, true, (23641/100000)⟩⟩, ⟨.polynomial 107, [120, 73, 111, 71, 23, 104, 52], ⟨38, true, (176779/1000000)⟩⟩, ⟨.polynomial 112, [37, 39, 110, 113, 116, 5, 81], ⟨568, true, (82641/500000)⟩⟩, ⟨.polynomial 92, [24, 40, 106, 32, 55, 16, 79], ⟨256, true, (2181/12500)⟩⟩, ⟨.polynomial 38, [121, 57, 18, 75, 63, 101, 62], ⟨79, true, (146289/1000000)⟩⟩, ⟨.polynomial 39, [107, 0, 118, 105, 120, 102, 95], ⟨789, true, (7543/50000)⟩⟩, ⟨.polynomial 41, [33, 59, 110, 106, 113, 103, 87], ⟨379, true, (21933/100000)⟩⟩]
def state84 : List Endpoint := [⟨379, true, (21933/100000)⟩, ⟨789, true, (7543/50000)⟩, ⟨79, true, (146289/1000000)⟩, ⟨256, true, (2181/12500)⟩, ⟨568, true, (82641/500000)⟩, ⟨38, true, (176779/1000000)⟩, ⟨47, true, (23641/100000)⟩, ⟨146, true, (110199/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨379, true, (21933/100000)⟩, ⟨789, true, (7543/50000)⟩, ⟨256, true, (2181/12500)⟩, ⟨568, true, (82641/500000)⟩, ⟨38, true, (176779/1000000)⟩, ⟨47, true, (23641/100000)⟩, ⟨146, true, (110199/1000000)⟩, ⟨36, true, (190389/1000000)⟩, ⟨469, true, (1849/10000)⟩, ⟨268, true, (130989/1000000)⟩, ⟨69, true, (6599/25000)⟩, ⟨67, true, (53497/250000)⟩, ⟨279, true, (58187/250000)⟩, ⟨59, false, (11763/25000)⟩, ⟨149, true, (83291/500000)⟩, ⟨129, true, (11931/100000)⟩, ⟨248, true, (57671/500000)⟩, ⟨179, false, (133059/500000)⟩, ⟨578, true, (43261/250000)⟩, ⟨15, true, (128861/1000000)⟩, ⟨14, true, (170933/1000000)⟩, ⟨457, true, (33661/250000)⟩, ⟨357, true, (20461/200000)⟩, ⟨369, true, (195937/1000000)⟩, ⟨234, true, (12979/125000)⟩, ⟨239, true, (128199/1000000)⟩, ⟨235, true, (176461/1000000)⟩, ⟨378, true, (352301/1000000)⟩, ⟨347, true, (42401/125000)⟩, ⟨345, true, (365723/1000000)⟩, ⟨125, true, (435563/1000000)⟩, ⟨25, true, (60447/125000)⟩, ⟨24, true, (207533/500000)⟩, ⟨678, true, (107997/1000000)⟩, ⟨78, true, (417757/1000000)⟩, ⟨27, true, (37197/125000)⟩, ⟨467, true, (68273/500000)⟩, ⟨569, false, (112043/250000)⟩, ⟨568, false, (128989/500000)⟩, ⟨269, true, (279477/1000000)⟩, ⟨267, true, (41553/250000)⟩, ⟨126, true, (22929/100000)⟩, ⟨368, true, (67321/500000)⟩, ⟨137, false, (206367/500000)⟩, ⟨456, true, (179723/1000000)⟩, ⟨378, false, (213051/500000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 33, 34, 37, 42, 43, 44, 46, 48, 49, 50, 51, 53, 54, 55, 57, 63, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 45, [7, 84, 74], ⟨34, true, (376389/1000000)⟩⟩, ⟨.polynomial 46, [6, 83, 22], ⟨45, true, (232027/500000)⟩⟩, ⟨.polynomial 47, [84, 13, 68], ⟨56, true, (99997/250000)⟩⟩, ⟨.polynomial 49, [82, 13, 67], ⟨89, true, (11249/25000)⟩⟩, ⟨.polynomial 93, [81, 6, 48], ⟨245, true, (447203/1000000)⟩⟩, ⟨.polynomial 119, [82, 46, 11], ⟨124, true, (432489/1000000)⟩⟩, ⟨.polynomial 51, [8, 15, 9], ⟨258, true, (470751/1000000)⟩⟩, ⟨.polynomial 52, [83, 19, 72], ⟨259, true, (104687/250000)⟩⟩]
def state85 : List Endpoint := [⟨259, true, (104687/250000)⟩, ⟨258, true, (470751/1000000)⟩, ⟨124, true, (432489/1000000)⟩, ⟨245, true, (447203/1000000)⟩, ⟨89, true, (11249/25000)⟩, ⟨56, true, (99997/250000)⟩, ⟨45, true, (232027/500000)⟩, ⟨34, true, (376389/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 53, [48, 17, 41], ⟨278, true, (202599/500000)⟩⟩, ⟨.polynomial 54, [18, 48, 73], ⟨289, true, (251733/500000)⟩⟩, ⟨.polynomial 56, [32, 10, 75], ⟨359, true, (82927/200000)⟩⟩, ⟨.polynomial 117, [54, 11, 28], ⟨139, false, (229761/500000)⟩⟩, ⟨.polynomial 57, [54, 35, 76], ⟨389, true, (423579/1000000)⟩⟩, ⟨.polynomial 58, [34, 81, 78], ⟨459, true, (80161/250000)⟩⟩, ⟨.polynomial 113, [52, 51, 78], ⟨589, false, (12263/20000)⟩⟩, ⟨.polynomial 116, [33, 80, 16], ⟨589, true, (52113/125000)⟩⟩]
def state86 : List Endpoint := [⟨589, true, (52113/125000)⟩, ⟨589, false, (12263/20000)⟩, ⟨459, true, (80161/250000)⟩, ⟨389, true, (423579/1000000)⟩, ⟨139, false, (229761/500000)⟩, ⟨359, true, (82927/200000)⟩, ⟨289, true, (251733/500000)⟩, ⟨278, true, (202599/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 62, [8, 78], ⟨59, true, (32337/200000)⟩⟩, ⟨.polynomial 63, [48, 72], ⟨29, true, (37869/200000)⟩⟩, ⟨.polynomial 94, [4, 55], ⟨456, true, (180171/1000000)⟩⟩, ⟨.polynomial 95, [43], ⟨123, true, (12979/125000)⟩⟩, ⟨.polynomial 96, [39], ⟨13, true, (128861/1000000)⟩⟩, ⟨.polynomial 97, [50], ⟨135, false, (634277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [84, 98, 104, 57, 4, 77], ⟨279, false, (410049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [85, 99, 105, 58, 2, 3, 1], ⟨137, false, (10299/25000)⟩⟩]
def state87 : List Endpoint := [⟨137, false, (10299/25000)⟩, ⟨279, false, (410049/1000000)⟩, ⟨135, false, (634277/1000000)⟩, ⟨13, true, (128861/1000000)⟩, ⟨123, true, (12979/125000)⟩, ⟨456, true, (180171/1000000)⟩, ⟨29, true, (37869/200000)⟩, ⟨59, true, (32337/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [86, 100, 106, 59, 22, 19], ⟨457, true, (67473/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [87, 101, 107, 60, 45, 19, 75], ⟨147, false, (12507/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 102, 108, 61, 109, 42, 96], ⟨478, true, (123853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [85, 2, 109, 32, 107, 41, 94], ⟨179, true, (102917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [85, 31, 107, 25, 115, 54, 106], ⟨236, true, (102119/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [86, 47, 63, 111, 116, 55, 107], ⟨237, true, (26793/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,5, false⟩, [76, 66, 70, 107, 86, 106], ⟨256, false, (400967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [77, 67, 71, 108, 109, 104, 58], ⟨368, true, (134727/1000000)⟩⟩]
def state88 : List Endpoint := [⟨368, true, (134727/1000000)⟩, ⟨256, false, (400967/1000000)⟩, ⟨237, true, (26793/200000)⟩, ⟨236, true, (102119/1000000)⟩, ⟨179, true, (102917/1000000)⟩, ⟨478, true, (123853/1000000)⟩, ⟨147, false, (12507/40000)⟩, ⟨457, true, (67473/500000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨368, true, (134727/1000000)⟩, ⟨256, false, (400967/1000000)⟩, ⟨237, true, (26793/200000)⟩, ⟨236, true, (102119/1000000)⟩, ⟨179, true, (102917/1000000)⟩, ⟨478, true, (123853/1000000)⟩, ⟨147, false, (12507/40000)⟩, ⟨457, true, (67473/500000)⟩, ⟨137, false, (10299/25000)⟩, ⟨279, false, (410049/1000000)⟩, ⟨135, false, (634277/1000000)⟩, ⟨13, true, (128861/1000000)⟩, ⟨456, true, (180171/1000000)⟩, ⟨29, true, (37869/200000)⟩, ⟨59, true, (32337/200000)⟩, ⟨589, true, (52113/125000)⟩, ⟨589, false, (12263/20000)⟩, ⟨389, true, (423579/1000000)⟩, ⟨139, false, (229761/500000)⟩, ⟨359, true, (82927/200000)⟩, ⟨289, true, (251733/500000)⟩, ⟨278, true, (202599/500000)⟩, ⟨259, true, (104687/250000)⟩, ⟨258, true, (470751/1000000)⟩, ⟨124, true, (432489/1000000)⟩, ⟨89, true, (11249/25000)⟩, ⟨56, true, (99997/250000)⟩, ⟨34, true, (376389/1000000)⟩, ⟨379, true, (21933/100000)⟩, ⟨256, true, (2181/12500)⟩, ⟨568, true, (82641/500000)⟩, ⟨38, true, (176779/1000000)⟩, ⟨47, true, (23641/100000)⟩, ⟨469, true, (1849/10000)⟩, ⟨268, true, (130989/1000000)⟩, ⟨279, true, (58187/250000)⟩, ⟨59, false, (11763/25000)⟩, ⟨129, true, (11931/100000)⟩, ⟨369, true, (195937/1000000)⟩, ⟨239, true, (128199/1000000)⟩, ⟨347, true, (42401/125000)⟩, ⟨125, true, (435563/1000000)⟩, ⟨25, true, (60447/125000)⟩, ⟨24, true, (207533/500000)⟩, ⟨378, false, (213051/500000)⟩, ⟨247, false, (72239/125000)⟩, ⟨39, true, (201407/1000000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨359, false, (622441/1000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 34, 35, 36, 37, 40, 41, 44, 45, 47, 55, 57, 60, 62, 63, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [54, 63, 35, 74, 3, 69, 38], ⟨367, true, (54871/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [54, 13, 70, 73, 86, 44, 43], ⟨26, true, (57369/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [54, 32, 2, 71, 4, 76, 23], ⟨267, true, (16673/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [55, 33, 3, 72, 42, 25, 23], ⟨269, true, (280673/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [56, 34, 4, 73, 23, 21], ⟨369, true, (24519/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [57, 35, 5, 74, 57], ⟨568, false, (257893/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [58, 36, 6, 75, 57, 22], ⟨569, false, (447977/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [57, 69, 2, 7, 47, 12, 73], ⟨467, true, (136611/1000000)⟩⟩]
def state89 : List Endpoint := [⟨467, true, (136611/1000000)⟩, ⟨569, false, (447977/1000000)⟩, ⟨568, false, (257893/1000000)⟩, ⟨369, true, (24519/125000)⟩, ⟨269, true, (280673/1000000)⟩, ⟨267, true, (16673/100000)⟩, ⟨26, true, (57369/250000)⟩, ⟨367, true, (54871/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [56, 71, 74, 15, 51, 50, 21], ⟨27, true, (298341/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [57, 72, 75, 16, 36, 92, 55], ⟨37, true, (18981/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [58, 73, 76, 17, 91, 89, 35], ⟨78, true, (208999/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [59, 74, 77, 18, 35, 52, 48], ⟨127, true, (251257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [60, 75, 78, 19, 79, 42, 74], ⟨678, true, (13519/125000)⟩⟩, ⟨.polynomial 0, [11, 95, 88], ⟨24, true, (103869/250000)⟩⟩, ⟨.polynomial 1, [5, 94, 88], ⟨25, true, (484341/1000000)⟩⟩, ⟨.polynomial 109, [47, 95, 22], ⟨45, true, (116089/250000)⟩⟩]
def state90 : List Endpoint := [⟨45, true, (116089/250000)⟩, ⟨25, true, (484341/1000000)⟩, ⟨24, true, (103869/250000)⟩, ⟨678, true, (13519/125000)⟩, ⟨127, true, (251257/1000000)⟩, ⟨78, true, (208999/500000)⟩, ⟨37, true, (18981/62500)⟩, ⟨27, true, (298341/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 67, [91, 45, 28], ⟨245, true, (447651/1000000)⟩⟩, ⟨.polynomial 68, [92, 14, 9], ⟨247, true, (396341/1000000)⟩⟩, ⟨.polynomial 69, [93, 14, 51], ⟨249, true, (558573/1000000)⟩⟩, ⟨.polynomial 71, [16, 53, 6], ⟨278, true, (405871/1000000)⟩⟩, ⟨.polynomial 110, [54, 16, 82], ⟨289, true, (252331/500000)⟩⟩, ⟨.polynomial 72, [93, 90, 33], ⟨345, true, (366171/1000000)⟩⟩, ⟨.polynomial 73, [94, 21, 14], ⟨347, true, (339353/1000000)⟩⟩, ⟨.polynomial 4, [92, 23, 53], ⟨358, true, (393009/1000000)⟩⟩]
def state91 : List Endpoint := [⟨358, true, (393009/1000000)⟩, ⟨347, true, (339353/1000000)⟩, ⟨345, true, (366171/1000000)⟩, ⟨289, true, (252331/500000)⟩, ⟨278, true, (405871/1000000)⟩, ⟨249, true, (558573/1000000)⟩, ⟨247, true, (396341/1000000)⟩, ⟨245, true, (447651/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 74, [23, 24, 11], ⟨378, true, (352621/1000000)⟩⟩, ⟨.polynomial 75, [25, 20, 87], ⟨389, true, (423879/1000000)⟩⟩, ⟨.polynomial 5, [111, 105, 11, 57, 84], ⟨28, true, (7957/40000)⟩⟩, ⟨.polynomial 114, [112, 50, 12, 103, 86], ⟨235, true, (44251/250000)⟩⟩, ⟨.polynomial 111, [113, 7, 41, 104, 87], ⟨239, true, (64309/500000)⟩⟩, ⟨.polynomial 82, [98, 3, 48, 29, 81], ⟨369, true, (196209/1000000)⟩⟩, ⟨.polynomial 13, [113, 104, 110, 2, 90], ⟨357, true, (20477/200000)⟩⟩, ⟨.polynomial 14, [15, 105, 111, 14, 91], ⟨457, true, (135057/1000000)⟩⟩]
def state92 : List Endpoint := [⟨457, true, (135057/1000000)⟩, ⟨357, true, (20477/200000)⟩, ⟨369, true, (196209/1000000)⟩, ⟨239, true, (64309/500000)⟩, ⟨235, true, (44251/250000)⟩, ⟨28, true, (7957/40000)⟩, ⟨389, true, (423879/1000000)⟩, ⟨378, true, (352621/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 21, [43, 97, 110, 102, 50], ⟨15, true, (130181/1000000)⟩⟩, ⟨.polynomial 101, [113, 13, 22, 107, 80], ⟨578, true, (86673/500000)⟩⟩, ⟨.polynomial 102, [43, 40, 22, 100, 16], ⟨179, false, (264533/1000000)⟩⟩, ⟨.polynomial 85, [116, 50, 60, 103, 90], ⟨489, true, (46457/250000)⟩⟩, ⟨.polynomial 103, [112, 41, 16, 107, 80], ⟨248, true, (3613/31250)⟩⟩, ⟨.polynomial 104, [50, 102, 115, 59, 73], ⟨129, true, (120191/1000000)⟩⟩, ⟨.polynomial 87, [19, 42, 0, 104, 47], ⟨149, true, (83727/500000)⟩⟩, ⟨.polynomial 105, [48, 95, 105, 24, 20, 119, 21], ⟨59, false, (469149/1000000)⟩⟩]
def state93 : List Endpoint := [⟨59, false, (469149/1000000)⟩, ⟨149, true, (83727/500000)⟩, ⟨129, true, (120191/1000000)⟩, ⟨248, true, (3613/31250)⟩, ⟨489, true, (46457/250000)⟩, ⟨179, false, (264533/1000000)⟩, ⟨578, true, (86673/500000)⟩, ⟨15, true, (130181/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨59, false, (469149/1000000)⟩, ⟨149, true, (83727/500000)⟩, ⟨248, true, (3613/31250)⟩, ⟨489, true, (46457/250000)⟩, ⟨179, false, (264533/1000000)⟩, ⟨578, true, (86673/500000)⟩, ⟨15, true, (130181/1000000)⟩, ⟨457, true, (135057/1000000)⟩, ⟨357, true, (20477/200000)⟩, ⟨369, true, (196209/1000000)⟩, ⟨239, true, (64309/500000)⟩, ⟨235, true, (44251/250000)⟩, ⟨28, true, (7957/40000)⟩, ⟨378, true, (352621/1000000)⟩, ⟨358, true, (393009/1000000)⟩, ⟨347, true, (339353/1000000)⟩, ⟨345, true, (366171/1000000)⟩, ⟨278, true, (405871/1000000)⟩, ⟨249, true, (558573/1000000)⟩, ⟨247, true, (396341/1000000)⟩, ⟨25, true, (484341/1000000)⟩, ⟨24, true, (103869/250000)⟩, ⟨678, true, (13519/125000)⟩, ⟨78, true, (208999/500000)⟩, ⟨37, true, (18981/62500)⟩, ⟨27, true, (298341/1000000)⟩, ⟨467, true, (136611/1000000)⟩, ⟨569, false, (447977/1000000)⟩, ⟨568, false, (257893/1000000)⟩, ⟨269, true, (280673/1000000)⟩, ⟨267, true, (16673/100000)⟩, ⟨26, true, (57369/250000)⟩, ⟨368, true, (134727/1000000)⟩, ⟨256, false, (400967/1000000)⟩, ⟨236, true, (102119/1000000)⟩, ⟨179, true, (102917/1000000)⟩, ⟨478, true, (123853/1000000)⟩, ⟨137, false, (10299/25000)⟩, ⟨135, false, (634277/1000000)⟩, ⟨13, true, (128861/1000000)⟩, ⟨456, true, (180171/1000000)⟩, ⟨59, true, (32337/200000)⟩, ⟨589, false, (12263/20000)⟩, ⟨359, true, (82927/200000)⟩, ⟨89, true, (11249/25000)⟩, ⟨56, true, (99997/250000)⟩, ⟨379, true, (21933/100000)⟩, ⟨568, true, (82641/500000)⟩, ⟨378, false, (213051/500000)⟩, ⟨247, false, (72239/125000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨24, false, (38943395987/62500000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 43, 44, 45, 48, 50, 51, 52, 54, 56, 59, 65, 66, 68, 70, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 105, [19, 41, 68, 20, 18, 82, 58], ⟨279, true, (233439/1000000)⟩⟩, ⟨.polynomial 29, [23, 86, 24, 72, 80, 9, 55], ⟨67, true, (107107/500000)⟩⟩, ⟨.polynomial 30, [81, 45, 66, 87, 46, 73, 56], ⟨69, true, (66021/250000)⟩⟩, ⟨.polynomial 31, [80, 17, 72, 14, 5, 74, 58], ⟨268, true, (131303/1000000)⟩⟩, ⟨.polynomial 90, [73, 47, 68, 20, 7, 75, 58], ⟨469, true, (185117/1000000)⟩⟩, ⟨.polynomial 34, [86, 73, 49, 12, 46, 41, 47], ⟨47, true, (118517/500000)⟩⟩, ⟨.polynomial 107, [93, 53, 84, 51, 18, 77, 39], ⟨38, true, (88623/500000)⟩⟩, ⟨.polynomial 112, [27, 29, 83, 86, 89, 3, 57], ⟨568, true, (33141/200000)⟩⟩]
def state94 : List Endpoint := [⟨568, true, (33141/200000)⟩, ⟨38, true, (88623/500000)⟩, ⟨47, true, (118517/500000)⟩, ⟨469, true, (185117/1000000)⟩, ⟨268, true, (131303/1000000)⟩, ⟨69, true, (66021/250000)⟩, ⟨67, true, (107107/500000)⟩, ⟨279, true, (233439/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 92, [19, 30, 79, 25, 42, 13, 56], ⟨256, true, (87527/500000)⟩⟩, ⟨.polynomial 38, [94, 44, 15, 55, 48, 74, 47], ⟨79, true, (36843/250000)⟩⟩, ⟨.polynomial 41, [26, 45, 82, 78, 85, 75, 62], ⟨379, true, (219531/1000000)⟩⟩, ⟨.polynomial 46, [5, 93, 18], ⟨45, true, (465091/1000000)⟩⟩, ⟨.polynomial 47, [94, 10, 78], ⟨56, true, (200107/500000)⟩⟩, ⟨.polynomial 49, [92, 10, 77], ⟨89, true, (112521/250000)⟩⟩, ⟨.polynomial 93, [91, 5, 54], ⟨245, true, (17929/40000)⟩⟩, ⟨.polynomial 51, [6, 11, 7], ⟨258, true, (236031/500000)⟩⟩]
def state95 : List Endpoint := [⟨258, true, (236031/500000)⟩, ⟨245, true, (17929/40000)⟩, ⟨89, true, (112521/250000)⟩, ⟨56, true, (200107/500000)⟩, ⟨45, true, (465091/1000000)⟩, ⟨379, true, (219531/1000000)⟩, ⟨79, true, (36843/250000)⟩, ⟨256, true, (87527/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 52, [92, 15, 81], ⟨259, true, (419439/1000000)⟩⟩, ⟨.polynomial 53, [47, 13, 39], ⟨278, true, (81237/200000)⟩⟩, ⟨.polynomial 54, [14, 47, 82], ⟨289, true, (31561/62500)⟩⟩, ⟨.polynomial 56, [27, 8, 84], ⟨359, true, (103729/250000)⟩⟩, ⟨.polynomial 117, [57, 9, 24], ⟨139, false, (228481/500000)⟩⟩, ⟨.polynomial 57, [53, 30, 85], ⟨389, true, (6624/15625)⟩⟩, ⟨.polynomial 58, [29, 90, 87], ⟨459, true, (321057/1000000)⟩⟩, ⟨.polynomial 113, [51, 50, 87], ⟨589, false, (61287/100000)⟩⟩]
def state96 : List Endpoint := [⟨589, false, (61287/100000)⟩, ⟨459, true, (321057/1000000)⟩, ⟨389, true, (6624/15625)⟩, ⟨139, false, (228481/500000)⟩, ⟨359, true, (103729/250000)⟩, ⟨289, true, (31561/62500)⟩, ⟨278, true, (81237/200000)⟩, ⟨259, true, (419439/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 62, [7, 86], ⟨59, true, (5061/31250)⟩⟩, ⟨.polynomial 63, [45, 81], ⟨29, true, (37929/200000)⟩⟩, ⟨.polynomial 94, [3, 53], ⟨456, true, (11279/62500)⟩⟩, ⟨.polynomial 96, [33], ⟨13, true, (130181/1000000)⟩⟩, ⟨.polynomial 97, [44], ⟨135, false, (633829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 7,9, false⟩, [92, 106, 113, 60, 19, 28, 97], ⟨679, true, (30519/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [92, 106, 112, 55, 4, 86], ⟨279, false, (82001/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [93, 107, 113, 56, 19, 16], ⟨457, true, (135251/1000000)⟩⟩]
def state97 : List Endpoint := [⟨457, true, (135251/1000000)⟩, ⟨279, false, (82001/200000)⟩, ⟨679, true, (30519/250000)⟩, ⟨135, false, (633829/1000000)⟩, ⟨13, true, (130181/1000000)⟩, ⟨456, true, (11279/62500)⟩, ⟨29, true, (37929/200000)⟩, ⟨59, true, (5061/31250)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨457, true, (135251/1000000)⟩, ⟨279, false, (82001/200000)⟩, ⟨679, true, (30519/250000)⟩, ⟨135, false, (633829/1000000)⟩, ⟨13, true, (130181/1000000)⟩, ⟨456, true, (11279/62500)⟩, ⟨29, true, (37929/200000)⟩, ⟨59, true, (5061/31250)⟩, ⟨589, false, (61287/100000)⟩, ⟨389, true, (6624/15625)⟩, ⟨139, false, (228481/500000)⟩, ⟨359, true, (103729/250000)⟩, ⟨289, true, (31561/62500)⟩, ⟨278, true, (81237/200000)⟩, ⟨259, true, (419439/1000000)⟩, ⟨258, true, (236031/500000)⟩, ⟨89, true, (112521/250000)⟩, ⟨56, true, (200107/500000)⟩, ⟨379, true, (219531/1000000)⟩, ⟨256, true, (87527/500000)⟩, ⟨568, true, (33141/200000)⟩, ⟨38, true, (88623/500000)⟩, ⟨47, true, (118517/500000)⟩, ⟨469, true, (185117/1000000)⟩, ⟨268, true, (131303/1000000)⟩, ⟨279, true, (233439/1000000)⟩, ⟨59, false, (469149/1000000)⟩, ⟨149, true, (83727/500000)⟩, ⟨248, true, (3613/31250)⟩, ⟨578, true, (86673/500000)⟩, ⟨357, true, (20477/200000)⟩, ⟨369, true, (196209/1000000)⟩, ⟨239, true, (64309/500000)⟩, ⟨235, true, (44251/250000)⟩, ⟨378, true, (352621/1000000)⟩, ⟨347, true, (339353/1000000)⟩, ⟨25, true, (484341/1000000)⟩, ⟨24, true, (103869/250000)⟩, ⟨78, true, (208999/500000)⟩, ⟨37, true, (18981/62500)⟩, ⟨27, true, (298341/1000000)⟩, ⟨467, true, (136611/1000000)⟩, ⟨267, true, (16673/100000)⟩, ⟨247, false, (72239/125000)⟩, ⟨27, false, (110501/250000)⟩, ⟨459, false, (443641262821/1000000000000)⟩, ⟨145, false, (114243/200000)⟩, ⟨389, false, (66380209497/100000000000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨259, false, (622441/1000000)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (24313566733/50000000000)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 37, 40, 41, 42, 43, 45, 47, 52, 53, 55, 56, 57, 58, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 69, 75, 40, 76, 28, 63], ⟨478, true, (123893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [55, 31, 76, 40, 54, 49], ⟨378, false, (426101/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [54, 2, 77, 24, 75, 29, 62], ⟨179, true, (20607/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 23, 75, 20, 83, 36, 74], ⟨236, true, (51089/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [55, 33, 42, 79, 84, 37, 75], ⟨237, true, (26851/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [48, 46, 47, 75, 76, 71, 39], ⟨368, true, (134779/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [56, 64, 31, 75, 2, 70, 37], ⟨367, true, (109791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [56, 12, 71, 74, 87, 44, 43], ⟨26, true, (229701/1000000)⟩⟩]
def state98 : List Endpoint := [⟨26, true, (229701/1000000)⟩, ⟨367, true, (109791/1000000)⟩, ⟨368, true, (134779/1000000)⟩, ⟨237, true, (26851/200000)⟩, ⟨236, true, (51089/500000)⟩, ⟨179, true, (20607/200000)⟩, ⟨378, false, (426101/1000000)⟩, ⟨478, true, (123893/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [56, 28, 2, 72, 3, 77, 21], ⟨267, true, (83527/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [57, 29, 3, 73, 41, 23, 21], ⟨269, true, (281407/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [58, 30, 4, 74, 21, 19], ⟨369, true, (98171/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 4,7, false⟩, [58, 68, 0, 5, 46, 10, 72], ⟨467, true, (34163/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [57, 70, 73, 12, 49, 48, 18], ⟨27, true, (149381/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [58, 71, 74, 13, 89, 87, 29], ⟨78, true, (418153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [59, 72, 75, 14, 76, 34, 71], ⟨678, true, (108241/1000000)⟩⟩, ⟨.polynomial 0, [7, 92, 85], ⟨24, true, (415701/1000000)⟩⟩]
def state99 : List Endpoint := [⟨24, true, (415701/1000000)⟩, ⟨678, true, (108241/1000000)⟩, ⟨78, true, (418153/1000000)⟩, ⟨27, true, (149381/500000)⟩, ⟨467, true, (34163/250000)⟩, ⟨369, true, (98171/500000)⟩, ⟨269, true, (281407/1000000)⟩, ⟨267, true, (83527/500000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 1, [3, 91, 85], ⟨25, true, (242381/500000)⟩⟩, ⟨.polynomial 109, [39, 92, 17], ⟨45, true, (93057/200000)⟩⟩, ⟨.polynomial 67, [88, 37, 23], ⟨245, true, (224259/500000)⟩⟩, ⟨.polynomial 68, [89, 10, 7], ⟨247, true, (198353/500000)⟩⟩, ⟨.polynomial 69, [90, 10, 43], ⟨249, true, (139881/250000)⟩⟩, ⟨.polynomial 71, [12, 45, 6], ⟨278, true, (203299/500000)⟩⟩, ⟨.polynomial 72, [89, 86, 27], ⟨345, true, (5726/15625)⟩⟩, ⟨.polynomial 4, [87, 17, 43], ⟨358, true, (98371/250000)⟩⟩]
def state100 : List Endpoint := [⟨358, true, (98371/250000)⟩, ⟨345, true, (5726/15625)⟩, ⟨278, true, (203299/500000)⟩, ⟨249, true, (139881/250000)⟩, ⟨247, true, (198353/500000)⟩, ⟨245, true, (224259/500000)⟩, ⟨45, true, (93057/200000)⟩, ⟨25, true, (242381/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨358, true, (98371/250000)⟩, ⟨345, true, (5726/15625)⟩, ⟨278, true, (203299/500000)⟩, ⟨249, true, (139881/250000)⟩, ⟨247, true, (198353/500000)⟩, ⟨245, true, (224259/500000)⟩, ⟨45, true, (93057/200000)⟩, ⟨25, true, (242381/500000)⟩, ⟨24, true, (415701/1000000)⟩, ⟨678, true, (108241/1000000)⟩, ⟨78, true, (418153/1000000)⟩, ⟨27, true, (149381/500000)⟩, ⟨467, true, (34163/250000)⟩, ⟨267, true, (83527/500000)⟩, ⟨367, true, (109791/1000000)⟩, ⟨368, true, (134779/1000000)⟩, ⟨236, true, (51089/500000)⟩, ⟨179, true, (20607/200000)⟩, ⟨378, false, (426101/1000000)⟩, ⟨478, true, (123893/1000000)⟩, ⟨279, false, (82001/200000)⟩, ⟨679, true, (30519/250000)⟩, ⟨135, false, (633829/1000000)⟩, ⟨13, true, (130181/1000000)⟩, ⟨456, true, (11279/62500)⟩, ⟨29, true, (37929/200000)⟩, ⟨59, true, (5061/31250)⟩, ⟨589, false, (61287/100000)⟩, ⟨139, false, (228481/500000)⟩, ⟨359, true, (103729/250000)⟩, ⟨259, true, (419439/1000000)⟩, ⟨258, true, (236031/500000)⟩, ⟨89, true, (112521/250000)⟩, ⟨379, true, (219531/1000000)⟩, ⟨38, true, (88623/500000)⟩, ⟨59, false, (469149/1000000)⟩, ⟨247, false, (72239/125000)⟩, ⟨27, false, (110501/250000)⟩, ⟨145, false, (114243/200000)⟩, ⟨358, false, (24281/50000)⟩, ⟨345, false, (24281/50000)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (377437/500000)⟩, ⟨28, false, (501813903931/1000000000000)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (25719/50000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (85757/200000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (25719/50000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 38, 39, 40, 42, 45, 50, 67, 68, 70, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 74, [14, 15, 9], ⟨378, true, (352811/1000000)⟩⟩, ⟨.polynomial 120, [49, 48, 22], ⟨569, true, (77019/250000)⟩⟩, ⟨.polynomial 5, [70, 64, 9, 36, 45], ⟨28, true, (199323/1000000)⟩⟩, ⟨.polynomial 114, [71, 34, 10, 62, 47], ⟨235, true, (7093/40000)⟩⟩, ⟨.polynomial 13, [70, 61, 67, 0, 49], ⟨357, true, (102433/1000000)⟩⟩, ⟨.polynomial 14, [11, 62, 68, 10, 50], ⟨457, true, (135323/1000000)⟩⟩, ⟨.polynomial 21, [29, 55, 67, 60, 34], ⟨15, true, (131179/1000000)⟩⟩, ⟨.polynomial 101, [70, 9, 17, 64, 44], ⟨578, true, (43383/250000)⟩⟩]
def state101 : List Endpoint := [⟨578, true, (43383/250000)⟩, ⟨15, true, (131179/1000000)⟩, ⟨457, true, (135323/1000000)⟩, ⟨357, true, (102433/1000000)⟩, ⟨235, true, (7093/40000)⟩, ⟨28, true, (199323/1000000)⟩, ⟨569, true, (77019/250000)⟩, ⟨378, true, (352811/1000000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 103, [67, 27, 10, 63, 26], ⟨248, true, (115783/1000000)⟩⟩, ⟨.polynomial 104, [34, 58, 70, 39, 44], ⟨129, true, (120739/1000000)⟩⟩, ⟨.polynomial 87, [13, 27, 0, 60, 30], ⟨149, true, (41999/250000)⟩⟩, ⟨.polynomial 105, [15, 37, 61, 18, 14, 74, 53], ⟨279, true, (233863/1000000)⟩⟩, ⟨.polynomial 29, [21, 78, 22, 65, 72, 7, 51], ⟨67, true, (214347/1000000)⟩⟩, ⟨.polynomial 30, [73, 42, 59, 79, 45, 66, 52], ⟨69, true, (264161/1000000)⟩⟩, ⟨.polynomial 31, [72, 14, 65, 10, 5, 67, 54], ⟨268, true, (131487/1000000)⟩⟩, ⟨.polynomial 34, [77, 65, 47, 9, 41, 34, 42], ⟨47, true, (237429/1000000)⟩⟩]
def state102 : List Endpoint := [⟨47, true, (237429/1000000)⟩, ⟨268, true, (131487/1000000)⟩, ⟨69, true, (264161/1000000)⟩, ⟨67, true, (214347/1000000)⟩, ⟨279, true, (233863/1000000)⟩, ⟨149, true, (41999/250000)⟩, ⟨129, true, (120739/1000000)⟩, ⟨248, true, (115783/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 112, [23, 25, 73, 76, 79, 1, 53], ⟨568, true, (33189/200000)⟩⟩, ⟨.polynomial 92, [13, 26, 70, 19, 33, 9, 35], ⟨256, true, (175401/1000000)⟩⟩, ⟨.polynomial 38, [84, 35, 11, 51, 41, 65, 40], ⟨79, true, (148153/1000000)⟩⟩, ⟨.polynomial 39, [71, 0, 81, 69, 83, 66, 61], ⟨789, true, (151111/1000000)⟩⟩, ⟨.polynomial 41, [21, 37, 74, 70, 76, 67, 58], ⟨379, true, (219659/1000000)⟩⟩, ⟨.polynomial 46, [5, 84, 15], ⟨45, true, (58219/125000)⟩⟩, ⟨.polynomial 47, [85, 9, 70], ⟨56, true, (400347/1000000)⟩⟩, ⟨.polynomial 49, [83, 9, 69], ⟨89, true, (450161/1000000)⟩⟩]
def state103 : List Endpoint := [⟨89, true, (450161/1000000)⟩, ⟨56, true, (400347/1000000)⟩, ⟨45, true, (58219/125000)⟩, ⟨379, true, (219659/1000000)⟩, ⟨789, true, (151111/1000000)⟩, ⟨79, true, (148153/1000000)⟩, ⟨256, true, (175401/1000000)⟩, ⟨568, true, (33189/200000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨89, true, (450161/1000000)⟩, ⟨56, true, (400347/1000000)⟩, ⟨45, true, (58219/125000)⟩, ⟨379, true, (219659/1000000)⟩, ⟨789, true, (151111/1000000)⟩, ⟨256, true, (175401/1000000)⟩, ⟨568, true, (33189/200000)⟩, ⟨47, true, (237429/1000000)⟩, ⟨279, true, (233863/1000000)⟩, ⟨149, true, (41999/250000)⟩, ⟨457, true, (135323/1000000)⟩, ⟨357, true, (102433/1000000)⟩, ⟨235, true, (7093/40000)⟩, ⟨28, true, (199323/1000000)⟩, ⟨569, true, (77019/250000)⟩, ⟨378, true, (352811/1000000)⟩, ⟨25, true, (242381/500000)⟩, ⟨24, true, (415701/1000000)⟩, ⟨27, true, (149381/500000)⟩, ⟨467, true, (34163/250000)⟩, ⟨267, true, (83527/500000)⟩, ⟨368, true, (134779/1000000)⟩, ⟨456, true, (11279/62500)⟩, ⟨247, false, (72239/125000)⟩, ⟨58, false, (10639/12500)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (12560068247/20000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 6, 7, 8, 12, 13, 18, 19, 20, 21, 22, 23, 31, 32, 35, 36, 37, 39, 48, 60, 65, 66, 69, 71, 72, 73, 74, 75, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 93, [35, 5, 22], ⟨245, true, (89773/200000)⟩⟩, ⟨.polynomial 52, [35, 9, 28], ⟨259, true, (419863/1000000)⟩⟩, ⟨.polynomial 121, [34, 23, 8], ⟨358, true, (98431/250000)⟩⟩, ⟨.polynomial 58, [13, 33, 30], ⟨459, true, (321323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [30, 38, 44, 22, 17, 28], ⟨78, false, (569521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [31, 39, 45, 23, 7, 4], ⟨457, true, (33861/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [31, 0, 46, 13, 44, 15, 35], ⟨179, true, (25777/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [31, 13, 44, 8, 51, 19, 43], ⟨236, true, (51107/500000)⟩⟩]
def state104 : List Endpoint := [⟨236, true, (51107/500000)⟩, ⟨179, true, (25777/250000)⟩, ⟨457, true, (33861/250000)⟩, ⟨78, false, (569521/1000000)⟩, ⟨459, true, (321323/1000000)⟩, ⟨358, true, (98431/250000)⟩, ⟨259, true, (419863/1000000)⟩, ⟨245, true, (89773/200000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [31, 27, 28, 43, 44, 41, 23], ⟨368, true, (134809/1000000)⟩⟩]
def state105 : List Endpoint := [⟨368, true, (134809/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-242381/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-419863/1000000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-98431/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((678677/1000000),[]), (1,[3, 12])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-51107/500000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-134809/1000000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-77019/250000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-33189/200000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-219659/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-233863/1000000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-102433/1000000),[])]
def factor23 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor31 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation33
def factor33 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (4,5,9,6) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[6, 13]), (1,[3, 6]), (1,[7, 12]), (-1,[7])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (8,7,9,1,0) true (102961609/100000000)
end CoordinateRelation35
def factor35 : Polynomial := [((-46009509/100000000),[5, 10]), ((46009509/100000000),[0, 10]), ((-102961609/100000000),[0, 8]), ((102961609/100000000),[5, 8])]
def factor36 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-415701/1000000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-450161/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (242381/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((242381/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (419863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((419863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (98431/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((98431/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (321323/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((321323/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨236, true, (51107/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((51107/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (134809/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((134809/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (77019/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((77019/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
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
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (33189/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((33189/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (219659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((219659/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (233863/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((233863/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (102433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((102433/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 8 7 9 1 0 true (3887/10000) (3211/10000) (3049/10000) (102961609/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (8,7,9) true (3887/10000) (151111/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨789, true, (151111/1000000)⟩) (by decide +kernel)))
      (square_floor hs (7,9,1) true (3211/10000) (25777/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨179, true, (25777/250000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨19, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨78, false, (569521/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,7,8)) ≤ (((569521/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,1,8)) :=
      Bracket.read_sound (b := (0,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨24, true, (415701/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((415701/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (450161/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((450161/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((64819/200000),(214307/500000)), ((14401/40000),(101257/250000)), ((138099/250000),(81381/125000)), ((1526/3125),(625239/1000000)), ((118211/200000),(81381/125000)), ((312831/500000),(410321/500000)), ((309527/500000),(197531/250000)), ((307101/1000000),(490477/1000000)), ((204339/500000),(589649/1000000)), ((313923/500000),(34429/40000)), ((916217/1000000),1), ((5233/25000),(148151/500000)), ((187293/1000000),(308389/1000000)), ((36943/50000),1)]

def box0 : Box := [((149411/1000000),(507203/1000000)), ((206753/1000000),(31089/62500)), ((25719/50000),(377437/500000)), ((85757/200000),(370093/500000)), ((138099/250000),(377437/500000)), ((85757/200000),(10639/12500)), ((598813/1000000),(211033/250000)), ((239843/1000000),(581061/1000000)), ((150407/500000),(651679/1000000)), ((307119/500000),(220/251)), ((862047/1000000),1), ((16967/100000),(226917/500000)), ((132533/1000000),(335011/1000000)), ((640619/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(149411/1000000)⟩, ⟨1,1,true,(206753/1000000)⟩, ⟨2,11,false,(230593/500000)⟩, ⟨3,11,false,(226917/500000)⟩, ⟨4,12,true,(132533/1000000)⟩, ⟨5,11,true,(16967/100000)⟩, ⟨6,4,true,(138099/250000)⟩, ⟨6,12,false,(335011/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((149411/1000000),(507203/1000000)), ((206753/1000000),(475139/1000000)), ((25719/50000),(81381/125000)), ((85757/200000),(625239/1000000)), ((138099/250000),(377437/500000)), ((85757/200000),(170113/200000)), ((598813/1000000),(39793/50000)), ((307101/1000000),(581061/1000000)), ((150407/500000),(651679/1000000)), ((307119/500000),(220/251)), ((457277/500000),1), ((16967/100000),(226917/500000)), ((132533/1000000),(335011/1000000)), ((40767/62500),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(81381/125000)⟩, ⟨7,10,true,(457277/500000)⟩, ⟨8,3,false,(625239/1000000)⟩, ⟨9,5,false,(170113/200000)⟩, ⟨9,13,true,(40767/62500)⟩, ⟨10,1,false,(475139/1000000)⟩, ⟨11,7,true,(307101/1000000)⟩, ⟨12,6,false,(39793/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((149411/1000000),(507203/1000000)), ((206753/1000000),(475139/1000000)), ((25719/50000),(81381/125000)), ((85757/200000),(625239/1000000)), ((138099/250000),(377437/500000)), ((85757/200000),(170113/200000)), ((598813/1000000),(197531/250000)), ((307101/1000000),(527873/1000000)), ((154349/500000),(321737/500000)), ((307119/500000),(34429/40000)), ((457277/500000),1), ((16967/100000),(393427/1000000)), ((132533/1000000),(41353/125000)), ((40767/62500),1)]
def cutGroup2 : List Cut := [⟨12,11,false,(393427/1000000)⟩, ⟨13,7,false,(527873/1000000)⟩, ⟨13,12,false,(41353/125000)⟩, ⟨14,9,false,(34429/40000)⟩, ⟨15,8,false,(321737/500000)⟩, ⟨16,6,false,(197531/250000)⟩, ⟨17,8,true,(60717/200000)⟩, ⟨18,8,true,(154349/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((149411/1000000),(507203/1000000)), ((206753/1000000),(475139/1000000)), ((138099/250000),(81381/125000)), ((85757/200000),(625239/1000000)), ((138099/250000),(81381/125000)), ((85757/200000),(170113/200000)), ((309527/500000),(197531/250000)), ((307101/1000000),(507467/1000000)), ((94183/250000),(311457/500000)), ((313923/500000),(34429/40000)), ((457277/500000),1), ((16967/100000),(393427/1000000)), ((132533/1000000),(41353/125000)), ((40767/62500),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(309527/500000)⟩, ⟨20,9,true,(313923/500000)⟩, ⟨21,8,true,(94183/250000)⟩, ⟨22,8,false,(637981/1000000)⟩, ⟨23,7,false,(507467/1000000)⟩, ⟨24,8,false,(311457/500000)⟩, ⟨25,2,true,(138099/250000)⟩, ⟨25,4,false,(81381/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5233/25000),(507203/1000000)), ((206753/1000000),(101257/250000)), ((138099/250000),(81381/125000)), ((85757/200000),(625239/1000000)), ((138099/250000),(81381/125000)), ((122609/250000),(410321/500000)), ((309527/500000),(197531/250000)), ((307101/1000000),(507467/1000000)), ((94183/250000),(311457/500000)), ((313923/500000),(34429/40000)), ((457277/500000),1), ((5233/25000),(393427/1000000)), ((152129/1000000),(41353/125000)), ((40767/62500),1)]
def cutGroup4 : List Cut := [⟨26,0,true,(5233/25000)⟩, ⟨26,1,false,(46769/100000)⟩, ⟨27,1,false,(51833/125000)⟩, ⟨27,11,true,(5233/25000)⟩, ⟨28,5,false,(410321/500000)⟩, ⟨29,5,true,(122609/250000)⟩, ⟨29,12,true,(152129/1000000)⟩, ⟨30,1,false,(101257/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64819/200000),(214307/500000)), ((206753/1000000),(101257/250000)), ((138099/250000),(81381/125000)), ((234479/500000),(625239/1000000)), ((138099/250000),(81381/125000)), ((122609/250000),(410321/500000)), ((309527/500000),(197531/250000)), ((307101/1000000),(490477/1000000)), ((204339/500000),(589649/1000000)), ((313923/500000),(34429/40000)), ((457277/500000),1), ((5233/25000),(393427/1000000)), ((152129/1000000),(308389/1000000)), ((40767/62500),1)]
def cutGroup5 : List Cut := [⟨30,3,true,(234479/500000)⟩, ⟨31,0,false,(214307/500000)⟩, ⟨32,8,false,(589649/1000000)⟩, ⟨33,12,false,(308389/1000000)⟩, ⟨34,7,false,(490477/1000000)⟩, ⟨35,8,true,(204339/500000)⟩, ⟨36,0,true,(273057/1000000)⟩, ⟨1,0,true,(64819/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64819/200000),(214307/500000)), ((14401/40000),(101257/250000)), ((138099/250000),(81381/125000)), ((1526/3125),(625239/1000000)), ((118211/200000),(81381/125000)), ((138427/250000),(410321/500000)), ((309527/500000),(197531/250000)), ((307101/1000000),(490477/1000000)), ((204339/500000),(589649/1000000)), ((313923/500000),(34429/40000)), ((916217/1000000),1), ((5233/25000),(148151/500000)), ((152129/1000000),(308389/1000000)), ((36943/50000),1)]
def cutGroup6 : List Cut := [⟨1,1,true,(14401/40000)⟩, ⟨1,4,true,(118211/200000)⟩, ⟨37,5,true,(138427/250000)⟩, ⟨2,3,true,(1526/3125)⟩, ⟨2,11,false,(346239/1000000)⟩, ⟨3,10,true,(916217/1000000)⟩, ⟨3,11,false,(148151/500000)⟩, ⟨38,13,true,(36943/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨4,5,true,(312831/500000)⟩, ⟨4,12,true,(187293/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor5.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor5 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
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
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  exact coordinate_false p hbox hs hstate105


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmpmmp
