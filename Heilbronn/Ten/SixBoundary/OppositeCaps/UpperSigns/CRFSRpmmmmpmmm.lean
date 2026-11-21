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

/-! The scalar contradiction of the CR/FS route Rpmmmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmpmmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb9
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb17 := (Bracket.fact (8,9,7) false) :: tb16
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

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1355188113/1968781250)⟩, ⟨149, false, (31657/55000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (143786283/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (1355188113/1968781250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((1355188113/1968781250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,1,9) false (332981149811/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((332981149811/605000000000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,8) true (143786283/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((143786283/251000000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,3,4,5,9⟩
def clause : Clause := [[(-1,[346, 569]), (-1,[356, 469]), (1,[369, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (-1,[569, 234]), (1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (1,[69, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 6 2 3 4 9
def clause : Clause := [[(-1,[234, 569]), (1,[349, 256]), (-1,[249, 356]), (-1,[239, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (-1,[349, 257]), (1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (1,[357, 249]), (-1,[257, 349]), (-1,[237, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 8 9 3 4 5 6
def clause : Clause := [[(-1,[345, 689]), (1,[456, 389]), (-1,[356, 489]), (-1,[346, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.2
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 72, 30], ⟨78, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [9, 55, 37], ⟨369, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [10, 55, 37], ⟨379, false, (46733/100000)⟩⟩, ⟨.polynomial 3, [85, 74, 83, 79, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [86, 64, 82, 69, 28], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [86, 62, 84, 65, 19], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [88, 54, 83, 70, 26], ⟨235, true, (115537/1000000)⟩⟩, ⟨.polynomial 7, [71, 58, 2, 59, 12], ⟨234, true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (21567/200000)⟩, ⟨235, true, (115537/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨379, false, (46733/100000)⟩, ⟨369, false, (46733/100000)⟩, ⟨78, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 44, 70, 59, 21], ⟨346, true, (107961/1000000)⟩⟩, ⟨.polynomial 9, [81, 67, 80, 68, 32], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [89, 49, 79, 73, 20], ⟨14, true, (118859/1000000)⟩⟩, ⟨.polynomial 11, [2, 42, 61, 47, 9], ⟨456, true, (4799/40000)⟩⟩, ⟨.polynomial 12, [65, 37, 57, 47, 9], ⟨478, true, (111043/1000000)⟩⟩, ⟨.polynomial 13, [9, 61, 84, 77, 25], ⟨38, true, (55607/500000)⟩⟩, ⟨.polynomial 14, [85, 42, 82, 4, 13], ⟨568, true, (22227/200000)⟩⟩, ⟨.polynomial 15, [9, 54, 84, 75, 33], ⟨129, true, (55607/500000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (55607/500000)⟩, ⟨568, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨478, true, (111043/1000000)⟩, ⟨456, true, (4799/40000)⟩, ⟨14, true, (118859/1000000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨346, true, (107961/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 55, 0, 67, 29], ⟨139, true, (60911/500000)⟩⟩, ⟨.polynomial 17, [77, 42, 72, 52, 18], ⟨279, true, (6573/50000)⟩⟩, ⟨.polynomial 18, [81, 90, 58, 98, 79, 91, 37], ⟨127, true, (33103/250000)⟩⟩, ⟨.polynomial 19, [69, 79, 50, 11, 66, 81, 34], ⟨369, true, (87373/500000)⟩⟩, ⟨.polynomial 20, [101, 70, 82, 97, 95, 13, 29], ⟨26, true, (132323/1000000)⟩⟩, ⟨.polynomial 21, [49, 98, 88, 71, 89, 70, 28], ⟨67, true, (128681/1000000)⟩⟩, ⟨.polynomial 22, [90, 69, 48, 99, 88, 72, 29], ⟨69, true, (79367/500000)⟩⟩, ⟨.polynomial 23, [85, 70, 59, 16, 83, 73, 32], ⟨269, true, (6663/31250)⟩⟩]
def state2 : List Endpoint := [⟨269, true, (6663/31250)⟩, ⟨69, true, (79367/500000)⟩, ⟨67, true, (128681/1000000)⟩, ⟨26, true, (132323/1000000)⟩, ⟨369, true, (87373/500000)⟩, ⟨127, true, (33103/250000)⟩, ⟨279, true, (6573/50000)⟩, ⟨139, true, (60911/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 64, 83, 13, 96, 87, 28], ⟨27, true, (132859/1000000)⟩⟩, ⟨.polynomial 25, [17, 56, 85, 75, 20, 13, 33], ⟨256, true, (3997/31250)⟩⟩, ⟨.polynomial 26, [18, 55, 77, 85, 21, 69, 39], ⟨357, true, (96333/1000000)⟩⟩, ⟨.polynomial 27, [16, 17, 67, 98, 97, 69, 27], ⟨47, true, (105773/1000000)⟩⟩, ⟨.polynomial 28, [20, 55, 88, 74, 23, 66, 36], ⟨267, true, (50299/500000)⟩⟩, ⟨.polynomial 29, [8, 104, 91], ⟨24, true, (318323/1000000)⟩⟩, ⟨.polynomial 30, [5, 102, 89], ⟨25, true, (318859/1000000)⟩⟩, ⟨.polynomial 31, [103, 9, 63], ⟨56, true, (314681/1000000)⟩⟩]
def state3 : List Endpoint := [⟨56, true, (314681/1000000)⟩, ⟨25, true, (318859/1000000)⟩, ⟨24, true, (318323/1000000)⟩, ⟨267, true, (50299/500000)⟩, ⟨47, true, (105773/1000000)⟩, ⟨357, true, (96333/1000000)⟩, ⟨256, true, (3997/31250)⟩, ⟨27, true, (132859/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [10, 100, 60], ⟨78, true, (314681/1000000)⟩⟩, ⟨.polynomial 33, [101, 10, 59], ⟨89, true, (172367/500000)⟩⟩, ⟨.polynomial 34, [96, 8, 22], ⟨245, true, (340879/1000000)⟩⟩, ⟨.polynomial 35, [97, 6, 73], ⟨247, true, (143299/500000)⟩⟩, ⟨.polynomial 36, [95, 17, 70], ⟨125, true, (79603/250000)⟩⟩, ⟨.polynomial 37, [11, 93, 22], ⟨258, true, (332039/1000000)⟩⟩, ⟨.polynomial 38, [97, 20, 67], ⟨259, true, (15873/50000)⟩⟩, ⟨.polynomial 39, [30, 89, 27], ⟨345, true, (40117/125000)⟩⟩]
def state4 : List Endpoint := [⟨345, true, (40117/125000)⟩, ⟨259, true, (15873/50000)⟩, ⟨258, true, (332039/1000000)⟩, ⟨125, true, (79603/250000)⟩, ⟨247, true, (143299/500000)⟩, ⟨245, true, (340879/1000000)⟩, ⟨89, true, (172367/500000)⟩, ⟨78, true, (314681/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [27, 75, 65], ⟨489, true, (297043/1000000)⟩⟩, ⟨.polynomial 41, [33], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 42, [86], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 43, [3], ⟨135, false, (84883/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [67, 103, 116, 19, 40, 61], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [68, 104, 117, 20, 69, 60], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [69, 105, 118, 21, 68, 58], ⟨278, false, (690287/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [70, 106, 119, 22, 118, 9], ⟨578, true, (34573/250000)⟩⟩]
def state5 : List Endpoint := [⟨578, true, (34573/250000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨135, false, (84883/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (297043/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨578, true, (34573/250000)⟩, ⟨278, false, (690287/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨135, false, (84883/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨489, true, (297043/1000000)⟩, ⟨345, true, (40117/125000)⟩, ⟨259, true, (15873/50000)⟩, ⟨125, true, (79603/250000)⟩, ⟨247, true, (143299/500000)⟩, ⟨245, true, (340879/1000000)⟩, ⟨89, true, (172367/500000)⟩, ⟨78, true, (314681/1000000)⟩, ⟨56, true, (314681/1000000)⟩, ⟨25, true, (318859/1000000)⟩, ⟨24, true, (318323/1000000)⟩, ⟨267, true, (50299/500000)⟩, ⟨47, true, (105773/1000000)⟩, ⟨357, true, (96333/1000000)⟩, ⟨256, true, (3997/31250)⟩, ⟨269, true, (6663/31250)⟩, ⟨67, true, (128681/1000000)⟩, ⟨369, true, (87373/500000)⟩, ⟨279, true, (6573/50000)⟩, ⟨139, true, (60911/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨568, true, (22227/200000)⟩, ⟨38, true, (55607/500000)⟩, ⟨14, true, (118859/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (115537/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 30, 31, 32, 33, 34, 37, 39, 40, 41, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 98, 99, 100, 104, 107, 108, 110, 111, 112, 116, 117, 119, 120, 122, 123, 125, 127, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 72, 86, 19, 84, 68, 62], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [50, 29, 84, 16, 92, 34, 83], ⟨236, true, (95391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [51, 2, 16, 88, 93, 35, 84], ⟨237, true, (101091/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [52, 3, 17, 89, 55, 43], ⟨378, false, (513031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [7, 62, 87, 27, 89, 4], ⟨568, true, (61793/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [7, 72, 23, 85, 87, 81, 78], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [51, 71, 28, 86, 96, 36, 90], ⟨16, true, (9929/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [52, 72, 29, 87, 54, 16], ⟨256, false, (90867/250000)⟩⟩]
def state6 : List Endpoint := [⟨256, false, (90867/250000)⟩, ⟨16, true, (9929/100000)⟩, ⟨368, true, (60987/500000)⟩, ⟨568, true, (61793/500000)⟩, ⟨378, false, (513031/1000000)⟩, ⟨237, true, (101091/1000000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨179, true, (118069/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [52, 67, 33, 86, 6, 82, 32], ⟨367, true, (103391/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [10, 67, 86, 27, 21, 81, 80], ⟨456, true, (25279/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [52, 0, 84, 41, 101, 27, 26], ⟨26, true, (17177/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [53, 1, 85, 42, 17, 92, 21], ⟨126, true, (49621/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [54, 2, 86, 43, 9, 23, 90], ⟨267, true, (126057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [55, 3, 87, 44, 47, 92, 22], ⟨269, true, (240717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,9, true⟩, [56, 4, 88, 45, 55, 84], ⟨469, false, (528839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [57, 5, 89, 46, 54, 51], ⟨569, false, (113573/200000)⟩⟩]
def state7 : List Endpoint := [⟨569, false, (113573/200000)⟩, ⟨469, false, (528839/1000000)⟩, ⟨269, true, (240717/1000000)⟩, ⟨267, true, (126057/1000000)⟩, ⟨126, true, (49621/250000)⟩, ⟨26, true, (17177/100000)⟩, ⟨456, true, (25279/200000)⟩, ⟨367, true, (103391/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [12, 74, 10, 7, 24, 88, 87], ⟨456, true, (134319/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [54, 80, 86, 89, 34, 33, 107], ⟨27, true, (1659/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 81, 87, 90, 106, 33, 11], ⟨67, true, (64917/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [56, 82, 88, 91, 51, 52, 25], ⟨237, true, (109079/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 77, 84, 87, 50, 13, 104], ⟨17, true, (98653/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 78, 85, 88, 102, 9, 48], ⟨127, true, (4541/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [7, 79, 86, 89, 101, 8], ⟨279, true, (20547/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [8, 80, 87, 90, 98, 47], ⟨379, true, (76387/500000)⟩⟩]
def state8 : List Endpoint := [⟨379, true, (76387/500000)⟩, ⟨279, true, (20547/125000)⟩, ⟨127, true, (4541/25000)⟩, ⟨17, true, (98653/1000000)⟩, ⟨237, true, (109079/1000000)⟩, ⟨67, true, (64917/500000)⟩, ⟨27, true, (1659/10000)⟩, ⟨456, true, (134319/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [8, 81, 83, 85, 95, 90, 31], ⟨478, true, (7901/62500)⟩⟩, ⟨.polynomial 44, [14, 113, 105], ⟨24, true, (35777/100000)⟩⟩, ⟨.polynomial 45, [8, 112, 104], ⟨25, true, (3519/10000)⟩⟩, ⟨.polynomial 46, [113, 8, 88], ⟨56, true, (157917/500000)⟩⟩, ⟨.polynomial 47, [9, 111, 86], ⟨78, true, (157917/500000)⟩⟩, ⟨.polynomial 48, [107, 7, 92], ⟨125, true, (9191/25000)⟩⟩, ⟨.polynomial 49, [51, 107, 25], ⟨258, true, (34449/100000)⟩⟩, ⟨.polynomial 50, [109, 8, 90], ⟨259, true, (43797/125000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (43797/125000)⟩, ⟨258, true, (34449/100000)⟩, ⟨125, true, (9191/25000)⟩, ⟨78, true, (157917/500000)⟩, ⟨56, true, (157917/500000)⟩, ⟨25, true, (3519/10000)⟩, ⟨24, true, (35777/100000)⟩, ⟨478, true, (7901/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨259, true, (43797/125000)⟩, ⟨258, true, (34449/100000)⟩, ⟨125, true, (9191/25000)⟩, ⟨78, true, (157917/500000)⟩, ⟨56, true, (157917/500000)⟩, ⟨25, true, (3519/10000)⟩, ⟨24, true, (35777/100000)⟩, ⟨478, true, (7901/62500)⟩, ⟨379, true, (76387/500000)⟩, ⟨279, true, (20547/125000)⟩, ⟨17, true, (98653/1000000)⟩, ⟨237, true, (109079/1000000)⟩, ⟨27, true, (1659/10000)⟩, ⟨456, true, (134319/1000000)⟩, ⟨269, true, (240717/1000000)⟩, ⟨267, true, (126057/1000000)⟩, ⟨367, true, (103391/1000000)⟩, ⟨256, false, (90867/250000)⟩, ⟨368, true, (60987/500000)⟩, ⟨568, true, (61793/500000)⟩, ⟨236, true, (95391/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨578, true, (34573/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨135, false, (84883/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨89, true, (172367/500000)⟩, ⟨357, true, (96333/1000000)⟩, ⟨369, true, (87373/500000)⟩, ⟨139, true, (60911/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨38, true, (55607/500000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 18, 19, 23, 24, 26, 27, 30, 31, 32, 34, 35, 36, 37, 38, 45, 52, 56, 58, 59, 61, 63, 64, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [34, 70, 13], ⟨345, true, (4191/12500)⟩⟩, ⟨.polynomial 52, [35, 17, 67], ⟨347, true, (9511/31250)⟩⟩, ⟨.polynomial 2, [42, 0, 65], ⟨379, false, (220989/500000)⟩⟩, ⟨.polynomial 53, [73, 21, 22], ⟨358, true, (1058/3125)⟩⟩, ⟨.polynomial 54, [33, 12, 62], ⟨359, true, (342107/1000000)⟩⟩, ⟨.polynomial 55, [21, 23, 62], ⟨378, true, (63673/200000)⟩⟩, ⟨.polynomial 56, [24, 36, 61], ⟨389, true, (9743/25000)⟩⟩, ⟨.polynomial 57, [74, 70, 28], ⟨149, true, (304069/1000000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (304069/1000000)⟩, ⟨389, true, (9743/25000)⟩, ⟨378, true, (63673/200000)⟩, ⟨359, true, (342107/1000000)⟩, ⟨358, true, (1058/3125)⟩, ⟨379, false, (220989/500000)⟩, ⟨347, true, (9511/31250)⟩, ⟨345, true, (4191/12500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [15, 71, 62], ⟨489, true, (9763/31250)⟩⟩, ⟨.polynomial 59, [31, 67, 63], ⟨589, true, (81073/250000)⟩⟩, ⟨.polynomial 3, [96, 90, 15, 43, 62], ⟨28, true, (118287/1000000)⟩⟩, ⟨.polynomial 5, [17, 43, 96, 85, 56], ⟨29, true, (14879/125000)⟩⟩, ⟨.polynomial 6, [98, 8, 96, 89, 63], ⟨235, true, (125319/1000000)⟩⟩, ⟨.polynomial 60, [48, 44, 40, 84, 39], ⟨239, true, (3813/31250)⟩⟩, ⟨.polynomial 7, [91, 85, 0, 86, 52], ⟨234, true, (3437/31250)⟩⟩, ⟨.polynomial 61, [59, 41, 0, 7, 86], ⟨124, false, (431203/500000)⟩⟩]
def state11 : List Endpoint := [⟨124, false, (431203/500000)⟩, ⟨234, true, (3437/31250)⟩, ⟨239, true, (3813/31250)⟩, ⟨235, true, (125319/1000000)⟩, ⟨29, true, (14879/125000)⟩, ⟨28, true, (118287/1000000)⟩, ⟨589, true, (81073/250000)⟩, ⟨489, true, (9763/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [1, 80, 91, 87, 60], ⟨346, true, (21729/200000)⟩⟩, ⟨.polynomial 9, [98, 18, 97, 90, 70], ⟨578, true, (13997/100000)⟩⟩, ⟨.polynomial 10, [103, 10, 97, 94, 60], ⟨14, true, (24619/200000)⟩⟩, ⟨.polynomial 12, [17, 73, 13, 82, 16], ⟨478, true, (13103/100000)⟩⟩, ⟨.polynomial 14, [100, 77, 98, 2, 44], ⟨568, true, (24767/200000)⟩⟩, ⟨.polynomial 15, [9, 13, 100, 95, 70], ⟨129, true, (120019/1000000)⟩⟩, ⟨.polynomial 16, [8, 14, 0, 93, 66], ⟨139, true, (137359/1000000)⟩⟩, ⟨.polynomial 19, [93, 97, 82, 8, 18, 98, 69], ⟨369, true, (4603/25000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (4603/25000)⟩, ⟨139, true, (137359/1000000)⟩, ⟨129, true, (120019/1000000)⟩, ⟨568, true, (24767/200000)⟩, ⟨478, true, (13103/100000)⟩, ⟨14, true, (24619/200000)⟩, ⟨578, true, (13997/100000)⟩, ⟨346, true, (21729/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [96, 38, 15, 44, 17, 99, 64], ⟨268, true, (1317/12500)⟩⟩, ⟨.polynomial 63, [6, 54, 92, 109, 35, 24, 50], ⟨47, true, (15537/125000)⟩⟩, ⟨.polynomial 21, [83, 110, 29, 96, 104, 55, 65], ⟨67, true, (135171/1000000)⟩⟩, ⟨.polynomial 22, [105, 22, 82, 111, 55, 97, 66], ⟨69, true, (5611/31250)⟩⟩, ⟨.polynomial 64, [15, 91, 101, 99, 39, 96, 72], ⟨357, true, (98507/1000000)⟩⟩, ⟨.polynomial 65, [115, 8, 106, 33, 18, 99, 46], ⟨38, true, (142763/1000000)⟩⟩, ⟨.polynomial 25, [15, 89, 104, 100, 16, 43, 70], ⟨256, true, (132983/1000000)⟩⟩, ⟨.polynomial 66, [30, 86, 101, 22, 14, 21, 69], ⟨456, true, (3459/25000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (3459/25000)⟩, ⟨256, true, (132983/1000000)⟩, ⟨38, true, (142763/1000000)⟩, ⟨357, true, (98507/1000000)⟩, ⟨69, true, (5611/31250)⟩, ⟨67, true, (135171/1000000)⟩, ⟨47, true, (15537/125000)⟩, ⟨268, true, (1317/12500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨456, true, (3459/25000)⟩, ⟨256, true, (132983/1000000)⟩, ⟨38, true, (142763/1000000)⟩, ⟨357, true, (98507/1000000)⟩, ⟨69, true, (5611/31250)⟩, ⟨67, true, (135171/1000000)⟩, ⟨47, true, (15537/125000)⟩, ⟨268, true, (1317/12500)⟩, ⟨369, true, (4603/25000)⟩, ⟨139, true, (137359/1000000)⟩, ⟨129, true, (120019/1000000)⟩, ⟨568, true, (24767/200000)⟩, ⟨478, true, (13103/100000)⟩, ⟨14, true, (24619/200000)⟩, ⟨346, true, (21729/200000)⟩, ⟨124, false, (431203/500000)⟩, ⟨234, true, (3437/31250)⟩, ⟨239, true, (3813/31250)⟩, ⟨235, true, (125319/1000000)⟩, ⟨28, true, (118287/1000000)⟩, ⟨489, true, (9763/31250)⟩, ⟨149, true, (304069/1000000)⟩, ⟨378, true, (63673/200000)⟩, ⟨347, true, (9511/31250)⟩, ⟨259, true, (43797/125000)⟩, ⟨125, true, (9191/25000)⟩, ⟨25, true, (3519/10000)⟩, ⟨24, true, (35777/100000)⟩, ⟨279, true, (20547/125000)⟩, ⟨237, true, (109079/1000000)⟩, ⟨27, true, (1659/10000)⟩, ⟨269, true, (240717/1000000)⟩, ⟨267, true, (126057/1000000)⟩, ⟨367, true, (103391/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 26, 30, 32, 34, 37, 38, 41, 43, 44, 46, 47, 48, 55, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [14, 53, 33, 20, 23, 54, 38], ⟨467, true, (102477/1000000)⟩⟩, ⟨.polynomial 31, [79, 6, 60], ⟨56, true, (321171/1000000)⟩⟩, ⟨.polynomial 32, [7, 77, 58], ⟨78, true, (321171/1000000)⟩⟩, ⟨.polynomial 33, [78, 7, 57], ⟨89, true, (22847/62500)⟩⟩, ⟨.polynomial 37, [5, 11, 15], ⟨258, true, (181089/500000)⟩⟩, ⟨.polynomial 68, [37, 12, 61], ⟨278, true, (324417/1000000)⟩⟩, ⟨.polynomial 39, [20, 73, 6], ⟨345, true, (68001/200000)⟩⟩, ⟨.polynomial 69, [6, 69, 62], ⟨469, true, (288477/1000000)⟩⟩]
def state14 : List Endpoint := [⟨469, true, (288477/1000000)⟩, ⟨345, true, (68001/200000)⟩, ⟨278, true, (324417/1000000)⟩, ⟨258, true, (181089/500000)⟩, ⟨89, true, (22847/62500)⟩, ⟨78, true, (321171/1000000)⟩, ⟨56, true, (321171/1000000)⟩, ⟨467, true, (102477/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [20, 70, 61], ⟨489, true, (31703/100000)⟩⟩, ⟨.polynomial 70, [1, 45], ⟨146, true, (126167/1000000)⟩⟩, ⟨.polynomial 41, [26], ⟨123, true, (3437/31250)⟩⟩, ⟨.polynomial 43, [4], ⟨135, false, (131999/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [64, 82, 90, 42, 31, 59], ⟨78, false, (624279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [65, 83, 91, 43, 90, 8], ⟨578, true, (71177/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 80, 92, 20, 90, 35, 74], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 26, 90, 13, 98, 33, 89], ⟨236, true, (96429/1000000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (96429/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨578, true, (71177/500000)⟩, ⟨78, false, (624279/1000000)⟩, ⟨135, false, (131999/200000)⟩, ⟨123, true, (3437/31250)⟩, ⟨146, true, (126167/1000000)⟩, ⟨489, true, (31703/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 72, 91, 21, 93, 2], ⟨568, true, (124593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 16, 49, 89, 91, 86, 39], ⟨368, true, (128107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [62, 10, 49, 90, 100, 31, 94], ⟨16, true, (20253/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [63, 11, 50, 91, 64, 43], ⟨256, false, (70503/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [64, 12, 51, 92, 36, 88], ⟨346, true, (21967/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [64, 78, 49, 91, 5, 88, 29], ⟨367, true, (104677/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [63, 22, 89, 1, 105, 49, 48], ⟨26, true, (5787/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [64, 23, 90, 2, 12, 96, 48], ⟨126, true, (41991/200000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (41991/200000)⟩, ⟨26, true, (5787/31250)⟩, ⟨367, true, (104677/1000000)⟩, ⟨346, true, (21967/200000)⟩, ⟨256, false, (70503/200000)⟩, ⟨16, true, (20253/200000)⟩, ⟨368, true, (128107/1000000)⟩, ⟨568, true, (124593/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [65, 24, 91, 3, 41, 95, 48], ⟨269, true, (258011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,9, true⟩, [66, 25, 92, 4, 65, 90], ⟨469, false, (131451/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [65, 9, 8, 93, 55, 96, 20], ⟨267, true, (133871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [64, 88, 91, 93, 54, 53, 109], ⟨27, true, (44403/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [65, 89, 92, 94, 44, 46, 17], ⟨237, true, (112461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 84, 91, 28, 42, 10, 105], ⟨17, true, (12473/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 85, 92, 29, 103, 6, 40], ⟨127, true, (37953/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [5, 86, 93, 30, 99, 39], ⟨379, true, (77657/500000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (77657/500000)⟩, ⟨127, true, (37953/200000)⟩, ⟨17, true, (12473/125000)⟩, ⟨237, true, (112461/1000000)⟩, ⟨27, true, (44403/250000)⟩, ⟨267, true, (133871/1000000)⟩, ⟨469, false, (131451/250000)⟩, ⟨269, true, (258011/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [9, 112, 104], ⟨24, true, (23199/62500)⟩⟩, ⟨.polynomial 45, [5, 111, 103], ⟨25, true, (90903/250000)⟩⟩, ⟨.polynomial 71, [106, 10, 24], ⟨124, true, (214561/500000)⟩⟩, ⟨.polynomial 72, [79, 107, 10], ⟨469, false, (131371/250000)⟩⟩, ⟨.polynomial 48, [106, 5, 97], ⟨125, true, (75153/200000)⟩⟩, ⟨.polynomial 49, [38, 44, 20], ⟨258, true, (45367/125000)⟩⟩, ⟨.polynomial 51, [17, 105, 38], ⟨345, true, (68239/200000)⟩⟩, ⟨.polynomial 52, [18, 17, 38], ⟨347, true, (316989/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (316989/1000000)⟩, ⟨345, true, (68239/200000)⟩, ⟨258, true, (45367/125000)⟩, ⟨125, true, (75153/200000)⟩, ⟨469, false, (131371/250000)⟩, ⟨124, true, (214561/500000)⟩, ⟨25, true, (90903/250000)⟩, ⟨24, true, (23199/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, true, (316989/1000000)⟩, ⟨345, true, (68239/200000)⟩, ⟨258, true, (45367/125000)⟩, ⟨125, true, (75153/200000)⟩, ⟨469, false, (131371/250000)⟩, ⟨124, true, (214561/500000)⟩, ⟨25, true, (90903/250000)⟩, ⟨24, true, (23199/62500)⟩, ⟨379, true, (77657/500000)⟩, ⟨17, true, (12473/125000)⟩, ⟨237, true, (112461/1000000)⟩, ⟨27, true, (44403/250000)⟩, ⟨267, true, (133871/1000000)⟩, ⟨269, true, (258011/1000000)⟩, ⟨367, true, (104677/1000000)⟩, ⟨256, false, (70503/200000)⟩, ⟨368, true, (128107/1000000)⟩, ⟨568, true, (124593/1000000)⟩, ⟨236, true, (96429/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨578, true, (71177/500000)⟩, ⟨78, false, (624279/1000000)⟩, ⟨135, false, (131999/200000)⟩, ⟨123, true, (3437/31250)⟩, ⟨489, true, (31703/100000)⟩, ⟨469, true, (288477/1000000)⟩, ⟨89, true, (22847/62500)⟩, ⟨78, true, (321171/1000000)⟩, ⟨56, true, (321171/1000000)⟩, ⟨456, true, (3459/25000)⟩, ⟨38, true, (142763/1000000)⟩, ⟨357, true, (98507/1000000)⟩, ⟨369, true, (4603/25000)⟩, ⟨139, true, (137359/1000000)⟩, ⟨129, true, (120019/1000000)⟩, ⟨124, false, (431203/500000)⟩, ⟨234, true, (3437/31250)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 36, 37, 38, 40, 42, 43, 48, 49, 50, 55, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 2, [43, 0, 65], ⟨379, false, (429341/1000000)⟩⟩, ⟨.polynomial 53, [71, 17, 18], ⟨358, true, (3457/10000)⟩⟩, ⟨.polynomial 54, [33, 10, 62], ⟨359, true, (346821/1000000)⟩⟩, ⟨.polynomial 55, [17, 19, 62], ⟨378, true, (40723/125000)⟩⟩, ⟨.polynomial 56, [20, 36, 61], ⟨389, true, (405227/1000000)⟩⟩, ⟨.polynomial 57, [72, 70, 24], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 59, [26, 66, 62], ⟨589, true, (164177/500000)⟩⟩, ⟨.polynomial 3, [92, 86, 13, 37, 61], ⟨28, true, (132861/1000000)⟩⟩]
def state19 : List Endpoint := [⟨28, true, (132861/1000000)⟩, ⟨589, true, (164177/500000)⟩, ⟨149, true, (38431/125000)⟩, ⟨389, true, (405227/1000000)⟩, ⟨378, true, (40723/125000)⟩, ⟨359, true, (346821/1000000)⟩, ⟨358, true, (3457/10000)⟩, ⟨379, false, (429341/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [15, 42, 92, 82, 43], ⟨29, true, (3953/31250)⟩⟩, ⟨.polynomial 6, [94, 7, 92, 85, 62], ⟨235, true, (31623/250000)⟩⟩, ⟨.polynomial 60, [46, 43, 33, 81, 48], ⟨239, true, (63409/500000)⟩⟩, ⟨.polynomial 7, [87, 82, 0, 83, 52], ⟨234, true, (110631/1000000)⟩⟩, ⟨.polynomial 61, [59, 50, 0, 6, 83], ⟨124, false, (53849/62500)⟩⟩, ⟨.polynomial 8, [1, 38, 88, 84, 60], ⟨346, true, (3439/31250)⟩⟩, ⟨.polynomial 9, [94, 16, 93, 87, 69], ⟨578, true, (17807/125000)⟩⟩, ⟨.polynomial 10, [99, 9, 93, 20, 60], ⟨14, true, (6223/50000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (6223/50000)⟩, ⟨578, true, (17807/125000)⟩, ⟨346, true, (3439/31250)⟩, ⟨124, false, (53849/62500)⟩, ⟨234, true, (110631/1000000)⟩, ⟨239, true, (63409/500000)⟩, ⟨235, true, (31623/250000)⟩, ⟨29, true, (3953/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 12, [16, 72, 12, 81, 15], ⟨478, true, (139231/1000000)⟩⟩, ⟨.polynomial 14, [96, 76, 94, 2, 38], ⟨568, true, (1947/15625)⟩⟩, ⟨.polynomial 15, [9, 12, 96, 92, 69], ⟨129, true, (3851/31250)⟩⟩, ⟨.polynomial 16, [8, 13, 0, 90, 66], ⟨139, true, (142057/1000000)⟩⟩, ⟨.polynomial 73, [94, 78, 33, 85, 24], ⟨279, true, (84243/500000)⟩⟩, ⟨.polynomial 74, [104, 96, 91, 28, 49, 9, 69], ⟨36, true, (19841/125000)⟩⟩, ⟨.polynomial 19, [92, 96, 83, 10, 19, 97, 70], ⟨369, true, (185017/1000000)⟩⟩, ⟨.polynomial 62, [95, 36, 47, 41, 18, 98, 66], ⟨268, true, (109911/1000000)⟩⟩]
def state21 : List Endpoint := [⟨268, true, (109911/1000000)⟩, ⟨369, true, (185017/1000000)⟩, ⟨36, true, (19841/125000)⟩, ⟨279, true, (84243/500000)⟩, ⟨139, true, (142057/1000000)⟩, ⟨129, true, (3851/31250)⟩, ⟨568, true, (1947/15625)⟩, ⟨478, true, (139231/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [8, 55, 91, 107, 33, 25, 46], ⟨47, true, (25993/200000)⟩⟩, ⟨.polynomial 21, [84, 108, 52, 95, 102, 56, 67], ⟨67, true, (27277/200000)⟩⟩, ⟨.polynomial 22, [103, 23, 83, 109, 52, 96, 68], ⟨69, true, (183677/1000000)⟩⟩, ⟨.polynomial 64, [17, 92, 100, 98, 37, 95, 74], ⟨357, true, (9899/100000)⟩⟩, ⟨.polynomial 65, [113, 10, 104, 56, 20, 98, 43], ⟨38, true, (30531/200000)⟩⟩, ⟨.polynomial 25, [17, 90, 103, 99, 18, 58, 72], ⟨256, true, (134577/1000000)⟩⟩, ⟨.polynomial 66, [31, 87, 100, 54, 16, 23, 71], ⟨456, true, (70543/500000)⟩⟩, ⟨.polynomial 67, [17, 87, 45, 55, 31, 88, 72], ⟨467, true, (26413/250000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (26413/250000)⟩, ⟨456, true, (70543/500000)⟩, ⟨256, true, (134577/1000000)⟩, ⟨38, true, (30531/200000)⟩, ⟨357, true, (9899/100000)⟩, ⟨69, true, (183677/1000000)⟩, ⟨67, true, (27277/200000)⟩, ⟨47, true, (25993/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨467, true, (26413/250000)⟩, ⟨456, true, (70543/500000)⟩, ⟨256, true, (134577/1000000)⟩, ⟨38, true, (30531/200000)⟩, ⟨357, true, (9899/100000)⟩, ⟨69, true, (183677/1000000)⟩, ⟨67, true, (27277/200000)⟩, ⟨47, true, (25993/200000)⟩, ⟨268, true, (109911/1000000)⟩, ⟨369, true, (185017/1000000)⟩, ⟨36, true, (19841/125000)⟩, ⟨279, true, (84243/500000)⟩, ⟨139, true, (142057/1000000)⟩, ⟨129, true, (3851/31250)⟩, ⟨568, true, (1947/15625)⟩, ⟨478, true, (139231/1000000)⟩, ⟨14, true, (6223/50000)⟩, ⟨346, true, (3439/31250)⟩, ⟨124, false, (53849/62500)⟩, ⟨234, true, (110631/1000000)⟩, ⟨239, true, (63409/500000)⟩, ⟨28, true, (132861/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨378, true, (40723/125000)⟩, ⟨125, true, (75153/200000)⟩, ⟨124, true, (214561/500000)⟩, ⟨25, true, (90903/250000)⟩, ⟨24, true, (23199/62500)⟩, ⟨237, true, (112461/1000000)⟩, ⟨27, true, (44403/250000)⟩, ⟨267, true, (133871/1000000)⟩, ⟨269, true, (258011/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 26, 28, 35, 37, 38, 39, 42, 43, 44, 45, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [75, 6, 57], ⟨56, true, (64477/200000)⟩⟩, ⟨.polynomial 32, [7, 73, 55], ⟨78, true, (64477/200000)⟩⟩, ⟨.polynomial 35, [72, 32, 2], ⟨247, true, (332523/1000000)⟩⟩, ⟨.polynomial 37, [5, 11, 17], ⟨258, true, (46137/125000)⟩⟩, ⟨.polynomial 38, [72, 15, 59], ⟨259, true, (177243/500000)⟩⟩, ⟨.polynomial 68, [35, 13, 59], ⟨278, true, (168391/500000)⟩⟩, ⟨.polynomial 39, [23, 71, 7], ⟨345, true, (172067/500000)⟩⟩, ⟨.polynomial 69, [7, 67, 60], ⟨469, true, (72913/250000)⟩⟩]
def state23 : List Endpoint := [⟨469, true, (72913/250000)⟩, ⟨345, true, (172067/500000)⟩, ⟨278, true, (168391/500000)⟩, ⟨259, true, (177243/500000)⟩, ⟨258, true, (46137/125000)⟩, ⟨247, true, (332523/1000000)⟩, ⟨78, true, (64477/200000)⟩, ⟨56, true, (64477/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [23, 68, 59], ⟨489, true, (325231/1000000)⟩⟩, ⟨.polynomial 70, [1, 43], ⟨146, true, (31889/250000)⟩⟩, ⟨.polynomial 41, [29], ⟨123, true, (110631/1000000)⟩⟩, ⟨.polynomial 43, [4], ⟨135, false, (327933/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [62, 80, 87, 41, 33, 57], ⟨78, false, (124463/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 81, 88, 42, 87, 9], ⟨578, true, (71643/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [61, 78, 89, 21, 87, 36, 72], ⟨179, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 69, 87, 21, 89, 1], ⟨568, true, (1001/8000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (1001/8000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨578, true, (71643/500000)⟩, ⟨78, false, (124463/200000)⟩, ⟨135, false, (327933/500000)⟩, ⟨123, true, (110631/1000000)⟩, ⟨146, true, (31889/250000)⟩, ⟨489, true, (325231/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 68, 21, 88, 96, 87, 36], ⟨236, true, (24147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 17, 47, 87, 88, 84, 40], ⟨368, true, (64631/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 10, 49, 88, 97, 34, 91], ⟨16, true, (5113/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [61, 11, 50, 89, 62, 14], ⟨256, false, (349579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [62, 12, 51, 90, 39, 86], ⟨346, true, (6903/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [63, 81, 32, 18, 41, 59], ⟨379, false, (209197/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [63, 77, 33, 90, 5, 87, 31], ⟨367, true, (104807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [62, 24, 88, 2, 103, 50, 49], ⟨26, true, (1519/8000)⟩⟩]
def state25 : List Endpoint := [⟨26, true, (1519/8000)⟩, ⟨367, true, (104807/1000000)⟩, ⟨379, false, (209197/500000)⟩, ⟨346, true, (6903/62500)⟩, ⟨256, false, (349579/1000000)⟩, ⟨16, true, (5113/50000)⟩, ⟨368, true, (64631/500000)⟩, ⟨236, true, (24147/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [63, 25, 89, 3, 13, 49, 48], ⟨126, true, (212967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [64, 26, 90, 4, 45, 94, 20], ⟨269, true, (262147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,9, true⟩, [65, 27, 91, 5, 64, 89], ⟨469, false, (524811/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [64, 11, 9, 92, 55, 95, 21], ⟨267, true, (136619/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 87, 90, 92, 55, 54, 107], ⟨27, true, (22709/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [63, 14, 89, 91, 48, 18, 49], ⟨237, true, (56623/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 83, 90, 30, 46, 11, 103], ⟨17, true, (20043/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 84, 91, 31, 56, 6, 44], ⟨127, true, (193339/1000000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (193339/1000000)⟩, ⟨17, true, (20043/200000)⟩, ⟨237, true, (56623/500000)⟩, ⟨27, true, (22709/125000)⟩, ⟨267, true, (136619/1000000)⟩, ⟨469, false, (524811/1000000)⟩, ⟨269, true, (262147/1000000)⟩, ⟨126, true, (212967/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [5, 85, 92, 32, 98, 41], ⟨379, true, (155767/1000000)⟩⟩, ⟨.polynomial 44, [9, 110, 103], ⟨24, true, (3007/8000)⟩⟩, ⟨.polynomial 45, [5, 109, 102], ⟨25, true, (45959/125000)⟩⟩, ⟨.polynomial 71, [105, 10, 25], ⟨124, true, (433523/1000000)⟩⟩, ⟨.polynomial 72, [78, 106, 10], ⟨469, false, (130337/250000)⟩⟩, ⟨.polynomial 48, [105, 5, 96], ⟨125, true, (379339/1000000)⟩⟩, ⟨.polynomial 49, [40, 46, 22], ⟨258, true, (369613/1000000)⟩⟩, ⟨.polynomial 51, [18, 104, 40], ⟨345, true, (172267/500000)⟩⟩]
def state27 : List Endpoint := [⟨345, true, (172267/500000)⟩, ⟨258, true, (369613/1000000)⟩, ⟨125, true, (379339/1000000)⟩, ⟨469, false, (130337/250000)⟩, ⟨124, true, (433523/1000000)⟩, ⟨25, true, (45959/125000)⟩, ⟨24, true, (3007/8000)⟩, ⟨379, true, (155767/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨345, true, (172267/500000)⟩, ⟨258, true, (369613/1000000)⟩, ⟨125, true, (379339/1000000)⟩, ⟨469, false, (130337/250000)⟩, ⟨124, true, (433523/1000000)⟩, ⟨25, true, (45959/125000)⟩, ⟨24, true, (3007/8000)⟩, ⟨379, true, (155767/1000000)⟩, ⟨17, true, (20043/200000)⟩, ⟨237, true, (56623/500000)⟩, ⟨27, true, (22709/125000)⟩, ⟨267, true, (136619/1000000)⟩, ⟨269, true, (262147/1000000)⟩, ⟨367, true, (104807/1000000)⟩, ⟨379, false, (209197/500000)⟩, ⟨346, true, (6903/62500)⟩, ⟨256, false, (349579/1000000)⟩, ⟨16, true, (5113/50000)⟩, ⟨368, true, (64631/500000)⟩, ⟨236, true, (24147/250000)⟩, ⟨568, true, (1001/8000)⟩, ⟨179, true, (121903/1000000)⟩, ⟨578, true, (71643/500000)⟩, ⟨78, false, (124463/200000)⟩, ⟨135, false, (327933/500000)⟩, ⟨123, true, (110631/1000000)⟩, ⟨489, true, (325231/1000000)⟩, ⟨469, true, (72913/250000)⟩, ⟨78, true, (64477/200000)⟩, ⟨56, true, (64477/200000)⟩, ⟨467, true, (26413/250000)⟩, ⟨456, true, (70543/500000)⟩, ⟨38, true, (30531/200000)⟩, ⟨357, true, (9899/100000)⟩, ⟨369, true, (185017/1000000)⟩, ⟨36, true, (19841/125000)⟩, ⟨139, true, (142057/1000000)⟩, ⟨129, true, (3851/31250)⟩, ⟨124, false, (53849/62500)⟩, ⟨234, true, (110631/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 38, 39, 40, 41, 43, 44, 49, 50, 52, 53, 58, 59, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [15, 13, 30], ⟨347, true, (320907/1000000)⟩⟩, ⟨.polynomial 53, [73, 19, 21], ⟨358, true, (347387/1000000)⟩⟩, ⟨.polynomial 54, [35, 9, 64], ⟨359, true, (347757/1000000)⟩⟩, ⟨.polynomial 55, [16, 21, 64], ⟨378, true, (327069/1000000)⟩⟩, ⟨.polynomial 56, [22, 38, 63], ⟨389, true, (407279/1000000)⟩⟩, ⟨.polynomial 57, [74, 72, 26], ⟨149, true, (307903/1000000)⟩⟩, ⟨.polynomial 59, [28, 68, 64], ⟨589, true, (164643/500000)⟩⟩, ⟨.polynomial 3, [94, 88, 12, 39, 63], ⟨28, true, (17209/125000)⟩⟩]
def state28 : List Endpoint := [⟨28, true, (17209/125000)⟩, ⟨589, true, (164643/500000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨389, true, (407279/1000000)⟩, ⟨378, true, (327069/1000000)⟩, ⟨359, true, (347757/1000000)⟩, ⟨358, true, (347387/1000000)⟩, ⟨347, true, (320907/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 5, [14, 45, 94, 84, 46], ⟨29, true, (4021/31250)⟩⟩, ⟨.polynomial 6, [96, 7, 94, 87, 64], ⟨235, true, (126769/1000000)⟩⟩, ⟨.polynomial 60, [49, 46, 35, 83, 51], ⟨239, true, (25657/200000)⟩⟩, ⟨.polynomial 7, [89, 84, 0, 85, 54], ⟨234, true, (110829/1000000)⟩⟩, ⟨.polynomial 61, [61, 53, 0, 6, 85], ⟨124, false, (53839/62500)⟩⟩, ⟨.polynomial 8, [1, 40, 90, 86, 62], ⟨346, true, (55257/500000)⟩⟩, ⟨.polynomial 9, [96, 15, 95, 89, 71], ⟨578, true, (35839/250000)⟩⟩, ⟨.polynomial 10, [101, 9, 95, 19, 62], ⟨14, true, (125281/1000000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (125281/1000000)⟩, ⟨578, true, (35839/250000)⟩, ⟨346, true, (55257/500000)⟩, ⟨124, false, (53839/62500)⟩, ⟨234, true, (110829/1000000)⟩, ⟨239, true, (25657/200000)⟩, ⟨235, true, (126769/1000000)⟩, ⟨29, true, (4021/31250)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [15, 74, 12, 83, 30], ⟨478, true, (144031/1000000)⟩⟩, ⟨.polynomial 14, [98, 78, 96, 2, 40], ⟨568, true, (7821/62500)⟩⟩, ⟨.polynomial 15, [9, 12, 98, 94, 71], ⟨129, true, (124099/1000000)⟩⟩, ⟨.polynomial 16, [8, 13, 0, 92, 68], ⟨139, true, (5733/40000)⟩⟩, ⟨.polynomial 73, [96, 80, 32, 87, 23], ⟨279, true, (170561/1000000)⟩⟩, ⟨.polynomial 75, [15, 56, 1, 105, 94, 38, 62], ⟨69, true, (92351/500000)⟩⟩, ⟨.polynomial 74, [107, 99, 94, 28, 51, 10, 72], ⟨36, true, (159647/1000000)⟩⟩, ⟨.polynomial 19, [95, 99, 86, 11, 20, 100, 73], ⟨369, true, (23153/125000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (23153/125000)⟩, ⟨36, true, (159647/1000000)⟩, ⟨69, true, (92351/500000)⟩, ⟨279, true, (170561/1000000)⟩, ⟨139, true, (5733/40000)⟩, ⟨129, true, (124099/1000000)⟩, ⟨568, true, (7821/62500)⟩, ⟨478, true, (144031/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 62, [98, 36, 50, 43, 19, 101, 69], ⟨268, true, (111601/1000000)⟩⟩, ⟨.polynomial 63, [9, 58, 94, 110, 33, 25, 49], ⟨47, true, (65867/500000)⟩⟩, ⟨.polynomial 21, [87, 111, 54, 98, 105, 59, 70], ⟨67, true, (136659/1000000)⟩⟩, ⟨.polynomial 64, [17, 94, 102, 100, 36, 97, 76], ⟨357, true, (99103/1000000)⟩⟩, ⟨.polynomial 65, [115, 10, 106, 57, 20, 100, 44], ⟨38, true, (155681/1000000)⟩⟩, ⟨.polynomial 25, [17, 92, 105, 101, 18, 60, 74], ⟨256, true, (135301/1000000)⟩⟩, ⟨.polynomial 66, [30, 89, 102, 56, 16, 23, 73], ⟨456, true, (35753/250000)⟩⟩, ⟨.polynomial 67, [17, 89, 44, 57, 30, 90, 74], ⟨467, true, (26887/250000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (26887/250000)⟩, ⟨456, true, (35753/250000)⟩, ⟨256, true, (135301/1000000)⟩, ⟨38, true, (155681/1000000)⟩, ⟨357, true, (99103/1000000)⟩, ⟨67, true, (136659/1000000)⟩, ⟨47, true, (65867/500000)⟩, ⟨268, true, (111601/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨467, true, (26887/250000)⟩, ⟨456, true, (35753/250000)⟩, ⟨256, true, (135301/1000000)⟩, ⟨38, true, (155681/1000000)⟩, ⟨357, true, (99103/1000000)⟩, ⟨67, true, (136659/1000000)⟩, ⟨47, true, (65867/500000)⟩, ⟨268, true, (111601/1000000)⟩, ⟨369, true, (23153/125000)⟩, ⟨36, true, (159647/1000000)⟩, ⟨69, true, (92351/500000)⟩, ⟨279, true, (170561/1000000)⟩, ⟨139, true, (5733/40000)⟩, ⟨129, true, (124099/1000000)⟩, ⟨568, true, (7821/62500)⟩, ⟨478, true, (144031/1000000)⟩, ⟨14, true, (125281/1000000)⟩, ⟨346, true, (55257/500000)⟩, ⟨124, false, (53839/62500)⟩, ⟨234, true, (110829/1000000)⟩, ⟨239, true, (25657/200000)⟩, ⟨29, true, (4021/31250)⟩, ⟨28, true, (17209/125000)⟩, ⟨149, true, (307903/1000000)⟩, ⟨378, true, (327069/1000000)⟩, ⟨125, true, (379339/1000000)⟩, ⟨469, false, (130337/250000)⟩, ⟨124, true, (433523/1000000)⟩, ⟨25, true, (45959/125000)⟩, ⟨24, true, (3007/8000)⟩, ⟨237, true, (56623/500000)⟩, ⟨27, true, (22709/125000)⟩, ⟨267, true, (136619/1000000)⟩, ⟨269, true, (262147/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 28, 34, 35, 36, 37, 38, 41, 42, 43, 44, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 31, [76, 5, 58], ⟨56, true, (322659/1000000)⟩⟩, ⟨.polynomial 32, [6, 74, 56], ⟨78, true, (322659/1000000)⟩⟩, ⟨.polynomial 35, [73, 34, 2], ⟨247, true, (337167/1000000)⟩⟩, ⟨.polynomial 37, [5, 10, 17], ⟨258, true, (186019/500000)⟩⟩, ⟨.polynomial 38, [73, 15, 60], ⟨259, true, (356561/1000000)⟩⟩, ⟨.polynomial 68, [37, 12, 60], ⟨278, true, (17061/50000)⟩⟩, ⟨.polynomial 39, [23, 72, 7], ⟨345, true, (173263/500000)⟩⟩, ⟨.polynomial 69, [7, 68, 61], ⟨469, true, (73387/250000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (73387/250000)⟩, ⟨345, true, (173263/500000)⟩, ⟨278, true, (17061/50000)⟩, ⟨259, true, (356561/1000000)⟩, ⟨258, true, (186019/500000)⟩, ⟨247, true, (337167/1000000)⟩, ⟨78, true, (322659/1000000)⟩, ⟨56, true, (322659/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 40, [23, 69, 60], ⟨489, true, (330031/1000000)⟩⟩, ⟨.polynomial 70, [1, 45], ⟨146, true, (25677/200000)⟩⟩, ⟨.polynomial 41, [29], ⟨123, true, (110829/1000000)⟩⟩, ⟨.polynomial 43, [4], ⟨135, false, (326737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [63, 81, 88, 43, 34, 58], ⟨78, false, (310833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [64, 82, 89, 44, 88, 9], ⟨578, true, (143683/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 79, 90, 20, 88, 37, 73], ⟨179, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 70, 88, 20, 90, 1], ⟨568, true, (25063/200000)⟩⟩]
def state33 : List Endpoint := [⟨568, true, (25063/200000)⟩, ⟨179, true, (24393/200000)⟩, ⟨578, true, (143683/1000000)⟩, ⟨78, false, (310833/500000)⟩, ⟨135, false, (326737/500000)⟩, ⟨123, true, (110829/1000000)⟩, ⟨146, true, (25677/200000)⟩, ⟨489, true, (330031/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 69, 26, 89, 97, 88, 36], ⟨236, true, (96743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 17, 49, 88, 89, 85, 41], ⟨368, true, (129463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 10, 51, 89, 98, 34, 92], ⟨16, true, (51327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [62, 11, 52, 90, 63, 14], ⟨256, false, (347867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [63, 12, 53, 91, 39, 87], ⟨346, true, (55377/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [64, 82, 32, 18, 41, 60], ⟨379, false, (413791/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [64, 78, 33, 91, 5, 88, 30], ⟨367, true, (26213/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [63, 24, 89, 2, 104, 52, 51], ⟨26, true, (95779/500000)⟩⟩]
def state34 : List Endpoint := [⟨26, true, (95779/500000)⟩, ⟨367, true, (26213/250000)⟩, ⟨379, false, (413791/1000000)⟩, ⟨346, true, (55377/500000)⟩, ⟨256, false, (347867/1000000)⟩, ⟨16, true, (51327/500000)⟩, ⟨368, true, (129463/1000000)⟩, ⟨236, true, (96743/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [64, 25, 90, 3, 13, 51, 49], ⟨126, true, (42927/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [65, 26, 91, 4, 45, 95, 20], ⟨269, true, (52723/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [64, 10, 8, 92, 56, 95, 20], ⟨267, true, (68757/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [63, 12, 88, 90, 46, 16, 47], ⟨237, true, (113649/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [54, 82, 89, 28, 57, 4, 49], ⟨27, true, (91993/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [55, 83, 90, 29, 45, 10, 103], ⟨17, true, (314/3125)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [56, 84, 91, 30, 57, 5, 43], ⟨127, true, (39089/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [57, 85, 92, 31, 98, 39], ⟨379, true, (156839/1000000)⟩⟩]
def state35 : List Endpoint := [⟨379, true, (156839/1000000)⟩, ⟨127, true, (39089/200000)⟩, ⟨17, true, (314/3125)⟩, ⟨27, true, (91993/500000)⟩, ⟨237, true, (113649/1000000)⟩, ⟨267, true, (68757/500000)⟩, ⟨269, true, (52723/200000)⟩, ⟨126, true, (42927/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [8, 110, 103], ⟨24, true, (188779/500000)⟩⟩, ⟨.polynomial 45, [4, 109, 102], ⟨25, true, (184993/500000)⟩⟩, ⟨.polynomial 71, [105, 9, 24], ⟨124, true, (21801/50000)⟩⟩, ⟨.polynomial 72, [78, 106, 9], ⟨469, false, (12997/25000)⟩⟩, ⟨.polynomial 48, [105, 5, 96], ⟨125, true, (76289/200000)⟩⟩, ⟨.polynomial 49, [39, 44, 21], ⟨258, true, (372217/1000000)⟩⟩, ⟨.polynomial 51, [17, 104, 39], ⟨345, true, (173383/500000)⟩⟩, ⟨.polynomial 52, [18, 16, 39], ⟨347, true, (161577/500000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (161577/500000)⟩, ⟨345, true, (173383/500000)⟩, ⟨258, true, (372217/1000000)⟩, ⟨125, true, (76289/200000)⟩, ⟨469, false, (12997/25000)⟩, ⟨124, true, (21801/50000)⟩, ⟨25, true, (184993/500000)⟩, ⟨24, true, (188779/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨347, true, (161577/500000)⟩, ⟨345, true, (173383/500000)⟩, ⟨258, true, (372217/1000000)⟩, ⟨125, true, (76289/200000)⟩, ⟨469, false, (12997/25000)⟩, ⟨124, true, (21801/50000)⟩, ⟨25, true, (184993/500000)⟩, ⟨24, true, (188779/500000)⟩, ⟨379, true, (156839/1000000)⟩, ⟨17, true, (314/3125)⟩, ⟨27, true, (91993/500000)⟩, ⟨237, true, (113649/1000000)⟩, ⟨267, true, (68757/500000)⟩, ⟨269, true, (52723/200000)⟩, ⟨367, true, (26213/250000)⟩, ⟨379, false, (413791/1000000)⟩, ⟨256, false, (347867/1000000)⟩, ⟨16, true, (51327/500000)⟩, ⟨368, true, (129463/1000000)⟩, ⟨236, true, (96743/1000000)⟩, ⟨568, true, (25063/200000)⟩, ⟨179, true, (24393/200000)⟩, ⟨578, true, (143683/1000000)⟩, ⟨78, false, (310833/500000)⟩, ⟨135, false, (326737/500000)⟩, ⟨123, true, (110829/1000000)⟩, ⟨489, true, (330031/1000000)⟩, ⟨469, true, (73387/250000)⟩, ⟨78, true, (322659/1000000)⟩, ⟨56, true, (322659/1000000)⟩, ⟨456, true, (35753/250000)⟩, ⟨38, true, (155681/1000000)⟩, ⟨357, true, (99103/1000000)⟩, ⟨369, true, (23153/125000)⟩, ⟨36, true, (159647/1000000)⟩, ⟨139, true, (5733/40000)⟩, ⟨129, true, (124099/1000000)⟩, ⟨124, false, (53839/62500)⟩, ⟨234, true, (110829/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 38, 39, 41, 43, 44, 48, 49, 52, 53, 58, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 53, [71, 18, 20], ⟨358, true, (173889/500000)⟩⟩, ⟨.polynomial 54, [33, 9, 62], ⟨359, true, (174471/500000)⟩⟩, ⟨.polynomial 55, [16, 20, 62], ⟨378, true, (65463/200000)⟩⟩, ⟨.polynomial 56, [21, 36, 61], ⟨389, true, (407687/1000000)⟩⟩, ⟨.polynomial 57, [72, 70, 25], ⟨149, true, (61593/200000)⟩⟩, ⟨.polynomial 59, [27, 66, 62], ⟨589, true, (329683/1000000)⟩⟩, ⟨.polynomial 3, [92, 86, 12, 37, 61], ⟨28, true, (17419/125000)⟩⟩, ⟨.polynomial 5, [14, 43, 92, 82, 44], ⟨29, true, (32329/250000)⟩⟩]
def state37 : List Endpoint := [⟨29, true, (32329/250000)⟩, ⟨28, true, (17419/125000)⟩, ⟨589, true, (329683/1000000)⟩, ⟨149, true, (61593/200000)⟩, ⟨389, true, (407687/1000000)⟩, ⟨378, true, (65463/200000)⟩, ⟨359, true, (174471/500000)⟩, ⟨358, true, (173889/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 6, [94, 7, 92, 85, 62], ⟨235, true, (126833/1000000)⟩⟩, ⟨.polynomial 60, [47, 44, 34, 81, 49], ⟨239, true, (128709/1000000)⟩⟩, ⟨.polynomial 7, [87, 82, 0, 83, 52], ⟨234, true, (55443/500000)⟩⟩, ⟨.polynomial 61, [59, 51, 0, 6, 83], ⟨124, false, (215347/250000)⟩⟩, ⟨.polynomial 8, [1, 39, 88, 84, 60], ⟨346, true, (110773/1000000)⟩⟩, ⟨.polynomial 9, [94, 15, 93, 87, 69], ⟨578, true, (143707/1000000)⟩⟩, ⟨.polynomial 10, [99, 9, 93, 19, 60], ⟨14, true, (125713/1000000)⟩⟩, ⟨.polynomial 12, [15, 72, 12, 81, 30], ⟨478, true, (146193/1000000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (146193/1000000)⟩, ⟨14, true, (125713/1000000)⟩, ⟨578, true, (143707/1000000)⟩, ⟨346, true, (110773/1000000)⟩, ⟨124, false, (215347/250000)⟩, ⟨234, true, (55443/500000)⟩, ⟨239, true, (128709/1000000)⟩, ⟨235, true, (126833/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 14, [96, 76, 94, 2, 39], ⟨568, true, (125319/1000000)⟩⟩, ⟨.polynomial 15, [9, 12, 96, 92, 69], ⟨129, true, (24869/200000)⟩⟩, ⟨.polynomial 16, [8, 13, 0, 90, 66], ⟨139, true, (71839/500000)⟩⟩, ⟨.polynomial 73, [94, 78, 32, 85, 23], ⟨279, true, (34261/200000)⟩⟩, ⟨.polynomial 75, [15, 54, 1, 103, 92, 37, 60], ⟨69, true, (185533/1000000)⟩⟩, ⟨.polynomial 74, [105, 97, 92, 28, 50, 10, 70], ⟨36, true, (31989/200000)⟩⟩, ⟨.polynomial 19, [93, 97, 84, 11, 20, 98, 71], ⟨369, true, (92703/500000)⟩⟩, ⟨.polynomial 62, [96, 36, 49, 42, 19, 99, 67], ⟨268, true, (56211/500000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (56211/500000)⟩, ⟨369, true, (92703/500000)⟩, ⟨36, true, (31989/200000)⟩, ⟨69, true, (185533/1000000)⟩, ⟨279, true, (34261/200000)⟩, ⟨139, true, (71839/500000)⟩, ⟨129, true, (24869/200000)⟩, ⟨568, true, (125319/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [9, 56, 92, 108, 33, 25, 48], ⟨47, true, (66393/500000)⟩⟩, ⟨.polynomial 21, [85, 109, 53, 96, 103, 57, 68], ⟨67, true, (68361/500000)⟩⟩, ⟨.polynomial 64, [17, 92, 100, 98, 37, 95, 74], ⟨357, true, (6197/62500)⟩⟩, ⟨.polynomial 65, [113, 10, 104, 56, 20, 98, 43], ⟨38, true, (78509/500000)⟩⟩, ⟨.polynomial 25, [17, 90, 103, 99, 18, 58, 72], ⟨256, true, (135687/1000000)⟩⟩, ⟨.polynomial 66, [30, 87, 100, 55, 16, 23, 71], ⟨456, true, (144147/1000000)⟩⟩, ⟨.polynomial 67, [17, 87, 44, 56, 30, 88, 72], ⟨467, true, (108637/1000000)⟩⟩, ⟨.polynomial 76, [6, 112, 101], ⟨45, true, (159393/500000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (159393/500000)⟩, ⟨467, true, (108637/1000000)⟩, ⟨456, true, (144147/1000000)⟩, ⟨256, true, (135687/1000000)⟩, ⟨38, true, (78509/500000)⟩, ⟨357, true, (6197/62500)⟩, ⟨67, true, (68361/500000)⟩, ⟨47, true, (66393/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨45, true, (159393/500000)⟩, ⟨467, true, (108637/1000000)⟩, ⟨456, true, (144147/1000000)⟩, ⟨256, true, (135687/1000000)⟩, ⟨38, true, (78509/500000)⟩, ⟨357, true, (6197/62500)⟩, ⟨67, true, (68361/500000)⟩, ⟨47, true, (66393/500000)⟩, ⟨268, true, (56211/500000)⟩, ⟨369, true, (92703/500000)⟩, ⟨36, true, (31989/200000)⟩, ⟨69, true, (185533/1000000)⟩, ⟨279, true, (34261/200000)⟩, ⟨139, true, (71839/500000)⟩, ⟨129, true, (24869/200000)⟩, ⟨568, true, (125319/1000000)⟩, ⟨478, true, (146193/1000000)⟩, ⟨14, true, (125713/1000000)⟩, ⟨346, true, (110773/1000000)⟩, ⟨124, false, (215347/250000)⟩, ⟨234, true, (55443/500000)⟩, ⟨239, true, (128709/1000000)⟩, ⟨29, true, (32329/250000)⟩, ⟨28, true, (17419/125000)⟩, ⟨149, true, (61593/200000)⟩, ⟨378, true, (65463/200000)⟩, ⟨125, true, (76289/200000)⟩, ⟨469, false, (12997/25000)⟩, ⟨124, true, (21801/50000)⟩, ⟨25, true, (184993/500000)⟩, ⟨24, true, (188779/500000)⟩, ⟨27, true, (91993/500000)⟩, ⟨237, true, (113649/1000000)⟩, ⟨267, true, (68757/500000)⟩, ⟨269, true, (52723/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 29, 35, 36, 37, 38, 39, 42, 43, 44, 45, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 31, [76, 6, 59], ⟨56, true, (161361/500000)⟩⟩, ⟨.polynomial 32, [7, 74, 57], ⟨78, true, (161361/500000)⟩⟩, ⟨.polynomial 34, [73, 5, 4], ⟨245, true, (186417/500000)⟩⟩, ⟨.polynomial 35, [74, 36, 4], ⟨247, true, (339151/1000000)⟩⟩, ⟨.polynomial 37, [7, 12, 19], ⟨258, true, (93357/250000)⟩⟩, ⟨.polynomial 38, [74, 17, 62], ⟨259, true, (71461/200000)⟩⟩, ⟨.polynomial 39, [24, 72, 8], ⟨345, true, (4349/12500)⟩⟩, ⟨.polynomial 69, [8, 69, 62], ⟨469, true, (294637/1000000)⟩⟩]
def state41 : List Endpoint := [⟨469, true, (294637/1000000)⟩, ⟨345, true, (4349/12500)⟩, ⟨259, true, (71461/200000)⟩, ⟨258, true, (93357/250000)⟩, ⟨247, true, (339151/1000000)⟩, ⟨245, true, (186417/500000)⟩, ⟨78, true, (161361/500000)⟩, ⟨56, true, (161361/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 40, [24, 70, 61], ⟨489, true, (332193/1000000)⟩⟩, ⟨.polynomial 70, [1, 46], ⟨146, true, (64431/500000)⟩⟩, ⟨.polynomial 41, [30], ⟨123, true, (55443/500000)⟩⟩, ⟨.polynomial 43, [4], ⟨135, false, (8151/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [64, 81, 88, 43, 35, 59], ⟨78, false, (1942/3125)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [65, 82, 89, 44, 13, 10], ⟨457, true, (46609/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 83, 90, 45, 89, 9], ⟨578, true, (14387/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 1, 91, 22, 89, 39, 75], ⟨179, true, (121973/1000000)⟩⟩]
def state42 : List Endpoint := [⟨179, true, (121973/1000000)⟩, ⟨578, true, (14387/100000)⟩, ⟨457, true, (46609/500000)⟩, ⟨78, false, (1942/3125)⟩, ⟨135, false, (8151/12500)⟩, ⟨123, true, (55443/500000)⟩, ⟨146, true, (64431/500000)⟩, ⟨489, true, (332193/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 72, 89, 22, 91, 1], ⟨568, true, (125389/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 71, 28, 90, 98, 89, 38], ⟨236, true, (24197/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [53, 19, 51, 89, 90, 86, 43], ⟨368, true, (129501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 11, 53, 90, 99, 36, 93], ⟨16, true, (51419/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [64, 12, 54, 91, 65, 14], ⟨256, false, (34693/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [65, 13, 55, 92, 41, 88], ⟨346, true, (110911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [66, 84, 34, 18, 43, 62], ⟨379, false, (205923/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [66, 80, 35, 92, 5, 89, 32], ⟨367, true, (1311/12500)⟩⟩]
def state43 : List Endpoint := [⟨367, true, (1311/12500)⟩, ⟨379, false, (205923/500000)⟩, ⟨346, true, (110911/1000000)⟩, ⟨256, false, (34693/100000)⟩, ⟨16, true, (51419/500000)⟩, ⟨368, true, (129501/1000000)⟩, ⟨236, true, (24197/250000)⟩, ⟨568, true, (125389/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [65, 26, 90, 2, 105, 54, 53], ⟨26, true, (192351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [66, 27, 91, 3, 14, 53, 51], ⟨126, true, (107777/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [67, 28, 92, 4, 58, 22, 95], ⟨267, true, (137943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [68, 29, 93, 5, 48, 97, 21], ⟨269, true, (52819/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [65, 12, 90, 92, 48, 17, 49], ⟨237, true, (22753/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [56, 84, 91, 30, 59, 4, 51], ⟨27, true, (184999/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [57, 85, 92, 31, 47, 10, 104], ⟨17, true, (100611/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [58, 86, 93, 32, 59, 5, 45], ⟨127, true, (39283/200000)⟩⟩]
def state44 : List Endpoint := [⟨127, true, (39283/200000)⟩, ⟨17, true, (100611/1000000)⟩, ⟨27, true, (184999/1000000)⟩, ⟨237, true, (22753/200000)⟩, ⟨269, true, (52819/200000)⟩, ⟨267, true, (137943/1000000)⟩, ⟨126, true, (107777/500000)⟩, ⟨26, true, (192351/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [59, 87, 94, 33, 99, 41], ⟨379, true, (78657/500000)⟩⟩, ⟨.polynomial 44, [8, 111, 104], ⟨24, true, (378351/1000000)⟩⟩, ⟨.polynomial 45, [4, 110, 103], ⟨25, true, (370999/1000000)⟩⟩, ⟨.polynomial 77, [42, 111, 21], ⟨45, true, (79751/250000)⟩⟩, ⟨.polynomial 71, [107, 10, 26], ⟨124, true, (54677/125000)⟩⟩, ⟨.polynomial 72, [81, 108, 9], ⟨469, false, (2597/5000)⟩⟩, ⟨.polynomial 48, [107, 6, 99], ⟨125, true, (76483/200000)⟩⟩, ⟨.polynomial 49, [42, 47, 22], ⟨258, true, (186749/500000)⟩⟩]
def state45 : List Endpoint := [⟨258, true, (186749/500000)⟩, ⟨125, true, (76483/200000)⟩, ⟨469, false, (2597/5000)⟩, ⟨124, true, (54677/125000)⟩, ⟨45, true, (79751/250000)⟩, ⟨25, true, (370999/1000000)⟩, ⟨24, true, (378351/1000000)⟩, ⟨379, true, (78657/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨258, true, (186749/500000)⟩, ⟨125, true, (76483/200000)⟩, ⟨469, false, (2597/5000)⟩, ⟨124, true, (54677/125000)⟩, ⟨45, true, (79751/250000)⟩, ⟨25, true, (370999/1000000)⟩, ⟨24, true, (378351/1000000)⟩, ⟨379, true, (78657/500000)⟩, ⟨17, true, (100611/1000000)⟩, ⟨27, true, (184999/1000000)⟩, ⟨237, true, (22753/200000)⟩, ⟨269, true, (52819/200000)⟩, ⟨267, true, (137943/1000000)⟩, ⟨367, true, (1311/12500)⟩, ⟨379, false, (205923/500000)⟩, ⟨346, true, (110911/1000000)⟩, ⟨256, false, (34693/100000)⟩, ⟨16, true, (51419/500000)⟩, ⟨368, true, (129501/1000000)⟩, ⟨236, true, (24197/250000)⟩, ⟨568, true, (125389/1000000)⟩, ⟨179, true, (121973/1000000)⟩, ⟨578, true, (14387/100000)⟩, ⟨78, false, (1942/3125)⟩, ⟨135, false, (8151/12500)⟩, ⟨123, true, (55443/500000)⟩, ⟨489, true, (332193/1000000)⟩, ⟨469, true, (294637/1000000)⟩, ⟨245, true, (186417/500000)⟩, ⟨78, true, (161361/500000)⟩, ⟨56, true, (161361/500000)⟩, ⟨467, true, (108637/1000000)⟩, ⟨456, true, (144147/1000000)⟩, ⟨38, true, (78509/500000)⟩, ⟨357, true, (6197/62500)⟩, ⟨369, true, (92703/500000)⟩, ⟨36, true, (31989/200000)⟩, ⟨139, true, (71839/500000)⟩, ⟨129, true, (24869/200000)⟩, ⟨124, false, (215347/250000)⟩, ⟨234, true, (55443/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31, 32, 37, 38, 39, 41, 42, 44, 45, 49, 50, 53, 54, 59, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [15, 72, 32], ⟨345, true, (174029/500000)⟩⟩, ⟨.polynomial 52, [16, 14, 32], ⟨347, true, (81107/250000)⟩⟩, ⟨.polynomial 53, [74, 20, 22], ⟨358, true, (34789/100000)⟩⟩, ⟨.polynomial 54, [37, 10, 66], ⟨359, true, (174733/500000)⟩⟩, ⟨.polynomial 55, [17, 22, 66], ⟨378, true, (327381/1000000)⟩⟩, ⟨.polynomial 56, [23, 40, 65], ⟨389, true, (407907/1000000)⟩⟩, ⟨.polynomial 57, [76, 74, 27], ⟨149, true, (307973/1000000)⟩⟩, ⟨.polynomial 59, [29, 70, 66], ⟨589, true, (32987/100000)⟩⟩]
def state46 : List Endpoint := [⟨589, true, (32987/100000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨389, true, (407907/1000000)⟩, ⟨378, true, (327381/1000000)⟩, ⟨359, true, (174733/500000)⟩, ⟨358, true, (34789/100000)⟩, ⟨347, true, (81107/250000)⟩, ⟨345, true, (174029/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 3, [95, 89, 13, 41, 65], ⟨28, true, (70049/500000)⟩⟩, ⟨.polynomial 5, [15, 47, 95, 85, 48], ⟨29, true, (16193/125000)⟩⟩, ⟨.polynomial 6, [97, 7, 95, 88, 66], ⟨235, true, (31713/250000)⟩⟩, ⟨.polynomial 60, [51, 48, 36, 84, 53], ⟨239, true, (12883/100000)⟩⟩, ⟨.polynomial 7, [90, 85, 0, 86, 56], ⟨234, true, (110903/1000000)⟩⟩, ⟨.polynomial 61, [63, 55, 0, 6, 86], ⟨124, false, (43069/50000)⟩⟩, ⟨.polynomial 8, [1, 41, 91, 87, 64], ⟨346, true, (110917/1000000)⟩⟩, ⟨.polynomial 78, [19, 90, 97, 43, 73], ⟨457, true, (93247/1000000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (93247/1000000)⟩, ⟨346, true, (110917/1000000)⟩, ⟨124, false, (43069/50000)⟩, ⟨234, true, (110903/1000000)⟩, ⟨239, true, (12883/100000)⟩, ⟨235, true, (31713/250000)⟩, ⟨29, true, (16193/125000)⟩, ⟨28, true, (70049/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 9, [98, 16, 97, 91, 74], ⟨578, true, (3597/25000)⟩⟩, ⟨.polynomial 10, [103, 10, 97, 20, 65], ⟨14, true, (125951/1000000)⟩⟩, ⟨.polynomial 12, [16, 77, 13, 86, 32], ⟨478, true, (73593/500000)⟩⟩, ⟨.polynomial 14, [100, 81, 98, 2, 42], ⟨568, true, (12539/100000)⟩⟩, ⟨.polynomial 15, [10, 13, 100, 96, 74], ⟨129, true, (12443/100000)⟩⟩, ⟨.polynomial 16, [9, 14, 0, 94, 71], ⟨139, true, (143789/1000000)⟩⟩, ⟨.polynomial 73, [98, 83, 33, 90, 24], ⟨279, true, (171549/1000000)⟩⟩, ⟨.polynomial 75, [16, 59, 1, 107, 96, 40, 65], ⟨69, true, (185853/1000000)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (185853/1000000)⟩, ⟨279, true, (171549/1000000)⟩, ⟨139, true, (143789/1000000)⟩, ⟨129, true, (12443/100000)⟩, ⟨568, true, (12539/100000)⟩, ⟨478, true, (73593/500000)⟩, ⟨14, true, (125951/1000000)⟩, ⟨578, true, (3597/25000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 74, [109, 101, 96, 30, 54, 11, 75], ⟨36, true, (16007/100000)⟩⟩, ⟨.polynomial 19, [97, 101, 89, 12, 21, 102, 76], ⟨369, true, (46371/250000)⟩⟩, ⟨.polynomial 62, [100, 37, 52, 45, 20, 103, 72], ⟨268, true, (56383/500000)⟩⟩, ⟨.polynomial 63, [9, 61, 97, 112, 35, 26, 51], ⟨47, true, (16673/125000)⟩⟩, ⟨.polynomial 21, [90, 113, 57, 100, 107, 62, 73], ⟨67, true, (6837/50000)⟩⟩, ⟨.polynomial 64, [18, 97, 104, 102, 39, 100, 79], ⟨357, true, (99167/1000000)⟩⟩, ⟨.polynomial 65, [117, 10, 108, 60, 21, 102, 46], ⟨38, true, (78839/500000)⟩⟩, ⟨.polynomial 25, [18, 95, 107, 103, 19, 63, 77], ⟨256, true, (135887/1000000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (135887/1000000)⟩, ⟨38, true, (78839/500000)⟩, ⟨357, true, (99167/1000000)⟩, ⟨67, true, (6837/50000)⟩, ⟨47, true, (16673/125000)⟩, ⟨268, true, (56383/500000)⟩, ⟨369, true, (46371/250000)⟩, ⟨36, true, (16007/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨256, true, (135887/1000000)⟩, ⟨38, true, (78839/500000)⟩, ⟨357, true, (99167/1000000)⟩, ⟨67, true, (6837/50000)⟩, ⟨47, true, (16673/125000)⟩, ⟨268, true, (56383/500000)⟩, ⟨369, true, (46371/250000)⟩, ⟨36, true, (16007/100000)⟩, ⟨69, true, (185853/1000000)⟩, ⟨279, true, (171549/1000000)⟩, ⟨139, true, (143789/1000000)⟩, ⟨129, true, (12443/100000)⟩, ⟨568, true, (12539/100000)⟩, ⟨478, true, (73593/500000)⟩, ⟨14, true, (125951/1000000)⟩, ⟨457, true, (93247/1000000)⟩, ⟨346, true, (110917/1000000)⟩, ⟨124, false, (43069/50000)⟩, ⟨234, true, (110903/1000000)⟩, ⟨239, true, (12883/100000)⟩, ⟨29, true, (16193/125000)⟩, ⟨28, true, (70049/500000)⟩, ⟨589, true, (32987/100000)⟩, ⟨149, true, (307973/1000000)⟩, ⟨378, true, (327381/1000000)⟩, ⟨347, true, (81107/250000)⟩, ⟨345, true, (174029/500000)⟩, ⟨125, true, (76483/200000)⟩, ⟨469, false, (2597/5000)⟩, ⟨124, true, (54677/125000)⟩, ⟨25, true, (370999/1000000)⟩, ⟨24, true, (378351/1000000)⟩, ⟨27, true, (184999/1000000)⟩, ⟨237, true, (22753/200000)⟩, ⟨269, true, (52819/200000)⟩, ⟨267, true, (137943/1000000)⟩, ⟨367, true, (1311/12500)⟩, ⟨489, true, (332193/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 31, 33, 34, 35, 37, 38, 41, 42, 43, 44, 45, 58, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 66, [26, 56, 68, 37, 16, 22, 40], ⟨456, true, (18089/125000)⟩⟩, ⟨.polynomial 67, [17, 56, 37, 38, 26, 57, 41], ⟨467, true, (10917/100000)⟩⟩, ⟨.polynomial 76, [6, 80, 17], ⟨45, true, (319631/1000000)⟩⟩, ⟨.polynomial 31, [81, 6, 64], ⟨56, true, (16137/50000)⟩⟩, ⟨.polynomial 32, [7, 79, 62], ⟨78, true, (16137/50000)⟩⟩, ⟨.polynomial 34, [78, 5, 4], ⟨245, true, (373599/1000000)⟩⟩, ⟨.polynomial 35, [79, 41, 4], ⟨247, true, (340113/1000000)⟩⟩, ⟨.polynomial 37, [7, 12, 19], ⟨258, true, (374043/1000000)⟩⟩]
def state50 : List Endpoint := [⟨258, true, (374043/1000000)⟩, ⟨247, true, (340113/1000000)⟩, ⟨245, true, (373599/1000000)⟩, ⟨78, true, (16137/50000)⟩, ⟨56, true, (16137/50000)⟩, ⟨45, true, (319631/1000000)⟩, ⟨467, true, (10917/100000)⟩, ⟨456, true, (18089/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 38, [79, 17, 67], ⟨259, true, (357549/1000000)⟩⟩, ⟨.polynomial 39, [25, 77, 8], ⟨345, true, (348629/1000000)⟩⟩, ⟨.polynomial 79, [25, 76, 73], ⟨145, true, (279247/1000000)⟩⟩, ⟨.polynomial 69, [9, 75, 68], ⟨469, true, (29517/100000)⟩⟩, ⟨.polynomial 40, [25, 76, 67], ⟨489, true, (166593/500000)⟩⟩, ⟨.polynomial 70, [1, 52], ⟨146, true, (25819/200000)⟩⟩, ⟨.polynomial 41, [32], ⟨123, true, (110903/1000000)⟩⟩, ⟨.polynomial 42, [4], ⟨134, false, (720753/1000000)⟩⟩]
def state51 : List Endpoint := [⟨134, false, (720753/1000000)⟩, ⟨123, true, (110903/1000000)⟩, ⟨146, true, (25819/200000)⟩, ⟨489, true, (166593/500000)⟩, ⟨469, true, (29517/100000)⟩, ⟨145, true, (279247/1000000)⟩, ⟨345, true, (348629/1000000)⟩, ⟨259, true, (357549/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 43, [6], ⟨135, false, (651371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [71, 88, 95, 49, 38, 66], ⟨78, false, (621339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [72, 89, 96, 50, 15, 12], ⟨457, true, (18687/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 90, 97, 51, 96, 11], ⟨578, true, (143953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [71, 1, 98, 24, 96, 43, 82], ⟨179, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [3, 79, 96, 24, 98, 1], ⟨568, true, (62711/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [70, 78, 30, 97, 105, 96, 41], ⟨236, true, (96801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [61, 21, 58, 96, 97, 93, 47], ⟨368, true, (129511/1000000)⟩⟩]
def state52 : List Endpoint := [⟨368, true, (129511/1000000)⟩, ⟨236, true, (96801/1000000)⟩, ⟨568, true, (62711/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨578, true, (143953/1000000)⟩, ⟨457, true, (18687/200000)⟩, ⟨78, false, (621339/1000000)⟩, ⟨135, false, (651371/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [70, 12, 58, 97, 106, 38, 100], ⟨16, true, (6433/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [71, 13, 59, 98, 72, 16], ⟨256, false, (69297/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [72, 14, 60, 99, 44, 95], ⟨346, true, (13873/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [73, 91, 36, 20, 46, 69], ⟨379, false, (12841/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [73, 87, 37, 99, 5, 96, 34], ⟨367, true, (104891/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [72, 28, 97, 2, 112, 60, 59], ⟨26, true, (192709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [73, 29, 98, 3, 15, 59, 57], ⟨126, true, (54003/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [74, 30, 99, 4, 64, 24, 102], ⟨267, true, (34537/250000)⟩⟩]
def state53 : List Endpoint := [⟨267, true, (34537/250000)⟩, ⟨126, true, (54003/250000)⟩, ⟨26, true, (192709/1000000)⟩, ⟨367, true, (104891/1000000)⟩, ⟨379, false, (12841/31250)⟩, ⟨346, true, (13873/125000)⟩, ⟨256, false, (69297/200000)⟩, ⟨16, true, (6433/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [75, 31, 100, 5, 51, 104, 23], ⟨269, true, (264249/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [72, 12, 97, 99, 51, 18, 52], ⟨237, true, (113799/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [62, 91, 98, 32, 65, 4, 54], ⟨27, true, (185403/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [63, 92, 99, 33, 49, 10, 111], ⟨17, true, (100677/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [64, 93, 100, 34, 65, 5, 47], ⟨127, true, (196869/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [65, 94, 101, 35, 106, 43], ⟨379, true, (78737/500000)⟩⟩, ⟨.polynomial 44, [8, 118, 111], ⟨24, true, (378709/1000000)⟩⟩, ⟨.polynomial 45, [4, 117, 110], ⟨25, true, (371403/1000000)⟩⟩]
def state54 : List Endpoint := [⟨25, true, (371403/1000000)⟩, ⟨24, true, (378709/1000000)⟩, ⟨379, true, (78737/500000)⟩, ⟨127, true, (196869/1000000)⟩, ⟨17, true, (100677/1000000)⟩, ⟨27, true, (185403/1000000)⟩, ⟨237, true, (113799/1000000)⟩, ⟨269, true, (264249/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨25, true, (371403/1000000)⟩, ⟨24, true, (378709/1000000)⟩, ⟨379, true, (78737/500000)⟩, ⟨127, true, (196869/1000000)⟩, ⟨17, true, (100677/1000000)⟩, ⟨27, true, (185403/1000000)⟩, ⟨237, true, (113799/1000000)⟩, ⟨269, true, (264249/1000000)⟩, ⟨267, true, (34537/250000)⟩, ⟨126, true, (54003/250000)⟩, ⟨367, true, (104891/1000000)⟩, ⟨379, false, (12841/31250)⟩, ⟨346, true, (13873/125000)⟩, ⟨256, false, (69297/200000)⟩, ⟨16, true, (6433/62500)⟩, ⟨368, true, (129511/1000000)⟩, ⟨236, true, (96801/1000000)⟩, ⟨568, true, (62711/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨578, true, (143953/1000000)⟩, ⟨457, true, (18687/200000)⟩, ⟨135, false, (651371/1000000)⟩, ⟨134, false, (720753/1000000)⟩, ⟨123, true, (110903/1000000)⟩, ⟨146, true, (25819/200000)⟩, ⟨489, true, (166593/500000)⟩, ⟨469, true, (29517/100000)⟩, ⟨245, true, (373599/1000000)⟩, ⟨78, true, (16137/50000)⟩, ⟨56, true, (16137/50000)⟩, ⟨467, true, (10917/100000)⟩, ⟨456, true, (18089/125000)⟩, ⟨38, true, (78839/500000)⟩, ⟨357, true, (99167/1000000)⟩, ⟨47, true, (16673/125000)⟩, ⟨369, true, (46371/250000)⟩, ⟨36, true, (16007/100000)⟩, ⟨139, true, (143789/1000000)⟩, ⟨129, true, (12443/100000)⟩, ⟨124, false, (43069/50000)⟩, ⟨234, true, (110903/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 34, 35, 36, 38, 39, 41, 42, 44, 46, 47, 50, 51, 57, 58, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 77, [34, 79, 20], ⟨45, true, (319819/1000000)⟩⟩, ⟨.polynomial 71, [75, 10, 25], ⟨124, true, (438107/1000000)⟩⟩, ⟨.polynomial 72, [51, 76, 9], ⟨469, false, (259623/500000)⟩⟩, ⟨.polynomial 48, [75, 6, 67], ⟨125, true, (382869/1000000)⟩⟩, ⟨.polynomial 51, [16, 73, 35], ⟨345, true, (43587/125000)⟩⟩, ⟨.polynomial 52, [17, 15, 35], ⟨347, true, (65009/200000)⟩⟩, ⟨.polynomial 53, [75, 21, 23], ⟨358, true, (347933/1000000)⟩⟩, ⟨.polynomial 54, [40, 9, 68], ⟨359, true, (349641/1000000)⟩⟩]
def state55 : List Endpoint := [⟨359, true, (349641/1000000)⟩, ⟨358, true, (347933/1000000)⟩, ⟨347, true, (65009/200000)⟩, ⟨345, true, (43587/125000)⟩, ⟨125, true, (382869/1000000)⟩, ⟨469, false, (259623/500000)⟩, ⟨124, true, (438107/1000000)⟩, ⟨45, true, (319819/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 55, [18, 23, 68], ⟨378, true, (163701/500000)⟩⟩, ⟨.polynomial 56, [24, 44, 67], ⟨389, true, (81599/200000)⟩⟩, ⟨.polynomial 57, [77, 75, 28], ⟨149, true, (153987/500000)⟩⟩, ⟨.polynomial 59, [30, 72, 68], ⟨589, true, (329953/1000000)⟩⟩, ⟨.polynomial 3, [96, 90, 12, 44, 67], ⟨28, true, (2809/20000)⟩⟩, ⟨.polynomial 5, [14, 51, 96, 86, 52], ⟨29, true, (64817/500000)⟩⟩, ⟨.polynomial 6, [98, 7, 96, 89, 68], ⟨235, true, (126859/1000000)⟩⟩, ⟨.polynomial 60, [55, 52, 38, 85, 37], ⟨239, true, (128911/1000000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (128911/1000000)⟩, ⟨235, true, (126859/1000000)⟩, ⟨29, true, (64817/500000)⟩, ⟨28, true, (2809/20000)⟩, ⟨589, true, (329953/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨389, true, (81599/200000)⟩, ⟨378, true, (163701/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 7, [91, 86, 0, 87, 59], ⟨234, true, (55457/500000)⟩⟩, ⟨.polynomial 61, [66, 39, 0, 6, 87], ⟨124, false, (861063/1000000)⟩⟩, ⟨.polynomial 8, [1, 44, 92, 88, 67], ⟨346, true, (27747/250000)⟩⟩, ⟨.polynomial 78, [18, 91, 98, 46, 75], ⟨457, true, (4673/50000)⟩⟩, ⟨.polynomial 10, [103, 9, 97, 18, 67], ⟨14, true, (126067/1000000)⟩⟩, ⟨.polynomial 12, [15, 78, 12, 86, 32], ⟨478, true, (29533/200000)⟩⟩, ⟨.polynomial 15, [8, 11, 99, 95, 75], ⟨129, true, (124463/1000000)⟩⟩, ⟨.polynomial 16, [7, 12, 0, 93, 72], ⟨139, true, (35961/250000)⟩⟩]
def state57 : List Endpoint := [⟨139, true, (35961/250000)⟩, ⟨129, true, (124463/1000000)⟩, ⟨478, true, (29533/200000)⟩, ⟨14, true, (126067/1000000)⟩, ⟨457, true, (4673/50000)⟩, ⟨346, true, (27747/250000)⟩, ⟨124, false, (861063/1000000)⟩, ⟨234, true, (55457/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 73, [97, 83, 31, 89, 21], ⟨279, true, (42907/250000)⟩⟩, ⟨.polynomial 75, [14, 61, 1, 106, 95, 39, 47], ⟨69, true, (37213/200000)⟩⟩, ⟨.polynomial 74, [108, 100, 95, 27, 55, 9, 76], ⟨36, true, (80063/500000)⟩⟩, ⟨.polynomial 19, [96, 100, 89, 10, 19, 101, 77], ⟨369, true, (23189/125000)⟩⟩, ⟨.polynomial 62, [99, 35, 53, 44, 18, 102, 73], ⟨268, true, (112913/1000000)⟩⟩, ⟨.polynomial 63, [8, 62, 96, 111, 33, 24, 50], ⟨47, true, (33421/250000)⟩⟩, ⟨.polynomial 21, [90, 112, 58, 99, 106, 63, 74], ⟨67, true, (27349/200000)⟩⟩, ⟨.polynomial 64, [16, 96, 103, 101, 37, 99, 80], ⟨357, true, (99171/1000000)⟩⟩]
def state58 : List Endpoint := [⟨357, true, (99171/1000000)⟩, ⟨67, true, (27349/200000)⟩, ⟨47, true, (33421/250000)⟩, ⟨268, true, (112913/1000000)⟩, ⟨369, true, (23189/125000)⟩, ⟨36, true, (80063/500000)⟩, ⟨69, true, (37213/200000)⟩, ⟨279, true, (42907/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨357, true, (99171/1000000)⟩, ⟨67, true, (27349/200000)⟩, ⟨47, true, (33421/250000)⟩, ⟨268, true, (112913/1000000)⟩, ⟨369, true, (23189/125000)⟩, ⟨36, true, (80063/500000)⟩, ⟨69, true, (37213/200000)⟩, ⟨279, true, (42907/250000)⟩, ⟨139, true, (35961/250000)⟩, ⟨129, true, (124463/1000000)⟩, ⟨478, true, (29533/200000)⟩, ⟨14, true, (126067/1000000)⟩, ⟨457, true, (4673/50000)⟩, ⟨346, true, (27747/250000)⟩, ⟨124, false, (861063/1000000)⟩, ⟨234, true, (55457/500000)⟩, ⟨239, true, (128911/1000000)⟩, ⟨29, true, (64817/500000)⟩, ⟨28, true, (2809/20000)⟩, ⟨589, true, (329953/1000000)⟩, ⟨149, true, (153987/500000)⟩, ⟨378, true, (163701/500000)⟩, ⟨347, true, (65009/200000)⟩, ⟨345, true, (43587/125000)⟩, ⟨125, true, (382869/1000000)⟩, ⟨469, false, (259623/500000)⟩, ⟨124, true, (438107/1000000)⟩, ⟨25, true, (371403/1000000)⟩, ⟨24, true, (378709/1000000)⟩, ⟨27, true, (185403/1000000)⟩, ⟨237, true, (113799/1000000)⟩, ⟨269, true, (264249/1000000)⟩, ⟨267, true, (34537/250000)⟩, ⟨367, true, (104891/1000000)⟩, ⟨256, false, (69297/200000)⟩, ⟨568, true, (62711/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨489, true, (166593/500000)⟩, ⟨56, true, (16137/50000)⟩, ⟨456, true, (18089/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨149, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 26, 27, 28, 29, 30, 32, 33, 37, 38, 39, 40, 42, 45, 49, 50, 57, 61, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 65, [83, 35, 74, 38, 18, 68, 34], ⟨38, true, (157989/1000000)⟩⟩, ⟨.polynomial 25, [16, 62, 73, 69, 17, 40, 45], ⟨256, true, (135991/1000000)⟩⟩, ⟨.polynomial 66, [25, 59, 70, 39, 15, 21, 44], ⟨456, true, (144979/1000000)⟩⟩, ⟨.polynomial 67, [16, 59, 36, 40, 25, 60, 45], ⟨467, true, (109419/1000000)⟩⟩, ⟨.polynomial 76, [6, 82, 16], ⟨45, true, (20009/62500)⟩⟩, ⟨.polynomial 31, [83, 6, 67], ⟨56, true, (64549/200000)⟩⟩, ⟨.polynomial 32, [7, 81, 65], ⟨78, true, (64549/200000)⟩⟩, ⟨.polynomial 34, [80, 5, 4], ⟨245, true, (37397/100000)⟩⟩]
def state59 : List Endpoint := [⟨245, true, (37397/100000)⟩, ⟨78, true, (64549/200000)⟩, ⟨56, true, (64549/200000)⟩, ⟨45, true, (20009/62500)⟩, ⟨467, true, (109419/1000000)⟩, ⟨456, true, (144979/1000000)⟩, ⟨256, true, (135991/1000000)⟩, ⟨38, true, (157989/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 35, [81, 40, 4], ⟨247, true, (340567/1000000)⟩⟩, ⟨.polynomial 37, [7, 12, 44], ⟨258, true, (187163/500000)⟩⟩, ⟨.polynomial 38, [81, 17, 70], ⟨259, true, (89407/250000)⟩⟩, ⟨.polynomial 39, [24, 79, 8], ⟨345, true, (348967/1000000)⟩⟩, ⟨.polynomial 79, [24, 78, 75], ⟨145, true, (13973/50000)⟩⟩, ⟨.polynomial 69, [9, 77, 71], ⟨469, true, (295419/1000000)⟩⟩, ⟨.polynomial 40, [24, 78, 70], ⟨489, true, (66733/200000)⟩⟩, ⟨.polynomial 70, [1, 56], ⟨146, true, (32301/250000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (32301/250000)⟩, ⟨489, true, (66733/200000)⟩, ⟨469, true, (295419/1000000)⟩, ⟨145, true, (13973/50000)⟩, ⟨345, true, (348967/1000000)⟩, ⟨259, true, (89407/250000)⟩, ⟨258, true, (187163/500000)⟩, ⟨247, true, (340567/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 41, [31], ⟨123, true, (55457/500000)⟩⟩, ⟨.polynomial 42, [4], ⟨134, false, (36027/50000)⟩⟩, ⟨.polynomial 43, [6], ⟨135, false, (651033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [74, 90, 97, 48, 37, 70], ⟨78, false, (155323/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [75, 91, 98, 49, 15, 12], ⟨457, true, (46777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [76, 92, 99, 50, 98, 11], ⟨578, true, (143991/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 81, 97, 23, 99, 0], ⟨568, true, (125437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 80, 29, 98, 106, 97, 39], ⟨236, true, (9681/100000)⟩⟩]
def state61 : List Endpoint := [⟨236, true, (9681/100000)⟩, ⟨568, true, (125437/1000000)⟩, ⟨578, true, (143991/1000000)⟩, ⟨457, true, (46777/500000)⟩, ⟨78, false, (155323/250000)⟩, ⟨135, false, (651033/1000000)⟩, ⟨134, false, (36027/50000)⟩, ⟨123, true, (55457/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [64, 20, 56, 97, 98, 94, 45], ⟨368, true, (64757/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [73, 11, 56, 98, 107, 36, 101], ⟨16, true, (102969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,5, false⟩, [74, 12, 57, 99, 75, 15], ⟨256, false, (346281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [75, 13, 58, 100, 42, 96], ⟨346, true, (111019/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [76, 92, 35, 19, 44, 72], ⟨379, false, (410469/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [76, 89, 36, 100, 5, 97, 33], ⟨367, true, (1639/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [75, 27, 98, 2, 113, 58, 57], ⟨26, true, (96431/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [76, 28, 99, 3, 14, 57, 55], ⟨126, true, (43247/200000)⟩⟩]
def state62 : List Endpoint := [⟨126, true, (43247/200000)⟩, ⟨26, true, (96431/500000)⟩, ⟨367, true, (1639/15625)⟩, ⟨379, false, (410469/1000000)⟩, ⟨346, true, (111019/1000000)⟩, ⟨256, false, (346281/1000000)⟩, ⟨16, true, (102969/1000000)⟩, ⟨368, true, (64757/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [77, 29, 100, 4, 62, 23, 103], ⟨267, true, (138239/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [78, 30, 101, 5, 49, 105, 22], ⟨269, true, (26433/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [75, 70, 98, 100, 49, 17, 50], ⟨237, true, (113821/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [60, 93, 99, 31, 63, 4, 52], ⟨27, true, (185569/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [61, 94, 100, 32, 47, 10, 112], ⟨17, true, (100707/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [62, 95, 101, 33, 106, 41], ⟨379, true, (6301/40000)⟩⟩, ⟨.polynomial 44, [7, 118, 111], ⟨24, true, (189431/500000)⟩⟩, ⟨.polynomial 45, [3, 117, 110], ⟨25, true, (371569/1000000)⟩⟩]
def state63 : List Endpoint := [⟨25, true, (371569/1000000)⟩, ⟨24, true, (189431/500000)⟩, ⟨379, true, (6301/40000)⟩, ⟨17, true, (100707/1000000)⟩, ⟨27, true, (185569/1000000)⟩, ⟨237, true, (113821/1000000)⟩, ⟨269, true, (26433/100000)⟩, ⟨267, true, (138239/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨25, true, (371569/1000000)⟩, ⟨24, true, (189431/500000)⟩, ⟨379, true, (6301/40000)⟩, ⟨17, true, (100707/1000000)⟩, ⟨27, true, (185569/1000000)⟩, ⟨237, true, (113821/1000000)⟩, ⟨269, true, (26433/100000)⟩, ⟨267, true, (138239/1000000)⟩, ⟨126, true, (43247/200000)⟩, ⟨367, true, (1639/15625)⟩, ⟨379, false, (410469/1000000)⟩, ⟨346, true, (111019/1000000)⟩, ⟨256, false, (346281/1000000)⟩, ⟨16, true, (102969/1000000)⟩, ⟨368, true, (64757/500000)⟩, ⟨236, true, (9681/100000)⟩, ⟨568, true, (125437/1000000)⟩, ⟨578, true, (143991/1000000)⟩, ⟨457, true, (46777/500000)⟩, ⟨135, false, (651033/1000000)⟩, ⟨134, false, (36027/50000)⟩, ⟨123, true, (55457/500000)⟩, ⟨146, true, (32301/250000)⟩, ⟨489, true, (66733/200000)⟩, ⟨469, true, (295419/1000000)⟩, ⟨245, true, (37397/100000)⟩, ⟨78, true, (64549/200000)⟩, ⟨56, true, (64549/200000)⟩, ⟨467, true, (109419/1000000)⟩, ⟨456, true, (144979/1000000)⟩, ⟨38, true, (157989/1000000)⟩, ⟨357, true, (99171/1000000)⟩, ⟨47, true, (33421/250000)⟩, ⟨369, true, (23189/125000)⟩, ⟨36, true, (80063/500000)⟩, ⟨139, true, (35961/250000)⟩, ⟨129, true, (124463/1000000)⟩, ⟨124, false, (861063/1000000)⟩, ⟨234, true, (55457/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (332981149811/605000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨38, false, (342555187889/605000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 32, 33, 34, 36, 37, 39, 40, 42, 44, 45, 48, 49, 54, 55, 60, 76, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 77, [32, 77, 18], ⟨45, true, (160119/500000)⟩⟩, ⟨.polynomial 71, [73, 9, 23], ⟨124, true, (438439/1000000)⟩⟩, ⟨.polynomial 72, [50, 74, 8], ⟨469, false, (103833/200000)⟩⟩, ⟨.polynomial 51, [14, 70, 32], ⟨345, true, (174499/500000)⟩⟩, ⟨.polynomial 52, [15, 13, 32], ⟨347, true, (162667/500000)⟩⟩, ⟨.polynomial 53, [72, 19, 21], ⟨358, true, (347951/1000000)⟩⟩, ⟨.polynomial 54, [37, 8, 66], ⟨359, true, (5464/15625)⟩⟩, ⟨.polynomial 55, [16, 21, 66], ⟨378, true, (32741/100000)⟩⟩]
def state64 : List Endpoint := [⟨378, true, (32741/100000)⟩, ⟨359, true, (5464/15625)⟩, ⟨358, true, (347951/1000000)⟩, ⟨347, true, (162667/500000)⟩, ⟨345, true, (174499/500000)⟩, ⟨469, false, (103833/200000)⟩, ⟨124, true, (438439/1000000)⟩, ⟨45, true, (160119/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 56, [22, 41, 65], ⟨389, true, (204013/500000)⟩⟩, ⟨.polynomial 59, [26, 69, 65], ⟨589, true, (329991/1000000)⟩⟩, ⟨.polynomial 3, [92, 86, 10, 40, 64], ⟨28, true, (35153/250000)⟩⟩, ⟨.polynomial 5, [12, 47, 92, 82, 48], ⟨29, true, (129719/1000000)⟩⟩, ⟨.polynomial 6, [94, 6, 92, 85, 65], ⟨235, true, (63431/500000)⟩⟩, ⟨.polynomial 60, [51, 48, 34, 81, 33], ⟨239, true, (12897/100000)⟩⟩, ⟨.polynomial 7, [87, 82, 0, 83, 56], ⟨234, true, (55461/500000)⟩⟩, ⟨.polynomial 61, [63, 35, 0, 54, 83], ⟨124, false, (86079/100000)⟩⟩]
def state65 : List Endpoint := [⟨124, false, (86079/100000)⟩, ⟨234, true, (55461/500000)⟩, ⟨239, true, (12897/100000)⟩, ⟨235, true, (63431/500000)⟩, ⟨29, true, (129719/1000000)⟩, ⟨28, true, (35153/250000)⟩, ⟨589, true, (329991/1000000)⟩, ⟨389, true, (204013/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 8, [1, 40, 88, 84, 64], ⟨346, true, (55511/500000)⟩⟩, ⟨.polynomial 78, [16, 87, 94, 42, 72], ⟨457, true, (93567/1000000)⟩⟩, ⟨.polynomial 10, [99, 57, 93, 16, 64], ⟨14, true, (31531/250000)⟩⟩, ⟨.polynomial 12, [14, 75, 11, 82, 29], ⟨478, true, (36973/250000)⟩⟩, ⟨.polynomial 15, [8, 59, 95, 91, 72], ⟨129, true, (62247/500000)⟩⟩, ⟨.polynomial 16, [7, 60, 0, 89, 69], ⟨139, true, (143889/1000000)⟩⟩, ⟨.polynomial 73, [93, 80, 28, 85, 19], ⟨279, true, (171669/1000000)⟩⟩, ⟨.polynomial 75, [62, 57, 1, 102, 91, 36, 43], ⟨69, true, (186189/1000000)⟩⟩]
def state66 : List Endpoint := [⟨69, true, (186189/1000000)⟩, ⟨279, true, (171669/1000000)⟩, ⟨139, true, (143889/1000000)⟩, ⟨129, true, (62247/500000)⟩, ⟨478, true, (36973/250000)⟩, ⟨14, true, (31531/250000)⟩, ⟨457, true, (93567/1000000)⟩, ⟨346, true, (55511/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 74, [104, 96, 91, 25, 51, 9, 73], ⟨36, true, (160151/1000000)⟩⟩, ⟨.polynomial 19, [92, 96, 86, 10, 18, 97, 74], ⟨369, true, (185523/1000000)⟩⟩, ⟨.polynomial 62, [95, 32, 49, 41, 17, 98, 70], ⟨268, true, (14123/125000)⟩⟩, ⟨.polynomial 63, [8, 58, 92, 107, 30, 23, 46], ⟨47, true, (66913/500000)⟩⟩, ⟨.polynomial 21, [87, 108, 54, 95, 102, 59, 71], ⟨67, true, (68373/500000)⟩⟩, ⟨.polynomial 64, [16, 92, 99, 97, 34, 95, 77], ⟨357, true, (49587/500000)⟩⟩, ⟨.polynomial 65, [112, 46, 103, 57, 19, 97, 42], ⟨38, true, (158131/1000000)⟩⟩, ⟨.polynomial 25, [16, 92, 102, 98, 17, 60, 75], ⟨256, true, (27209/200000)⟩⟩]
def state67 : List Endpoint := [⟨256, true, (27209/200000)⟩, ⟨38, true, (158131/1000000)⟩, ⟨357, true, (49587/500000)⟩, ⟨67, true, (68373/500000)⟩, ⟨47, true, (66913/500000)⟩, ⟨268, true, (14123/125000)⟩, ⟨369, true, (185523/1000000)⟩, ⟨36, true, (160151/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨256, true, (27209/200000)⟩, ⟨38, true, (158131/1000000)⟩, ⟨357, true, (49587/500000)⟩, ⟨67, true, (68373/500000)⟩, ⟨47, true, (66913/500000)⟩, ⟨268, true, (14123/125000)⟩, ⟨369, true, (185523/1000000)⟩, ⟨36, true, (160151/1000000)⟩, ⟨69, true, (186189/1000000)⟩, ⟨279, true, (171669/1000000)⟩, ⟨139, true, (143889/1000000)⟩, ⟨129, true, (62247/500000)⟩, ⟨478, true, (36973/250000)⟩, ⟨14, true, (31531/250000)⟩, ⟨457, true, (93567/1000000)⟩, ⟨346, true, (55511/500000)⟩, ⟨124, false, (86079/100000)⟩, ⟨234, true, (55461/500000)⟩, ⟨239, true, (12897/100000)⟩, ⟨29, true, (129719/1000000)⟩, ⟨28, true, (35153/250000)⟩, ⟨589, true, (329991/1000000)⟩, ⟨378, true, (32741/100000)⟩, ⟨347, true, (162667/500000)⟩, ⟨345, true, (174499/500000)⟩, ⟨469, false, (103833/200000)⟩, ⟨25, true, (371569/1000000)⟩, ⟨24, true, (189431/500000)⟩, ⟨27, true, (185569/1000000)⟩, ⟨237, true, (113821/1000000)⟩, ⟨269, true, (26433/100000)⟩, ⟨267, true, (138239/1000000)⟩, ⟨367, true, (1639/15625)⟩, ⟨568, true, (125437/1000000)⟩, ⟨489, true, (66733/200000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 28, 29, 32, 33, 36, 37, 38, 39, 41, 48, 55, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 66, [24, 51, 60, 34, 15, 21, 38], ⟨456, true, (145107/1000000)⟩⟩, ⟨.polynomial 67, [16, 51, 33, 35, 24, 52, 39], ⟨467, true, (54769/500000)⟩⟩, ⟨.polynomial 76, [6, 72, 16], ⟨45, true, (320393/1000000)⟩⟩, ⟨.polynomial 32, [6, 70, 56], ⟨78, true, (161373/500000)⟩⟩, ⟨.polynomial 34, [69, 4, 3], ⟨245, true, (46769/125000)⟩⟩, ⟨.polynomial 35, [70, 36, 3], ⟨247, true, (340777/1000000)⟩⟩, ⟨.polynomial 37, [6, 11, 39], ⟨258, true, (187233/500000)⟩⟩, ⟨.polynomial 38, [70, 16, 61], ⟨259, true, (357669/1000000)⟩⟩]
def state68 : List Endpoint := [⟨259, true, (357669/1000000)⟩, ⟨258, true, (187233/500000)⟩, ⟨247, true, (340777/1000000)⟩, ⟨245, true, (46769/125000)⟩, ⟨78, true, (161373/500000)⟩, ⟨45, true, (320393/1000000)⟩, ⟨467, true, (54769/500000)⟩, ⟨456, true, (145107/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 79, [22, 67, 64], ⟨145, true, (279567/1000000)⟩⟩, ⟨.polynomial 69, [7, 66, 61], ⟨469, true, (147769/500000)⟩⟩, ⟨.polynomial 40, [22, 67, 60], ⟨489, true, (83473/250000)⟩⟩, ⟨.polynomial 41, [28], ⟨123, true, (55461/500000)⟩⟩, ⟨.polynomial 42, [3], ⟨134, false, (720433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [62, 76, 83, 41, 33, 59], ⟨78, false, (62127/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [63, 77, 84, 42, 11, 9], ⟨457, true, (23403/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [64, 78, 85, 43, 84, 8], ⟨578, true, (14401/100000)⟩⟩]
def state69 : List Endpoint := [⟨578, true, (14401/100000)⟩, ⟨457, true, (23403/250000)⟩, ⟨78, false, (62127/100000)⟩, ⟨134, false, (720433/1000000)⟩, ⟨123, true, (55461/500000)⟩, ⟨489, true, (83473/250000)⟩, ⟨469, true, (147769/500000)⟩, ⟨145, true, (279567/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 69, 83, 19, 85, 0], ⟨568, true, (31361/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 68, 25, 84, 92, 83, 35], ⟨236, true, (6051/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [55, 16, 49, 83, 84, 80, 40], ⟨368, true, (32379/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [62, 9, 49, 84, 93, 32, 87], ⟨16, true, (102989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [63, 10, 50, 85, 37, 81], ⟨346, true, (111037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [64, 78, 30, 15, 39, 61], ⟨379, false, (410261/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [64, 76, 31, 85, 4, 82, 28], ⟨367, true, (52449/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [64, 22, 83, 2, 98, 50, 49], ⟨26, true, (192927/1000000)⟩⟩]
def state70 : List Endpoint := [⟨26, true, (192927/1000000)⟩, ⟨367, true, (52449/500000)⟩, ⟨379, false, (410261/1000000)⟩, ⟨346, true, (111037/1000000)⟩, ⟨16, true, (102989/1000000)⟩, ⟨368, true, (32379/250000)⟩, ⟨236, true, (6051/62500)⟩, ⟨568, true, (31361/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [65, 23, 84, 3, 53, 18, 87], ⟨267, true, (138283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [66, 24, 85, 4, 43, 89, 17], ⟨269, true, (4131/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [51, 78, 83, 24, 53, 2, 45], ⟨27, true, (185671/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [52, 79, 84, 25, 88, 33], ⟨379, true, (9847/62500)⟩⟩, ⟨.polynomial 44, [4, 100, 93], ⟨24, true, (378927/1000000)⟩⟩, ⟨.polynomial 45, [2, 99, 92], ⟨25, true, (371671/1000000)⟩⟩, ⟨.polynomial 77, [34, 100, 15], ⟨45, true, (160219/500000)⟩⟩, ⟨.polynomial 72, [74, 96, 5], ⟨469, false, (519111/1000000)⟩⟩]
def state71 : List Endpoint := [⟨469, false, (519111/1000000)⟩, ⟨45, true, (160219/500000)⟩, ⟨25, true, (371671/1000000)⟩, ⟨24, true, (378927/1000000)⟩, ⟨379, true, (9847/62500)⟩, ⟨27, true, (185671/1000000)⟩, ⟨269, true, (4131/15625)⟩, ⟨267, true, (138283/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨469, false, (519111/1000000)⟩, ⟨45, true, (160219/500000)⟩, ⟨25, true, (371671/1000000)⟩, ⟨24, true, (378927/1000000)⟩, ⟨379, true, (9847/62500)⟩, ⟨27, true, (185671/1000000)⟩, ⟨269, true, (4131/15625)⟩, ⟨267, true, (138283/1000000)⟩, ⟨367, true, (52449/500000)⟩, ⟨379, false, (410261/1000000)⟩, ⟨346, true, (111037/1000000)⟩, ⟨16, true, (102989/1000000)⟩, ⟨368, true, (32379/250000)⟩, ⟨236, true, (6051/62500)⟩, ⟨568, true, (31361/250000)⟩, ⟨578, true, (14401/100000)⟩, ⟨134, false, (720433/1000000)⟩, ⟨123, true, (55461/500000)⟩, ⟨489, true, (83473/250000)⟩, ⟨469, true, (147769/500000)⟩, ⟨245, true, (46769/125000)⟩, ⟨78, true, (161373/500000)⟩, ⟨467, true, (54769/500000)⟩, ⟨456, true, (145107/1000000)⟩, ⟨38, true, (158131/1000000)⟩, ⟨357, true, (49587/500000)⟩, ⟨369, true, (185523/1000000)⟩, ⟨36, true, (160151/1000000)⟩, ⟨139, true, (143889/1000000)⟩, ⟨129, true, (62247/500000)⟩, ⟨124, false, (86079/100000)⟩, ⟨234, true, (55461/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 27, 28, 30, 31, 33, 34, 38, 39, 42, 43, 48, 49, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 51, [10, 56, 23], ⟨345, true, (43643/125000)⟩⟩, ⟨.polynomial 52, [11, 9, 23], ⟨347, true, (325473/1000000)⟩⟩, ⟨.polynomial 54, [27, 6, 52], ⟨359, true, (174863/500000)⟩⟩, ⟨.polynomial 55, [11, 15, 52], ⟨378, true, (163707/500000)⟩⟩, ⟨.polynomial 56, [16, 30, 51], ⟨389, true, (408039/1000000)⟩⟩, ⟨.polynomial 59, [20, 55, 51], ⟨589, true, (33001/100000)⟩⟩, ⟨.polynomial 3, [77, 71, 8, 30, 50], ⟨28, true, (14069/100000)⟩⟩, ⟨.polynomial 5, [10, 36, 77, 67, 37], ⟨29, true, (129783/1000000)⟩⟩]
def state72 : List Endpoint := [⟨29, true, (129783/1000000)⟩, ⟨28, true, (14069/100000)⟩, ⟨589, true, (33001/100000)⟩, ⟨389, true, (408039/1000000)⟩, ⟨378, true, (163707/500000)⟩, ⟨359, true, (174863/500000)⟩, ⟨347, true, (325473/1000000)⟩, ⟨345, true, (43643/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 60, [39, 36, 25, 65, 24], ⟨239, true, (64503/500000)⟩⟩, ⟨.polynomial 7, [71, 66, 0, 67, 43], ⟨234, true, (55463/500000)⟩⟩, ⟨.polynomial 8, [0, 29, 71, 67, 49], ⟨346, true, (55519/500000)⟩⟩, ⟨.polynomial 78, [12, 70, 77, 31, 56], ⟨457, true, (46809/500000)⟩⟩, ⟨.polynomial 12, [10, 58, 8, 65, 21], ⟨478, true, (147999/1000000)⟩⟩, ⟨.polynomial 15, [5, 45, 77, 73, 56], ⟨129, true, (62259/500000)⟩⟩, ⟨.polynomial 16, [5, 46, 0, 71, 53], ⟨139, true, (143921/1000000)⟩⟩, ⟨.polynomial 73, [75, 63, 21, 68, 15], ⟨279, true, (10731/62500)⟩⟩]
def state73 : List Endpoint := [⟨279, true, (10731/62500)⟩, ⟨139, true, (143921/1000000)⟩, ⟨129, true, (62259/500000)⟩, ⟨478, true, (147999/1000000)⟩, ⟨457, true, (46809/500000)⟩, ⟨346, true, (55519/500000)⟩, ⟨234, true, (55463/500000)⟩, ⟨239, true, (64503/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 75, [48, 43, 1, 84, 73, 27, 32], ⟨69, true, (149/800)⟩⟩, ⟨.polynomial 19, [73, 77, 68, 7, 14, 78, 57], ⟨369, true, (23191/125000)⟩⟩, ⟨.polynomial 62, [76, 24, 36, 31, 13, 79, 54], ⟨268, true, (5651/50000)⟩⟩, ⟨.polynomial 21, [68, 88, 40, 75, 82, 44, 54], ⟨67, true, (136747/1000000)⟩⟩, ⟨.polynomial 25, [10, 71, 80, 76, 11, 43, 56], ⟨256, true, (17009/125000)⟩⟩, ⟨.polynomial 26, [11, 71, 78, 80, 12, 9, 60], ⟨357, true, (19837/200000)⟩⟩, ⟨.polynomial 66, [21, 69, 78, 40, 11, 16, 56], ⟨456, true, (9073/62500)⟩⟩, ⟨.polynomial 67, [12, 69, 31, 41, 21, 70, 57], ⟨467, true, (54797/500000)⟩⟩]
def state74 : List Endpoint := [⟨467, true, (54797/500000)⟩, ⟨456, true, (9073/62500)⟩, ⟨357, true, (19837/200000)⟩, ⟨256, true, (17009/125000)⟩, ⟨67, true, (136747/1000000)⟩, ⟨268, true, (5651/50000)⟩, ⟨369, true, (23191/125000)⟩, ⟨69, true, (149/800)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨467, true, (54797/500000)⟩, ⟨456, true, (9073/62500)⟩, ⟨357, true, (19837/200000)⟩, ⟨256, true, (17009/125000)⟩, ⟨67, true, (136747/1000000)⟩, ⟨268, true, (5651/50000)⟩, ⟨369, true, (23191/125000)⟩, ⟨69, true, (149/800)⟩, ⟨279, true, (10731/62500)⟩, ⟨139, true, (143921/1000000)⟩, ⟨478, true, (147999/1000000)⟩, ⟨457, true, (46809/500000)⟩, ⟨234, true, (55463/500000)⟩, ⟨239, true, (64503/500000)⟩, ⟨28, true, (14069/100000)⟩, ⟨469, false, (519111/1000000)⟩, ⟨27, true, (185671/1000000)⟩, ⟨269, true, (4131/15625)⟩, ⟨267, true, (138283/1000000)⟩, ⟨368, true, (32379/250000)⟩, ⟨568, true, (31361/250000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 24, 29, 30, 31, 36, 38, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 35, [47, 18, 0], ⟨247, true, (340877/1000000)⟩⟩, ⟨.polynomial 37, [4, 6, 21], ⟨258, true, (46817/125000)⟩⟩, ⟨.polynomial 38, [47, 10, 38], ⟨259, true, (5589/15625)⟩⟩, ⟨.polynomial 80, [22, 9, 36], ⟨389, true, (102011/250000)⟩⟩, ⟨.polynomial 79, [15, 45, 42], ⟨145, true, (139809/500000)⟩⟩, ⟨.polynomial 69, [5, 44, 39], ⟨469, true, (147797/500000)⟩⟩, ⟨.polynomial 40, [16, 45, 38], ⟨489, true, (333999/1000000)⟩⟩, ⟨.polynomial 41, [19], ⟨123, true, (55463/500000)⟩⟩]
def state75 : List Endpoint := [⟨123, true, (55463/500000)⟩, ⟨489, true, (333999/1000000)⟩, ⟨469, true, (147797/500000)⟩, ⟨145, true, (139809/500000)⟩, ⟨389, true, (102011/250000)⟩, ⟨259, true, (5589/15625)⟩, ⟨258, true, (46817/125000)⟩, ⟨247, true, (340877/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 42, [3], ⟨134, false, (360191/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [40, 54, 61, 25, 23, 39], ⟨78, false, (31063/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [41, 55, 62, 26, 61, 8], ⟨578, true, (7201/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 46, 60, 15, 62, 0], ⟨568, true, (15681/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [41, 45, 19, 61, 67, 60, 25], ⟨236, true, (4841/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [40, 7, 30, 60, 25, 56], ⟨346, true, (22209/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [41, 53, 22, 13, 27, 38], ⟨379, false, (205081/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [41, 51, 23, 60, 2, 57, 21], ⟨367, true, (104899/1000000)⟩⟩]
def state76 : List Endpoint := [⟨367, true, (104899/1000000)⟩, ⟨379, false, (205081/500000)⟩, ⟨346, true, (22209/200000)⟩, ⟨236, true, (4841/50000)⟩, ⟨568, true, (15681/125000)⟩, ⟨578, true, (7201/50000)⟩, ⟨78, false, (31063/50000)⟩, ⟨134, false, (360191/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [41, 17, 58, 2, 29, 62, 13], ⟨269, true, (52883/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [32, 51, 56, 17, 60, 23], ⟨379, true, (157569/1000000)⟩⟩, ⟨.polynomial 72, [45, 65, 1], ⟨469, false, (12977/25000)⟩⟩, ⟨.polynomial 51, [5, 61, 20], ⟨345, true, (349213/1000000)⟩⟩, ⟨.polynomial 52, [6, 4, 20], ⟨347, true, (162769/500000)⟩⟩, ⟨.polynomial 53, [63, 40, 9], ⟨358, true, (86991/250000)⟩⟩, ⟨.polynomial 54, [24, 4, 58], ⟨359, true, (174877/500000)⟩⟩, ⟨.polynomial 55, [7, 42, 58], ⟨378, true, (65483/200000)⟩⟩]
def state77 : List Endpoint := [⟨378, true, (65483/200000)⟩, ⟨359, true, (174877/500000)⟩, ⟨358, true, (86991/250000)⟩, ⟨347, true, (162769/500000)⟩, ⟨345, true, (349213/1000000)⟩, ⟨469, false, (12977/25000)⟩, ⟨379, true, (157569/1000000)⟩, ⟨269, true, (52883/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨378, true, (65483/200000)⟩, ⟨359, true, (174877/500000)⟩, ⟨358, true, (86991/250000)⟩, ⟨347, true, (162769/500000)⟩, ⟨345, true, (349213/1000000)⟩, ⟨469, false, (12977/25000)⟩, ⟨269, true, (52883/200000)⟩, ⟨367, true, (104899/1000000)⟩, ⟨379, false, (205081/500000)⟩, ⟨236, true, (4841/50000)⟩, ⟨578, true, (7201/50000)⟩, ⟨134, false, (360191/500000)⟩, ⟨123, true, (55463/500000)⟩, ⟨489, true, (333999/1000000)⟩, ⟨469, true, (147797/500000)⟩, ⟨389, true, (102011/250000)⟩, ⟨139, true, (143921/1000000)⟩, ⟨234, true, (55463/500000)⟩, ⟨149, true, (153987/500000)⟩, ⟨179, true, (60987/500000)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 15, 16, 17, 18, 20, 33, 36, 45, 46, 47, 48, 49, 51, 52, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78, 79] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 59, [10, 28, 25], ⟨589, true, (16501/50000)⟩⟩, ⟨.polynomial 60, [18, 17, 13, 35, 12], ⟨239, true, (2016/15625)⟩⟩, ⟨.polynomial 7, [41, 36, 0, 37, 22], ⟨234, true, (110929/1000000)⟩⟩, ⟨.polynomial 8, [0, 17, 41, 37, 26], ⟨346, true, (55523/500000)⟩⟩, ⟨.polynomial 12, [7, 29, 4, 34, 12], ⟨478, true, (2961/20000)⟩⟩, ⟨.polynomial 73, [42, 32, 11, 35, 10], ⟨279, true, (2683/15625)⟩⟩, ⟨.polynomial 19, [39, 43, 35, 3, 7, 44, 30], ⟨369, true, (185533/1000000)⟩⟩, ⟨.polynomial 62, [42, 13, 20, 16, 22, 45, 28], ⟨268, true, (56519/500000)⟩⟩]
def state78 : List Endpoint := [⟨268, true, (56519/500000)⟩, ⟨369, true, (185533/1000000)⟩, ⟨279, true, (2683/15625)⟩, ⟨478, true, (2961/20000)⟩, ⟨346, true, (55523/500000)⟩, ⟨234, true, (110929/1000000)⟩, ⟨239, true, (2016/15625)⟩, ⟨589, true, (16501/50000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 66, [12, 34, 41, 21, 4, 7, 28], ⟨456, true, (145197/1000000)⟩⟩, ⟨.polynomial 67, [5, 34, 16, 22, 12, 35, 29], ⟨467, true, (5481/50000)⟩⟩, ⟨.polynomial 38, [46, 4, 38], ⟨259, true, (22357/62500)⟩⟩, ⟨.polynomial 39, [7, 44, 2], ⟨345, true, (349243/1000000)⟩⟩, ⟨.polynomial 69, [2, 42, 39], ⟨469, true, (14781/50000)⟩⟩, ⟨.polynomial 40, [8, 43, 38], ⟨489, true, (6681/20000)⟩⟩, ⟨.polynomial 43, [2], ⟨135, false, (650757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [38, 2, 21, 53, 12, 49], ⟨346, true, (2221/20000)⟩⟩]
def state79 : List Endpoint := [⟨346, true, (2221/20000)⟩, ⟨135, false, (650757/1000000)⟩, ⟨489, true, (6681/20000)⟩, ⟨469, true, (14781/50000)⟩, ⟨345, true, (349243/1000000)⟩, ⟨259, true, (22357/62500)⟩, ⟨467, true, (5481/50000)⟩, ⟨456, true, (145197/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [38, 7, 49, 0, 14, 53, 5], ⟨269, true, (16527/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [22, 44, 47, 7, 54, 0], ⟨279, true, (34343/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [23, 45, 48, 8, 52, 11], ⟨379, true, (157579/1000000)⟩⟩]
def state80 : List Endpoint := [⟨379, true, (157579/1000000)⟩, ⟨279, true, (34343/200000)⟩, ⟨269, true, (16527/62500)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-22357/62500),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-86991/250000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-6681/20000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-153987/500000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-60987/500000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-56519/500000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-34343/200000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-14781/50000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
def factor21 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-157579/1000000),[])]
def factor30 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((650757/1000000),[])]
def factor36 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-2221/20000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (22357/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((22357/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (86991/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((86991/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (6681/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((6681/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (60987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((60987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (56519/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((56519/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (34343/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((34343/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (14781/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((14781/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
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
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (157579/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((157579/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := hb (⟨135, false, (650757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((650757/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (2221/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((2221/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation38.terms (by simpa [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((144669/1000000),(386597/1000000)), ((153791/1000000),(503593/1000000)), ((525631/1000000),(393033/500000)), ((525631/1000000),(149877/200000)), ((525631/1000000),(393033/500000)), ((525631/1000000),(149877/200000)), ((581369/1000000),(825519/1000000)), ((11391/50000),(21783/40000)), ((314937/1000000),(129619/200000)), ((36531/62500),(859383/1000000)), ((208879/250000),1), ((144669/1000000),(435689/1000000)), ((153791/1000000),(64087/250000)), ((25853/31250),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441077/1000000),(220/251)), ((23343/55000),(800967/1000000)), ((258709/500000),(220/251)), ((90999/500000),(629477/1000000)), ((166351/1000000),(74633/100000)), ((258709/500000),(220/251)), ((774439/1000000),1), ((31/251),(527157/1000000)), ((31/251),(144657/500000)), ((91549/125000),1)]
def cutGroup0 : List Cut := [⟨0,13,true,(10962/15625)⟩, ⟨1,4,true,(441077/1000000)⟩, ⟨2,10,true,(774439/1000000)⟩, ⟨3,12,false,(144657/500000)⟩, ⟨4,11,false,(527157/1000000)⟩, ⟨5,5,false,(800967/1000000)⟩, ⟨5,13,true,(91549/125000)⟩, ⟨6,7,false,(629477/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((441077/1000000),(220/251)), ((23343/55000),(800967/1000000)), ((441077/1000000),(220/251)), ((23343/55000),(800967/1000000)), ((520483/1000000),(220/251)), ((184903/1000000),(606787/1000000)), ((53803/200000),(74633/100000)), ((258709/500000),(220/251)), ((774439/1000000),1), ((31/251),(527157/1000000)), ((31/251),(144657/500000)), ((91549/125000),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(100333/500000)⟩, ⟨8,7,true,(92009/500000)⟩, ⟨9,6,true,(520483/1000000)⟩, ⟨10,7,true,(184903/1000000)⟩, ⟨11,8,true,(53803/200000)⟩, ⟨12,7,false,(606787/1000000)⟩, ⟨13,3,false,(800967/1000000)⟩, ⟨14,2,true,(441077/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(479517/1000000)), ((137277/1000000),(267781/500000)), ((441077/1000000),(862723/1000000)), ((53899/125000),(800967/1000000)), ((441077/1000000),(862723/1000000)), ((111239/250000),(800967/1000000)), ((520483/1000000),(220/251)), ((184903/1000000),(606787/1000000)), ((53803/200000),(74633/100000)), ((258709/500000),(220/251)), ((774439/1000000),1), ((31/251),(527157/1000000)), ((137277/1000000),(144657/500000)), ((91549/125000),1)]
def cutGroup2 : List Cut := [⟨15,2,false,(862723/1000000)⟩, ⟨16,4,false,(862723/1000000)⟩, ⟨17,0,false,(479517/1000000)⟩, ⟨17,5,true,(111239/250000)⟩, ⟨17,12,true,(137277/1000000)⟩, ⟨18,1,true,(137277/1000000)⟩, ⟨19,1,false,(267781/500000)⟩, ⟨19,3,true,(53899/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32049/250000),(479517/1000000)), ((69117/500000),(267781/500000)), ((441077/1000000),(862723/1000000)), ((53899/125000),(800967/1000000)), ((441077/1000000),(862723/1000000)), ((224823/500000),(800967/1000000)), ((520483/1000000),(220/251)), ((184903/1000000),(606787/1000000)), ((53803/200000),(18469/25000)), ((258709/500000),(220/251)), ((774439/1000000),1), ((64183/500000),(521967/1000000)), ((69117/500000),(144657/500000)), ((805323/1000000),1)]
def cutGroup3 : List Cut := [⟨20,8,false,(18469/25000)⟩, ⟨21,0,true,(32049/250000)⟩, ⟨22,1,true,(69117/500000)⟩, ⟨23,11,false,(521967/1000000)⟩, ⟨24,5,true,(224823/500000)⟩, ⟨24,12,true,(69117/500000)⟩, ⟨25,11,true,(64183/500000)⟩, ⟨0,13,true,(805323/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32049/250000),(479517/1000000)), ((69117/500000),(267781/500000)), ((441077/1000000),(832929/1000000)), ((446029/1000000),(800967/1000000)), ((486369/1000000),(862723/1000000)), ((224823/500000),(800967/1000000)), ((520483/1000000),(220/251)), ((184903/1000000),(606787/1000000)), ((53803/200000),(18469/25000)), ((258709/500000),(220/251)), ((397427/500000),1), ((64183/500000),(230357/500000)), ((69117/500000),(54487/200000)), ((807683/1000000),1)]
def cutGroup4 : List Cut := [⟨1,4,true,(486369/1000000)⟩, ⟨26,2,false,(861731/1000000)⟩, ⟨2,2,false,(832929/1000000)⟩, ⟨2,10,true,(397427/500000)⟩, ⟨3,3,true,(446029/1000000)⟩, ⟨3,12,false,(54487/200000)⟩, ⟨3,13,true,(807683/1000000)⟩, ⟨4,11,false,(230357/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32049/250000),(479517/1000000)), ((69117/500000),(267781/500000)), ((441077/1000000),(832929/1000000)), ((446029/1000000),(800967/1000000)), ((486369/1000000),(862723/1000000)), ((224823/500000),(784139/1000000)), ((135963/250000),(861731/1000000)), ((215823/1000000),(606787/1000000)), ((55553/200000),(18469/25000)), ((539973/1000000),(870719/1000000)), ((397427/500000),1), ((64183/500000),(230357/500000)), ((69117/500000),(54487/200000)), ((807683/1000000),1)]
def cutGroup5 : List Cut := [⟨5,5,false,(784139/1000000)⟩, ⟨27,6,false,(861731/1000000)⟩, ⟨28,9,false,(872289/1000000)⟩, ⟨29,8,true,(55553/200000)⟩, ⟨30,9,true,(539973/1000000)⟩, ⟨8,7,true,(215823/1000000)⟩, ⟨9,6,true,(135963/250000)⟩, ⟨31,9,false,(870719/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((133871/1000000),(479517/1000000)), ((69117/500000),(267781/500000)), ((486369/1000000),(832929/1000000)), ((446029/1000000),(784139/1000000)), ((486369/1000000),(832929/1000000)), ((224823/500000),(784139/1000000)), ((135963/250000),(861731/1000000)), ((215823/1000000),(563279/1000000)), ((309949/1000000),(181857/250000)), ((539973/1000000),(870719/1000000)), ((397427/500000),1), ((133871/1000000),(230357/500000)), ((69117/500000),(54487/200000)), ((807683/1000000),1)]
def cutGroup6 : List Cut := [⟨11,8,true,(309949/1000000)⟩, ⟨12,7,false,(563279/1000000)⟩, ⟨32,8,false,(181857/250000)⟩, ⟨13,3,false,(784139/1000000)⟩, ⟨14,2,true,(486369/1000000)⟩, ⟨14,4,false,(832929/1000000)⟩, ⟨33,0,true,(133871/1000000)⟩, ⟨34,11,true,(133871/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134799/1000000),(221387/500000)), ((71611/500000),(105119/200000)), ((486369/1000000),(832929/1000000)), ((446029/1000000),(784139/1000000)), ((486369/1000000),(832929/1000000)), ((118809/250000),(784139/1000000)), ((135963/250000),(861731/1000000)), ((215823/1000000),(563279/1000000)), ((309949/1000000),(698181/1000000)), ((539973/1000000),(870719/1000000)), ((397427/500000),1), ((133871/1000000),(230357/500000)), ((143017/1000000),(54487/200000)), ((807683/1000000),1)]
def cutGroup7 : List Cut := [⟨17,0,false,(221387/500000)⟩, ⟨17,5,true,(118809/250000)⟩, ⟨17,12,true,(143017/1000000)⟩, ⟨18,1,true,(143017/1000000)⟩, ⟨19,1,false,(105119/200000)⟩, ⟨20,8,false,(698181/1000000)⟩, ⟨21,0,true,(134799/1000000)⟩, ⟨22,1,true,(71611/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134799/1000000),(221387/500000)), ((71611/500000),(105119/200000)), ((486369/1000000),(393033/500000)), ((525631/1000000),(784139/1000000)), ((495149/1000000),(832929/1000000)), ((119041/250000),(784139/1000000)), ((135963/250000),(861731/1000000)), ((215823/1000000),(563279/1000000)), ((309949/1000000),(698181/1000000)), ((539973/1000000),(870719/1000000)), ((208879/250000),1), ((134839/1000000),(230357/500000)), ((71611/500000),(54487/200000)), ((810011/1000000),1)]
def cutGroup8 : List Cut := [⟨24,5,true,(119041/250000)⟩, ⟨24,12,true,(71611/500000)⟩, ⟨25,11,true,(134839/1000000)⟩, ⟨0,13,true,(810011/1000000)⟩, ⟨1,4,true,(495149/1000000)⟩, ⟨2,2,false,(393033/500000)⟩, ⟨2,10,true,(208879/250000)⟩, ⟨3,3,true,(525631/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134799/1000000),(221387/500000)), ((71611/500000),(105119/200000)), ((486369/1000000),(393033/500000)), ((525631/1000000),(784139/1000000)), ((495149/1000000),(831603/1000000)), ((119041/250000),(149877/200000)), ((135963/250000),(825519/1000000)), ((215823/1000000),(563279/1000000)), ((309949/1000000),(698181/1000000)), ((539973/1000000),(864901/1000000)), ((208879/250000),1), ((134839/1000000),(435689/1000000)), ((71611/500000),(64087/250000)), ((25853/31250),1)]
def cutGroup9 : List Cut := [⟨3,12,false,(64087/250000)⟩, ⟨3,13,true,(25853/31250)⟩, ⟨35,4,false,(831603/1000000)⟩, ⟨4,11,false,(435689/1000000)⟩, ⟨5,5,false,(149877/200000)⟩, ⟨27,6,false,(856769/1000000)⟩, ⟨36,6,false,(825519/1000000)⟩, ⟨28,9,false,(864901/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((134799/1000000),(221387/500000)), ((71611/500000),(105119/200000)), ((486369/1000000),(393033/500000)), ((525631/1000000),(149877/200000)), ((495149/1000000),(831603/1000000)), ((119041/250000),(149877/200000)), ((581369/1000000),(825519/1000000)), ((11391/50000),(21783/40000)), ((314937/1000000),(347787/500000)), ((36531/62500),(859383/1000000)), ((208879/250000),1), ((134839/1000000),(435689/1000000)), ((71611/500000),(64087/250000)), ((25853/31250),1)]
def cutGroup10 : List Cut := [⟨30,9,true,(36531/62500)⟩, ⟨8,7,true,(11391/50000)⟩, ⟨9,6,true,(581369/1000000)⟩, ⟨31,9,false,(859383/1000000)⟩, ⟨11,8,true,(314937/1000000)⟩, ⟨12,7,false,(21783/40000)⟩, ⟨32,8,false,(347787/500000)⟩, ⟨13,3,false,(149877/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((144669/1000000),(386597/1000000)), ((153791/1000000),(105119/200000)), ((495149/1000000),(393033/500000)), ((525631/1000000),(149877/200000)), ((495149/1000000),(393033/500000)), ((525631/1000000),(149877/200000)), ((581369/1000000),(825519/1000000)), ((11391/50000),(21783/40000)), ((314937/1000000),(347787/500000)), ((36531/62500),(859383/1000000)), ((208879/250000),1), ((144669/1000000),(435689/1000000)), ((153791/1000000),(64087/250000)), ((25853/31250),1)]
def cutGroup11 : List Cut := [⟨13,5,true,(525631/1000000)⟩, ⟨14,2,true,(495149/1000000)⟩, ⟨14,4,false,(393033/500000)⟩, ⟨33,0,true,(144669/1000000)⟩, ⟨34,11,true,(144669/1000000)⟩, ⟨17,0,false,(386597/1000000)⟩, ⟨17,12,true,(153791/1000000)⟩, ⟨18,1,true,(153791/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨37,4,true,(525631/1000000)⟩, ⟨19,1,false,(503593/1000000)⟩, ⟨20,8,false,(129619/200000)⟩, ⟨38,2,true,(525631/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP hEQS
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (1,7,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-99946310011/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-112887774329/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((1861104443/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-215711392587/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-16691437643/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-3518935087/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7761360789/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-38902508479/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2390189337/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-30167782399/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13104973393/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((551778581/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-36604227569/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((2065453839/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb15 := (Bracket.fact (2,6,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb17 := (Bracket.fact (8,9,7) false) :: tb16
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
    apply Bracket.fact_intro (0,4,6) false
    change sarea (W 0) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,6) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((327542781489/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2033619903/3125000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨489, false, (69117284913/125000000000)⟩, ⟨459, false, (336878917011/1000000000000)⟩, ⟨145, false, (474369/1000000)⟩, ⟨389, false, (1988673743/3125000000)⟩, ⟨359, false, (25291/40000)⟩, ⟨358, false, (474369/1000000)⟩, ⟨349, false, (470637699/625000000)⟩, ⟨345, false, (474369/1000000)⟩, ⟨129, false, (74726672681/200000000000)⟩, ⟨259, false, (25291/40000)⟩, ⟨249, false, (846209/1000000)⟩, ⟨245, false, (2033619903/3125000000)⟩, ⟨58, false, (855331/1000000)⟩, ⟨49, false, (398371236529/500000000000)⟩, ⟨48, false, (151179/250000)⟩, ⟨38, false, (53148319009/125000000000)⟩, ⟨35, false, (393033/500000)⟩, ⟨34, false, (83971539001/125000000000)⟩, ⟨28, false, (102829846889/250000000000)⟩, ⟨25, false, (612796214381/1000000000000)⟩, ⟨24, false, (142323624321/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (525631/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (525631/1000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (525631/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (41028460999/125000000000)⟩, ⟨39, true, (9096881103/31250000000)⟩, ⟨37, true, (112887774329/500000000000)⟩, ⟨35, true, (525631/1000000)⟩, ⟨34, true, (172457218511/500000000000)⟩, ⟨27, true, (11320305501/100000000000)⟩, ⟨26, true, (48446973651/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (69117284913/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((69117284913/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (336878917011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((336878917011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (474369/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((474369/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (1988673743/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((1988673743/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (25291/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((25291/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (474369/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((474369/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (470637699/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((470637699/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (474369/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((474369/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (74726672681/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((74726672681/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (25291/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((25291/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (846209/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((846209/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (2033619903/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((2033619903/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (855331/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((855331/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (398371236529/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((398371236529/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (151179/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((151179/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (53148319009/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((53148319009/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (393033/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((393033/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (83971539001/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((83971539001/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (102829846889/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((102829846889/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (612796214381/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((612796214381/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (142323624321/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((142323624321/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (525631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-525631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (525631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-525631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (525631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-525631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (41028460999/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-41028460999/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (9096881103/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-9096881103/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (112887774329/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-112887774329/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (525631/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-525631/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (172457218511/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-172457218511/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (11320305501/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-11320305501/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (48446973651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-48446973651/500000000000))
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
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,6,9⟩
def clause : Clause := [[(-1,[235, 569]), (1,[256, 359]), (-1,[259, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,3,4,5,9⟩
def clause : Clause := [[(-1,[346, 569]), (-1,[356, 469]), (1,[369, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (-1,[569, 234]), (1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(1,[467, 259]), (-1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 2 4 6 8
def clause : Clause := [[(-1,[246, 358]), (-1,[468, 235]), (1,[268, 345]), (-1,[248, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 8 2 4 6 9
def clause : Clause := [[(-1,[246, 389]), (-1,[469, 238]), (-1,[269, 348]), (1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 9 2 3 5 6
def clause : Clause := [[(-1,[235, 469]), (-1,[356, 249]), (1,[256, 349]), (-1,[236, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 9 2 3 5 7
def clause : Clause := [[(-1,[235, 479]), (1,[357, 249]), (-1,[257, 349]), (-1,[237, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [[(1,[345, 369]), (-1,[346, 359]), (-1,[349, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (-1,[369, 479]), (1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 4 5 6 7 8
def clause : Clause := [[(-1,[567, 348]), (-1,[678, 345]), (-1,[578, 346]), (1,[568, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(1,[467, 358]), (-1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨2,0,3,7,8⟩
def clause : Clause := [[(-1,[23, 278]), (-1,[27, 238]), (1,[28, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(-1,[26, 367]), (1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,2,3,4,9⟩
def clause : Clause := [[(-1,[236, 469]), (-1,[246, 369]), (1,[269, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (-1,[267, 479]), (1,[279, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (-1,[367, 479]), (1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 7 3 5 6 9
def clause : Clause := [[(-1,[356, 279]), (-1,[569, 237]), (-1,[369, 257]), (1,[359, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    signed_clause hs C75.terms (by
      have h := p.upper_area.2
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 63, 54], ⟨24, true, (282893/1000000)⟩⟩, ⟨.polynomial 1, [70, 63, 53], ⟨25, true, (299203/1000000)⟩⟩, ⟨.polynomial 2, [14, 64, 28], ⟨78, false, (669331/1000000)⟩⟩, ⟨.polynomial 3, [10, 51, 46], ⟨456, false, (288369/1000000)⟩⟩, ⟨.polynomial 4, [10, 52, 36], ⟨369, false, (381021/1000000)⟩⟩, ⟨.polynomial 5, [11, 52, 36], ⟨379, false, (381021/1000000)⟩⟩, ⟨.polynomial 6, [78, 52, 74, 62, 21], ⟨234, true, (95783/1000000)⟩⟩, ⟨.polynomial 7, [79, 52, 72, 0, 24], ⟨239, true, (137583/1000000)⟩⟩]
def state0 : List Endpoint := [⟨239, true, (137583/1000000)⟩, ⟨234, true, (95783/1000000)⟩, ⟨379, false, (381021/1000000)⟩, ⟨369, false, (381021/1000000)⟩, ⟨456, false, (288369/1000000)⟩, ⟨78, false, (669331/1000000)⟩, ⟨25, true, (299203/1000000)⟩, ⟨24, true, (282893/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 50, 75, 64, 23], ⟨235, true, (87997/500000)⟩⟩, ⟨.polynomial 9, [81, 48, 75, 65, 24], ⟨237, true, (13801/125000)⟩⟩, ⟨.polynomial 10, [78, 53, 77, 58, 17], ⟨36, true, (17067/100000)⟩⟩, ⟨.polynomial 11, [67, 56, 3, 57, 14], ⟨234, true, (121527/1000000)⟩⟩, ⟨.polynomial 12, [0, 44, 66, 57, 22], ⟨346, true, (5817/50000)⟩⟩, ⟨.polynomial 13, [1, 43, 66, 59, 19], ⟨248, true, (130737/1000000)⟩⟩, ⟨.polynomial 14, [81, 66, 76, 5, 33], ⟨357, true, (1331/12500)⟩⟩, ⟨.polynomial 15, [77, 66, 76, 67, 34], ⟨578, true, (29533/200000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (29533/200000)⟩, ⟨357, true, (1331/12500)⟩, ⟨248, true, (130737/1000000)⟩, ⟨346, true, (5817/50000)⟩, ⟨234, true, (121527/1000000)⟩, ⟨36, true, (17067/100000)⟩, ⟨237, true, (13801/125000)⟩, ⟨235, true, (87997/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 43, 66, 59, 20], ⟨256, true, (118697/1000000)⟩⟩, ⟨.polynomial 17, [88, 51, 77, 72, 25], ⟨14, true, (100139/500000)⟩⟩, ⟨.polynomial 18, [5, 45, 61, 50, 14], ⟨369, true, (101269/500000)⟩⟩, ⟨.polynomial 18, [6, 46, 62, 51, 14], ⟨456, true, (153287/1000000)⟩⟩, ⟨.polynomial 19, [67, 41, 59, 51, 14], ⟨478, true, (136197/1000000)⟩⟩, ⟨.polynomial 20, [82, 45, 80, 5, 18], ⟨568, true, (7309/62500)⟩⟩, ⟨.polynomial 21, [87, 56, 82, 67, 35], ⟨139, true, (182943/1000000)⟩⟩, ⟨.polynomial 22, [68, 44, 61, 54, 23], ⟨379, true, (163651/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (163651/1000000)⟩, ⟨139, true, (182943/1000000)⟩, ⟨568, true, (7309/62500)⟩, ⟨478, true, (136197/1000000)⟩, ⟨456, true, (153287/1000000)⟩, ⟨369, true, (101269/500000)⟩, ⟨14, true, (100139/500000)⟩, ⟨256, true, (118697/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [67, 77, 51, 12, 65, 78, 19], ⟨245, true, (163239/500000)⟩⟩, ⟨.polynomial 24, [48, 0, 56, 8, 57, 77, 34], ⟨467, true, (106517/1000000)⟩⟩, ⟨.polynomial 25, [25, 69, 80, 93, 89, 17, 33], ⟨26, true, (96507/500000)⟩⟩, ⟨.polynomial 26, [51, 94, 85, 70, 86, 12, 32], ⟨67, true, (178623/1000000)⟩⟩, ⟨.polynomial 27, [82, 70, 61, 19, 14, 71, 35], ⟨268, true, (7177/62500)⟩⟩, ⟨.polynomial 28, [83, 70, 61, 20, 82, 72, 36], ⟨269, true, (294267/1000000)⟩⟩, ⟨.polynomial 29, [84, 68, 62, 86, 0, 76, 40], ⟨368, true, (18733/200000)⟩⟩, ⟨.polynomial 30, [29, 66, 83, 13, 93, 86, 33], ⟨27, true, (200973/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (200973/1000000)⟩, ⟨368, true, (18733/200000)⟩, ⟨269, true, (294267/1000000)⟩, ⟨268, true, (7177/62500)⟩, ⟨67, true, (178623/1000000)⟩, ⟨26, true, (96507/500000)⟩, ⟨467, true, (106517/1000000)⟩, ⟨245, true, (163239/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [99, 67, 17, 14, 94, 81, 34], ⟨37, true, (50211/200000)⟩⟩, ⟨.polynomial 32, [24, 65, 76, 86, 90, 69, 39], ⟨256, true, (162403/1000000)⟩⟩, ⟨.polynomial 33, [25, 65, 86, 79, 24, 70, 44], ⟨357, true, (26937/250000)⟩⟩, ⟨.polynomial 34, [23, 58, 88, 75, 27, 9, 41], ⟨267, true, (120181/1000000)⟩⟩, ⟨.polynomial 35, [11, 59, 2, 67, 90, 61, 32], ⟨279, true, (93829/500000)⟩⟩, ⟨.polynomial 36, [10, 100, 91], ⟨24, true, (189507/500000)⟩⟩, ⟨.polynomial 37, [6, 100, 90], ⟨25, true, (386973/1000000)⟩⟩, ⟨.polynomial 38, [28, 102, 26], ⟨34, true, (38001/100000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (38001/100000)⟩, ⟨25, true, (386973/1000000)⟩, ⟨24, true, (189507/500000)⟩, ⟨279, true, (93829/500000)⟩, ⟨267, true, (120181/1000000)⟩, ⟨357, true, (26937/250000)⟩, ⟨256, true, (162403/1000000)⟩, ⟨37, true, (50211/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨34, true, (38001/100000)⟩, ⟨25, true, (386973/1000000)⟩, ⟨24, true, (189507/500000)⟩, ⟨279, true, (93829/500000)⟩, ⟨267, true, (120181/1000000)⟩, ⟨357, true, (26937/250000)⟩, ⟨256, true, (162403/1000000)⟩, ⟨37, true, (50211/200000)⟩, ⟨27, true, (200973/1000000)⟩, ⟨368, true, (18733/200000)⟩, ⟨269, true, (294267/1000000)⟩, ⟨268, true, (7177/62500)⟩, ⟨67, true, (178623/1000000)⟩, ⟨467, true, (106517/1000000)⟩, ⟨379, true, (163651/1000000)⟩, ⟨139, true, (182943/1000000)⟩, ⟨568, true, (7309/62500)⟩, ⟨478, true, (136197/1000000)⟩, ⟨456, true, (153287/1000000)⟩, ⟨369, true, (101269/500000)⟩, ⟨248, true, (130737/1000000)⟩, ⟨346, true, (5817/50000)⟩, ⟨234, true, (121527/1000000)⟩, ⟨235, true, (87997/500000)⟩, ⟨459, false, (336878917011/1000000000000)⟩, ⟨389, false, (1988673743/3125000000)⟩, ⟨359, false, (25291/40000)⟩, ⟨358, false, (474369/1000000)⟩, ⟨349, false, (470637699/625000000)⟩, ⟨345, false, (474369/1000000)⟩, ⟨259, false, (25291/40000)⟩, ⟨249, false, (846209/1000000)⟩, ⟨245, false, (2033619903/3125000000)⟩, ⟨58, false, (855331/1000000)⟩, ⟨48, false, (151179/250000)⟩, ⟨38, false, (53148319009/125000000000)⟩, ⟨35, false, (393033/500000)⟩, ⟨28, false, (102829846889/250000000000)⟩, ⟨25, false, (612796214381/1000000000000)⟩, ⟨24, false, (142323624321/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (525631/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (525631/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (41028460999/125000000000)⟩, ⟨39, true, (9096881103/31250000000)⟩, ⟨35, true, (525631/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 26, 27, 28, 31, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 73, 76, 77, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 99, 101, 102, 103, 104, 105, 107, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [64, 12, 46], ⟨56, true, (364623/1000000)⟩⟩, ⟨.polynomial 40, [13, 63, 44], ⟨78, true, (364623/1000000)⟩⟩, ⟨.polynomial 41, [62, 8, 20], ⟨245, true, (40869/100000)⟩⟩, ⟨.polynomial 42, [63, 7, 16], ⟨247, true, (159849/500000)⟩⟩, ⟨.polynomial 43, [10, 15, 20], ⟨258, true, (394179/1000000)⟩⟩, ⟨.polynomial 44, [9, 16, 48], ⟨278, true, (328013/1000000)⟩⟩, ⟨.polynomial 45, [27, 59, 24], ⟨345, true, (362627/1000000)⟩⟩, ⟨.polynomial 46, [28, 59, 20], ⟨347, true, (315857/1000000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (315857/1000000)⟩, ⟨345, true, (362627/1000000)⟩, ⟨278, true, (328013/1000000)⟩, ⟨258, true, (394179/1000000)⟩, ⟨247, true, (159849/500000)⟩, ⟨245, true, (40869/100000)⟩, ⟨78, true, (364623/1000000)⟩, ⟨56, true, (364623/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [13, 22, 52], ⟨359, true, (364399/1000000)⟩⟩, ⟨.polynomial 48, [18, 28, 50], ⟨389, true, (389203/1000000)⟩⟩, ⟨.polynomial 49, [23, 58, 52], ⟨469, true, (292517/1000000)⟩⟩, ⟨.polynomial 50, [28, 59, 51], ⟨489, true, (322197/1000000)⟩⟩, ⟨.polynomial 51, [14, 46], ⟨28, true, (154971/1000000)⟩⟩, ⟨.polynomial 52, [9, 52], ⟨47, true, (141787/1000000)⟩⟩, ⟨.polynomial 53, [15, 44], ⟨29, true, (739/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [53, 73, 79, 23, 2, 48], ⟨78, false, (572197/1000000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (572197/1000000)⟩, ⟨29, true, (739/5000)⟩, ⟨47, true, (141787/1000000)⟩, ⟨28, true, (154971/1000000)⟩, ⟨489, true, (322197/1000000)⟩, ⟨469, true, (292517/1000000)⟩, ⟨389, true, (389203/1000000)⟩, ⟨359, true, (364399/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [54, 74, 80, 24, 55, 48], ⟨247, false, (269817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [55, 75, 81, 25, 83, 14], ⟨457, true, (111837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [56, 76, 82, 26, 81, 13], ⟨578, true, (33029/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [55, 24, 83, 26, 54, 46], ⟨378, false, (82301/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 36, 82, 19, 90, 43, 81], ⟨236, true, (102023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 2, 19, 85, 91, 44, 82], ⟨237, true, (128379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [6, 65, 84, 34, 85, 3], ⟨568, true, (69819/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [54, 12, 33, 83, 45, 78], ⟨346, true, (118281/1000000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (118281/1000000)⟩, ⟨568, true, (69819/500000)⟩, ⟨237, true, (128379/1000000)⟩, ⟨236, true, (102023/1000000)⟩, ⟨378, false, (82301/200000)⟩, ⟨578, true, (33029/200000)⟩, ⟨457, true, (111837/1000000)⟩, ⟨247, false, (269817/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [55, 13, 34, 84, 85, 80, 14], ⟨368, true, (125553/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [55, 69, 28, 83, 4, 78, 44], ⟨367, true, (55219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [55, 44, 79, 2, 96, 28, 27], ⟨26, true, (222373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [56, 45, 80, 3, 27, 95], ⟨36, true, (205563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [57, 46, 81, 4, 85, 82], ⟨136, true, (3658/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [58, 47, 82, 5, 84, 20], ⟨369, true, (226919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,5, true⟩, [59, 48, 83, 6, 59], ⟨456, false, (16443/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,9, true⟩, [60, 49, 84, 7, 59, 81], ⟨469, false, (394441/1000000)⟩⟩]
def state8 : List Endpoint := [⟨469, false, (394441/1000000)⟩, ⟨456, false, (16443/62500)⟩, ⟨369, true, (226919/1000000)⟩, ⟨136, true, (3658/15625)⟩, ⟨36, true, (205563/1000000)⟩, ⟨26, true, (222373/1000000)⟩, ⟨367, true, (55219/500000)⟩, ⟨368, true, (125553/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,8, false⟩, [61, 50, 85, 8, 59, 83], ⟨568, false, (30607/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [62, 51, 86, 9, 59, 57], ⟨569, false, (416709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [62, 23, 4, 10, 62], ⟨369, false, (342223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,8, true⟩, [63, 83, 49, 27, 91, 23], ⟨478, true, (18329/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [63, 13, 11, 89, 14, 94, 30], ⟨267, true, (9343/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,4, true⟩, [17, 80, 12, 11, 59, 20, 57], ⟨246, false, (210301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [18, 81, 13, 12, 31, 20, 89], ⟨456, true, (79841/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [19, 82, 14, 13, 31, 3], ⟨467, true, (6921/62500)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (6921/62500)⟩, ⟨456, true, (79841/500000)⟩, ⟨246, false, (210301/1000000)⟩, ⟨267, true, (9343/62500)⟩, ⟨478, true, (18329/125000)⟩, ⟨369, false, (342223/1000000)⟩, ⟨569, false, (416709/1000000)⟩, ⟨568, false, (30607/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨467, true, (6921/62500)⟩, ⟨456, true, (79841/500000)⟩, ⟨246, false, (210301/1000000)⟩, ⟨267, true, (9343/62500)⟩, ⟨369, false, (342223/1000000)⟩, ⟨569, false, (416709/1000000)⟩, ⟨568, false, (30607/125000)⟩, ⟨469, false, (394441/1000000)⟩, ⟨456, false, (16443/62500)⟩, ⟨369, true, (226919/1000000)⟩, ⟨136, true, (3658/15625)⟩, ⟨36, true, (205563/1000000)⟩, ⟨26, true, (222373/1000000)⟩, ⟨367, true, (55219/500000)⟩, ⟨368, true, (125553/1000000)⟩, ⟨346, true, (118281/1000000)⟩, ⟨568, true, (69819/500000)⟩, ⟨236, true, (102023/1000000)⟩, ⟨457, true, (111837/1000000)⟩, ⟨29, true, (739/5000)⟩, ⟨47, true, (141787/1000000)⟩, ⟨78, true, (364623/1000000)⟩, ⟨24, true, (189507/500000)⟩, ⟨357, true, (26937/250000)⟩, ⟨256, true, (162403/1000000)⟩, ⟨268, true, (7177/62500)⟩, ⟨139, true, (182943/1000000)⟩, ⟨389, false, (1988673743/3125000000)⟩, ⟨358, false, (474369/1000000)⟩, ⟨349, false, (470637699/625000000)⟩, ⟨345, false, (474369/1000000)⟩, ⟨259, false, (25291/40000)⟩, ⟨249, false, (846209/1000000)⟩, ⟨58, false, (855331/1000000)⟩, ⟨38, false, (53148319009/125000000000)⟩, ⟨35, false, (393033/500000)⟩, ⟨28, false, (102829846889/250000000000)⟩, ⟨25, false, (612796214381/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (525631/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (9096881103/31250000000)⟩, ⟨35, true, (525631/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 25, 26, 38, 42, 45, 46, 51, 55, 65, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [7, 40, 46, 0, 22, 12, 19], ⟨27, true, (219897/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,4, true⟩, [8, 41, 47, 1, 3, 33], ⟨247, false, (496761/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [9, 42, 48, 2, 55, 12, 28], ⟨137, true, (55161/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [10, 43, 49, 3, 54, 12], ⟨379, true, (217131/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,6, false⟩, [11, 44, 50, 4, 11], ⟨467, false, (208441/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,3, false⟩, [10, 45, 47, 49, 68, 16, 67], ⟨37, true, (74021/250000)⟩⟩, ⟨.polynomial 0, [18, 67, 62], ⟨24, true, (408373/1000000)⟩⟩, ⟨.polynomial 1, [6, 67, 61], ⟨25, true, (405897/1000000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (405897/1000000)⟩, ⟨24, true, (408373/1000000)⟩, ⟨37, true, (74021/250000)⟩, ⟨467, false, (208441/1000000)⟩, ⟨379, true, (217131/1000000)⟩, ⟨137, true, (55161/200000)⟩, ⟨247, false, (496761/1000000)⟩, ⟨27, true, (219897/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [28, 68, 26], ⟨45, true, (5416/15625)⟩⟩, ⟨.polynomial 55, [65, 33, 10], ⟨245, true, (83017/200000)⟩⟩, ⟨.polynomial 56, [34, 35, 26], ⟨258, true, (416873/1000000)⟩⟩, ⟨.polynomial 3, [26, 61, 12], ⟨345, true, (370963/1000000)⟩⟩, ⟨.polynomial 57, [27, 25, 12], ⟨347, true, (67891/200000)⟩⟩, ⟨.polynomial 5, [42, 9, 59], ⟨347, false, (44289/100000)⟩⟩, ⟨.polynomial 5, [43, 1, 60], ⟨379, false, (160283/500000)⟩⟩, ⟨.polynomial 58, [65, 29, 31], ⟨358, true, (358191/1000000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (358191/1000000)⟩, ⟨379, false, (160283/500000)⟩, ⟨347, false, (44289/100000)⟩, ⟨347, true, (67891/200000)⟩, ⟨345, true, (370963/1000000)⟩, ⟨258, true, (416873/1000000)⟩, ⟨245, true, (83017/200000)⟩, ⟨45, true, (5416/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [39, 12, 58], ⟨359, true, (417879/1000000)⟩⟩, ⟨.polynomial 60, [30, 31, 58], ⟨378, true, (328991/1000000)⟩⟩, ⟨.polynomial 61, [32, 27, 57], ⟨389, true, (13921/31250)⟩⟩, ⟨.polynomial 62, [19, 65, 59], ⟨469, true, (9273/31250)⟩⟩, ⟨.polynomial 8, [85, 4, 83, 77, 54], ⟨235, true, (48329/250000)⟩⟩, ⟨.polynomial 9, [86, 3, 15, 78, 55], ⟨237, true, (136721/1000000)⟩⟩, ⟨.polynomial 63, [87, 3, 84, 79, 56], ⟨239, true, (40277/250000)⟩⟩, ⟨.polynomial 11, [80, 74, 0, 75, 50], ⟨234, true, (24993/200000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (24993/200000)⟩, ⟨239, true, (40277/250000)⟩, ⟨237, true, (136721/1000000)⟩, ⟨235, true, (48329/250000)⟩, ⟨469, true, (9273/31250)⟩, ⟨389, true, (13921/31250)⟩, ⟨378, true, (328991/1000000)⟩, ⟨359, true, (417879/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [39, 7, 75, 74, 54], ⟨369, true, (120127/500000)⟩⟩, ⟨.polynomial 12, [1, 5, 81, 76, 57], ⟨346, true, (30023/250000)⟩⟩, ⟨.polynomial 14, [89, 80, 86, 5, 63], ⟨357, true, (109109/1000000)⟩⟩, ⟨.polynomial 65, [18, 81, 87, 17, 64], ⟨457, true, (115599/1000000)⟩⟩, ⟨.polynomial 15, [88, 17, 87, 82, 65], ⟨578, true, (168589/1000000)⟩⟩, ⟨.polynomial 18, [3, 72, 79, 9, 33], ⟨456, true, (11159/62500)⟩⟩, ⟨.polynomial 19, [17, 68, 12, 76, 15], ⟨478, true, (48481/250000)⟩⟩, ⟨.polynomial 66, [3, 71, 77, 75, 26], ⟨579, true, (9307/100000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (9307/100000)⟩, ⟨478, true, (48481/250000)⟩, ⟨456, true, (11159/62500)⟩, ⟨578, true, (168589/1000000)⟩, ⟨457, true, (115599/1000000)⟩, ⟨357, true, (109109/1000000)⟩, ⟨346, true, (30023/250000)⟩, ⟨369, true, (120127/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (9307/100000)⟩, ⟨478, true, (48481/250000)⟩, ⟨456, true, (11159/62500)⟩, ⟨578, true, (168589/1000000)⟩, ⟨357, true, (109109/1000000)⟩, ⟨346, true, (30023/250000)⟩, ⟨369, true, (120127/500000)⟩, ⟨234, true, (24993/200000)⟩, ⟨239, true, (40277/250000)⟩, ⟨237, true, (136721/1000000)⟩, ⟨235, true, (48329/250000)⟩, ⟨469, true, (9273/31250)⟩, ⟨378, true, (328991/1000000)⟩, ⟨359, true, (417879/1000000)⟩, ⟨347, false, (44289/100000)⟩, ⟨345, true, (370963/1000000)⟩, ⟨245, true, (83017/200000)⟩, ⟨25, true, (405897/1000000)⟩, ⟨24, true, (408373/1000000)⟩, ⟨37, true, (74021/250000)⟩, ⟨137, true, (55161/200000)⟩, ⟨247, false, (496761/1000000)⟩, ⟨267, true, (9343/62500)⟩, ⟨568, false, (30607/125000)⟩, ⟨469, false, (394441/1000000)⟩, ⟨456, false, (16443/62500)⟩, ⟨367, true, (55219/500000)⟩, ⟨236, true, (102023/1000000)⟩, ⟨78, true, (364623/1000000)⟩, ⟨358, false, (474369/1000000)⟩, ⟨349, false, (470637699/625000000)⟩, ⟨345, false, (474369/1000000)⟩, ⟨259, false, (25291/40000)⟩, ⟨249, false, (846209/1000000)⟩, ⟨58, false, (855331/1000000)⟩, ⟨38, false, (53148319009/125000000000)⟩, ⟨35, false, (393033/500000)⟩, ⟨28, false, (102829846889/250000000000)⟩, ⟨25, false, (612796214381/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (525631/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 22, 24, 25, 26, 29, 30, 35, 38, 39, 40, 45, 49, 53, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [49, 40, 6, 44, 24], ⟨379, true, (8811/40000)⟩⟩, ⟨.polynomial 68, [2, 28, 13, 54, 51, 23, 15], ⟨268, true, (18143/125000)⟩⟩, ⟨.polynomial 69, [44, 52, 43, 17, 5, 7, 16], ⟨568, true, (71569/500000)⟩⟩, ⟨.polynomial 26, [44, 61, 31, 51, 58, 7, 32], ⟨67, true, (7837/40000)⟩⟩, ⟨.polynomial 28, [57, 17, 15, 14, 56, 52, 35], ⟨269, true, (33891/100000)⟩⟩, ⟨.polynomial 70, [46, 20, 6, 53, 50, 9, 34], ⟨467, true, (16517/125000)⟩⟩, ⟨.polynomial 32, [16, 17, 54, 58, 33, 52, 36], ⟨256, true, (174489/1000000)⟩⟩, ⟨.polynomial 33, [17, 51, 58, 56, 16, 53, 40], ⟨357, true, (112543/1000000)⟩⟩]
def state14 : List Endpoint := [⟨357, true, (112543/1000000)⟩, ⟨256, true, (174489/1000000)⟩, ⟨467, true, (16517/125000)⟩, ⟨269, true, (33891/100000)⟩, ⟨67, true, (7837/40000)⟩, ⟨568, true, (71569/500000)⟩, ⟨268, true, (18143/125000)⟩, ⟨379, true, (8811/40000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [25, 49, 59, 63, 65, 6, 31], ⟨27, true, (30577/125000)⟩⟩, ⟨.polynomial 35, [25, 49, 2, 53, 62, 9, 34], ⟨279, true, (24131/100000)⟩⟩, ⟨.polynomial 37, [1, 67, 61], ⟨25, true, (53827/125000)⟩⟩, ⟨.polynomial 39, [68, 7, 53], ⟨56, true, (15277/40000)⟩⟩, ⟨.polynomial 40, [8, 67, 53], ⟨78, true, (15277/40000)⟩⟩, ⟨.polynomial 42, [66, 35, 7], ⟨247, true, (11707/31250)⟩⟩, ⟨.polynomial 72, [67, 9, 25], ⟨249, true, (364323/500000)⟩⟩, ⟨.polynomial 43, [8, 13, 12], ⟨258, true, (462771/1000000)⟩⟩]
def state15 : List Endpoint := [⟨258, true, (462771/1000000)⟩, ⟨249, true, (364323/500000)⟩, ⟨247, true, (11707/31250)⟩, ⟨78, true, (15277/40000)⟩, ⟨56, true, (15277/40000)⟩, ⟨25, true, (53827/125000)⟩, ⟨279, true, (24131/100000)⟩, ⟨27, true, (30577/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 73, [67, 6, 16], ⟨259, true, (21369/50000)⟩⟩, ⟨.polynomial 45, [22, 65, 19], ⟨345, true, (97909/250000)⟩⟩, ⟨.polynomial 46, [23, 44, 12], ⟨347, true, (181333/500000)⟩⟩, ⟨.polynomial 47, [11, 18, 19], ⟨359, true, (13309/31250)⟩⟩, ⟨.polynomial 49, [14, 64, 60], ⟨469, true, (39767/125000)⟩⟩, ⟨.polynomial 50, [22, 65, 60], ⟨489, true, (94981/250000)⟩⟩, ⟨.polynomial 74, [64, 22, 62], ⟨569, true, (27907/100000)⟩⟩, ⟨.polynomial 75, [5], ⟨135, false, (152091/250000)⟩⟩]
def state16 : List Endpoint := [⟨135, false, (152091/250000)⟩, ⟨569, true, (27907/100000)⟩, ⟨489, true, (94981/250000)⟩, ⟨469, true, (39767/125000)⟩, ⟨359, true, (13309/31250)⟩, ⟨347, true, (181333/500000)⟩, ⟨345, true, (97909/250000)⟩, ⟨259, true, (21369/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [62, 75, 81, 15, 80, 8], ⟨578, true, (35111/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [61, 17, 82, 44, 60, 54], ⟨378, false, (82241/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 23, 81, 14, 86, 36, 80], ⟨236, true, (103907/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 2, 14, 84, 87, 37, 81], ⟨237, true, (137793/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [49, 22, 50, 81, 82, 78, 40], ⟨368, true, (6859/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,9, false⟩, [62, 8, 24, 82, 62], ⟨269, false, (435073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [63, 9, 25, 83, 37, 79], ⟨346, true, (123253/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,6, false⟩, [63, 31, 21, 82, 4, 79, 37], ⟨367, true, (14533/125000)⟩⟩]
def state17 : List Endpoint := [⟨367, true, (14533/125000)⟩, ⟨346, true, (123253/1000000)⟩, ⟨269, false, (435073/1000000)⟩, ⟨368, true, (6859/50000)⟩, ⟨237, true, (137793/1000000)⟩, ⟨236, true, (103907/1000000)⟩, ⟨378, false, (82241/200000)⟩, ⟨578, true, (35111/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨367, true, (14533/125000)⟩, ⟨346, true, (123253/1000000)⟩, ⟨269, false, (435073/1000000)⟩, ⟨368, true, (6859/50000)⟩, ⟨237, true, (137793/1000000)⟩, ⟨236, true, (103907/1000000)⟩, ⟨378, false, (82241/200000)⟩, ⟨135, false, (152091/250000)⟩, ⟨569, true, (27907/100000)⟩, ⟨489, true, (94981/250000)⟩, ⟨469, true, (39767/125000)⟩, ⟨359, true, (13309/31250)⟩, ⟨347, true, (181333/500000)⟩, ⟨259, true, (21369/50000)⟩, ⟨258, true, (462771/1000000)⟩, ⟨249, true, (364323/500000)⟩, ⟨247, true, (11707/31250)⟩, ⟨25, true, (53827/125000)⟩, ⟨357, true, (112543/1000000)⟩, ⟨67, true, (7837/40000)⟩, ⟨268, true, (18143/125000)⟩, ⟨379, true, (8811/40000)⟩, ⟨456, true, (11159/62500)⟩, ⟨239, true, (40277/250000)⟩, ⟨24, true, (408373/1000000)⟩, ⟨137, true, (55161/200000)⟩, ⟨358, false, (474369/1000000)⟩, ⟨349, false, (470637699/625000000)⟩, ⟨345, false, (474369/1000000)⟩, ⟨249, false, (846209/1000000)⟩, ⟨28, false, (102829846889/250000000000)⟩, ⟨25, false, (612796214381/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 24, 28, 30, 31, 34, 40, 50, 52, 61, 62, 63, 65, 69, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 89, 91, 92] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [28, 22, 38, 1, 47, 24, 17], ⟨26, true, (242549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [29, 23, 39, 2, 5, 17, 42], ⟨267, true, (165071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [30, 24, 40, 3, 25, 17, 15], ⟨269, true, (341557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [31, 25, 41, 4, 42, 14], ⟨369, true, (49343/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,5, true⟩, [32, 26, 42, 5, 32], ⟨456, false, (64529/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,8, false⟩, [33, 27, 43, 6, 31, 42], ⟨568, false, (59971/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,4, true⟩, [33, 16, 2, 7, 33], ⟨346, false, (18817/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [34, 17, 3, 8, 34], ⟨469, false, (383053/1000000)⟩⟩]
def state18 : List Endpoint := [⟨469, false, (383053/1000000)⟩, ⟨346, false, (18817/100000)⟩, ⟨568, false, (59971/250000)⟩, ⟨456, false, (64529/250000)⟩, ⟨369, true, (49343/200000)⟩, ⟨269, true, (341557/1000000)⟩, ⟨267, true, (165071/1000000)⟩, ⟨26, true, (242549/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 4,8, true⟩, [35, 44, 29, 20, 48, 17], ⟨478, true, (97231/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 44, 34, 27, 56, 26, 55], ⟨27, true, (246059/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [16, 44, 13, 10, 22, 1], ⟨467, true, (34251/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, true⟩, [3, 44, 47, 0, 53, 13], ⟨267, false, (40247/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,4, true⟩, [4, 45, 48, 1, 5, 39], ⟨347, false, (21653/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [5, 46, 49, 2, 52, 9], ⟨379, true, (28549/125000)⟩⟩, ⟨.polynomial 1, [4, 59, 55], ⟨25, true, (432059/1000000)⟩⟩, ⟨.polynomial 76, [57, 13, 4], ⟨247, true, (15803/40000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (15803/40000)⟩, ⟨25, true, (432059/1000000)⟩, ⟨379, true, (28549/125000)⟩, ⟨347, false, (21653/50000)⟩, ⟨267, false, (40247/200000)⟩, ⟨467, true, (34251/250000)⟩, ⟨27, true, (246059/1000000)⟩, ⟨478, true, (97231/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 77, [58, 13, 26], ⟨249, true, (752693/1000000)⟩⟩, ⟨.polynomial 78, [15, 37, 51], ⟨278, true, (80643/200000)⟩⟩, ⟨.polynomial 57, [19, 18, 7], ⟨347, true, (376521/1000000)⟩⟩, ⟨.polynomial 57, [6, 20, 19], ⟨467, false, (193543/1000000)⟩⟩, ⟨.polynomial 5, [1, 6, 56], ⟨349, true, (697913/1000000)⟩⟩, ⟨.polynomial 5, [48, 7, 57], ⟨347, false, (431629/1000000)⟩⟩, ⟨.polynomial 5, [49, 3, 58], ⟨379, false, (567/2000)⟩⟩, ⟨.polynomial 60, [23, 26, 57], ⟨378, true, (86611/250000)⟩⟩]
def state20 : List Endpoint := [⟨378, true, (86611/250000)⟩, ⟨379, false, (567/2000)⟩, ⟨347, false, (431629/1000000)⟩, ⟨349, true, (697913/1000000)⟩, ⟨467, false, (193543/1000000)⟩, ⟨347, true, (376521/1000000)⟩, ⟨278, true, (80643/200000)⟩, ⟨249, true, (752693/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [13, 60, 57], ⟨469, true, (80751/250000)⟩⟩, ⟨.polynomial 79, [72, 39, 10, 68, 55], ⟨235, true, (101161/500000)⟩⟩, ⟨.polynomial 80, [73, 8, 16, 69, 56], ⟨237, true, (146801/1000000)⟩⟩, ⟨.polynomial 81, [28, 13, 6, 27, 5], ⟨369, true, (31651/125000)⟩⟩, ⟨.polynomial 82, [27, 28, 47, 33, 16], ⟨36, true, (120649/500000)⟩⟩, ⟨.polynomial 83, [34, 4, 71, 1, 31], ⟨346, true, (65633/500000)⟩⟩, ⟨.polynomial 18, [0, 38, 68, 5, 25], ⟨369, true, (258301/1000000)⟩⟩, ⟨.polynomial 84, [15, 64, 29, 67, 11], ⟨279, true, (269157/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (269157/1000000)⟩, ⟨369, true, (258301/1000000)⟩, ⟨346, true, (65633/500000)⟩, ⟨36, true, (120649/500000)⟩, ⟨369, true, (31651/125000)⟩, ⟨237, true, (146801/1000000)⟩, ⟨235, true, (101161/500000)⟩, ⟨469, true, (80751/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (269157/1000000)⟩, ⟨369, true, (258301/1000000)⟩, ⟨36, true, (120649/500000)⟩, ⟨237, true, (146801/1000000)⟩, ⟨235, true, (101161/500000)⟩, ⟨469, true, (80751/250000)⟩, ⟨378, true, (86611/250000)⟩, ⟨379, false, (567/2000)⟩, ⟨347, false, (431629/1000000)⟩, ⟨467, false, (193543/1000000)⟩, ⟨347, true, (376521/1000000)⟩, ⟨249, true, (752693/1000000)⟩, ⟨25, true, (432059/1000000)⟩, ⟨267, false, (40247/200000)⟩, ⟨568, false, (59971/250000)⟩, ⟨267, true, (165071/1000000)⟩, ⟨367, true, (14533/125000)⟩, ⟨236, true, (103907/1000000)⟩, ⟨569, true, (27907/100000)⟩, ⟨349, false, (470637699/625000000)⟩, ⟨345, false, (474369/1000000)⟩, ⟨249, false, (846209/1000000)⟩, ⟨25, false, (612796214381/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 20, 26, 30, 32, 37, 40, 59, 60, 61, 63, 64, 65, 66, 68, 70, 72, 73, 74, 76, 77] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 85, [10, 24, 16, 26, 9], ⟨379, true, (236789/1000000)⟩⟩, ⟨.polynomial 85, [11, 25, 17, 27, 8], ⟨467, true, (80827/500000)⟩⟩, ⟨.polynomial 19, [12, 25, 8, 28, 9], ⟨478, true, (237163/1000000)⟩⟩, ⟨.polynomial 68, [0, 20, 9, 33, 31, 18, 11], ⟨268, true, (33461/200000)⟩⟩, ⟨.polynomial 86, [31, 4, 22, 7, 5, 33, 17], ⟨359, true, (27959/62500)⟩⟩, ⟨.polynomial 28, [35, 0, 10, 9, 16, 32, 25], ⟨269, true, (37303/100000)⟩⟩, ⟨.polynomial 71, [18, 31, 35, 37, 38, 2, 20], ⟨27, true, (13421/50000)⟩⟩, ⟨.polynomial 87, [26, 6, 33], ⟨347, false, (6613/15625)⟩⟩]
def state22 : List Endpoint := [⟨347, false, (6613/15625)⟩, ⟨27, true, (13421/50000)⟩, ⟨269, true, (37303/100000)⟩, ⟨359, true, (27959/62500)⟩, ⟨268, true, (33461/200000)⟩, ⟨478, true, (237163/1000000)⟩, ⟨467, true, (80827/500000)⟩, ⟨379, true, (236789/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [6, 34, 32], ⟨469, true, (173827/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [31, 38, 41, 2, 11, 26, 36], ⟨367, true, (117161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,7, false⟩, [31, 1, 4, 40, 13, 2, 9], ⟨367, false, (14563/125000)⟩⟩]
def state23 : List Endpoint := [⟨367, false, (14563/125000)⟩, ⟨367, true, (117161/1000000)⟩, ⟨469, true, (173827/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 1) (u := 0) (low := (117161/1000000)) (high := (14563/125000))
    hstate23 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP hEQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmmpmmm
