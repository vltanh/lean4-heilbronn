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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmpmmmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmmmpmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10747676330437/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4257210599409/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2045908679/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((119540289/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((4393100942809/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-339137473707/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((795085723037/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((119897817319069/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52419983621/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (2630406021/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (76849235168343/125500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52778314233/63001000000)⟩, ⟨28, false, (139941631/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106928517/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4737129188943/11000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (43597060849/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43597060849/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52778314233/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52778314233/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43861988337/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43861988337/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (3131701733623/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((3131701733623/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (144071483/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((144071483/251000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52419983621/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52419983621/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52453441921/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52453441921/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2630406021/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2630406021/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (76849235168343/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((76849235168343/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52778314233/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52778314233/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (139941631/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((139941631/251000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (106928517/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-106928517/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (4737129188943/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-4737129188943/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,8,9⟩
def clause : Clause := [[(1,[135, 389]), (-1,[358, 139]), (-1,[359, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 9 3 5 1 8
def clause : Clause := [[(-1,[135, 489]), (1,[158, 349]), (-1,[138, 459]), (-1,[358, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def terms : SignedPoly := earSupportTerms (4,8,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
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
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 4 8 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 85, 78], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [96, 87, 94, 92, 29], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [97, 85, 96, 92, 27], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [94, 81, 93, 88, 24], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [87, 84, 86, 85, 23], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [79, 72, 78, 73, 17], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [101, 62, 97, 80, 24], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [67, 59, 65, 64, 18], ⟨358, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨234, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨568, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 59, 63, 60, 17], ⟨389, true, (124763/1000000)⟩⟩, ⟨.polynomial 9, [3, 49, 76, 67, 19], ⟨248, true, (112187/1000000)⟩⟩, ⟨.polynomial 10, [69, 50, 68, 52, 20], ⟨148, true, (10877/62500)⟩⟩, ⟨.polynomial 11, [102, 76, 95, 88, 39], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [96, 76, 95, 77, 40], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [8, 46, 96, 50, 16], ⟨59, true, (4457/40000)⟩⟩, ⟨.polynomial 14, [12, 51, 94, 71, 21], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 15, [96, 57, 95, 4, 15], ⟨14, true, (136269/1000000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (136269/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨59, true, (4457/40000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (10877/62500)⟩, ⟨248, true, (112187/1000000)⟩, ⟨389, true, (124763/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [101, 48, 94, 55, 15], ⟨16, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [84, 47, 78, 58, 21], ⟨279, true, (129973/1000000)⟩⟩, ⟨.polynomial 18, [89, 102, 61, 112, 87, 3, 41], ⟨127, true, (139251/1000000)⟩⟩, ⟨.polynomial 19, [56, 12, 70, 102, 74, 100, 28], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 20, [55, 13, 68, 103, 75, 98, 39], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 21, [51, 93, 61, 86, 62, 85, 35], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 22, [107, 73, 57, 20, 8, 76, 31], ⟨69, true, (33599/250000)⟩⟩, ⟨.polynomial 23, [13, 71, 63, 99, 90, 72, 35], ⟨346, true, (115143/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (115143/1000000)⟩, ⟨69, true, (33599/250000)⟩, ⟨478, true, (6461/62500)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨127, true, (139251/1000000)⟩, ⟨279, true, (129973/1000000)⟩, ⟨16, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [109, 15, 102, 79, 107, 72, 48], ⟨568, true, (30101/200000)⟩⟩, ⟨.polynomial 25, [119, 68, 90, 9, 109, 96, 31], ⟨27, true, (68529/500000)⟩⟩, ⟨.polynomial 26, [11, 4, 107, 72, 109, 69, 29], ⟨47, true, (60661/500000)⟩⟩, ⟨.polynomial 27, [84, 67, 79, 71, 19, 69, 37], ⟨158, true, (301767/1000000)⟩⟩, ⟨.polynomial 28, [117, 60, 73, 11, 115, 67, 49], ⟨146, true, (64663/500000)⟩⟩, ⟨.polynomial 29, [8, 109, 114, 80, 25, 66, 54], ⟨169, true, (57/500)⟩⟩, ⟨.polynomial 30, [22, 109, 113, 80, 23, 66, 55], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 31, [3, 79, 83, 66, 23, 1, 40], ⟨689, true, (135519/1000000)⟩⟩]
def state3 : List Endpoint := [⟨689, true, (135519/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩, ⟨146, true, (64663/500000)⟩, ⟨158, true, (301767/1000000)⟩, ⟨47, true, (60661/500000)⟩, ⟨27, true, (68529/500000)⟩, ⟨568, true, (30101/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨689, true, (135519/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩, ⟨146, true, (64663/500000)⟩, ⟨47, true, (60661/500000)⟩, ⟨27, true, (68529/500000)⟩, ⟨568, true, (30101/200000)⟩, ⟨346, true, (115143/1000000)⟩, ⟨69, true, (33599/250000)⟩, ⟨478, true, (6461/62500)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨127, true, (139251/1000000)⟩, ⟨279, true, (129973/1000000)⟩, ⟨16, true, (102863/1000000)⟩, ⟨14, true, (136269/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨258, false, (2630406021/3150050000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (76849235168343/125500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52778314233/63001000000)⟩, ⟨28, false, (139941631/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4737129188943/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 89, 90, 92, 94, 95, 97, 98, 99, 102, 103, 106, 107, 108, 110, 112, 115, 116, 117, 119, 120, 123, 124, 125, 127] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 49, 67, 52, 19, 50, 25], ⟨379, true, (60277/500000)⟩⟩, ⟨.polynomial 33, [88, 50, 55, 12, 87, 1, 24], ⟨67, true, (98717/1000000)⟩⟩, ⟨.polynomial 34, [7, 88, 77], ⟨25, true, (161529/500000)⟩⟩, ⟨.polynomial 35, [7, 89, 66], ⟨45, true, (153661/500000)⟩⟩, ⟨.polynomial 36, [90, 2, 58], ⟨56, true, (284717/1000000)⟩⟩, ⟨.polynomial 37, [91, 45, 22], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 38, [20, 89, 57], ⟨18, true, (288863/1000000)⟩⟩, ⟨.polynomial 39, [5, 90, 8], ⟨78, true, (287651/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (287651/1000000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨78, false, (10193/15625)⟩, ⟨56, true, (284717/1000000)⟩, ⟨45, true, (153661/500000)⟩, ⟨25, true, (161529/500000)⟩, ⟨67, true, (98717/1000000)⟩, ⟨379, true, (60277/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [90, 84, 18], ⟨235, true, (320179/1000000)⟩⟩, ⟨.polynomial 41, [84, 21, 65], ⟨125, true, (325251/1000000)⟩⟩, ⟨.polynomial 42, [86, 83, 16], ⟨258, true, (67301/200000)⟩⟩, ⟨.polynomial 43, [86, 24, 63], ⟨259, true, (315973/1000000)⟩⟩, ⟨.polynomial 44, [43, 30, 68], ⟨137, false, (10193/15625)⟩⟩, ⟨.polynomial 45, [31, 12, 65], ⟨359, true, (344697/1000000)⟩⟩, ⟨.polynomial 46, [83, 79, 16], ⟨139, true, (3/10)⟩⟩, ⟨.polynomial 47, [24, 73, 64], ⟨489, true, (9043/31250)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (9043/31250)⟩, ⟨139, true, (3/10)⟩, ⟨359, true, (344697/1000000)⟩, ⟨137, false, (10193/15625)⟩, ⟨259, true, (315973/1000000)⟩, ⟨258, true, (67301/200000)⟩, ⟨125, true, (325251/1000000)⟩, ⟨235, true, (320179/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [69, 57], ⟨59, true, (27999/250000)⟩⟩, ⟨.polynomial 49, [10, 11], ⟨17, true, (104659/1000000)⟩⟩, ⟨.polynomial 50, [85, 5], ⟨378, true, (20217/200000)⟩⟩, ⟨.polynomial 51, [83], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 52, [90], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [69, 99, 110, 112, 68, 63], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [69, 97, 108, 27, 115, 66], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [70, 98, 109, 28, 45, 63], ⟨78, false, (626307/1000000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨378, true, (20217/200000)⟩, ⟨17, true, (104659/1000000)⟩, ⟨59, true, (27999/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [71, 99, 110, 29, 72, 60], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [72, 100, 111, 30, 71, 59], ⟨278, false, (342543/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 101, 112, 31, 116, 17], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [74, 102, 113, 32, 112, 16], ⟨578, true, (69447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [73, 35, 117, 49, 10, 96, 88], ⟨167, true, (461/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 39, 24, 50, 113, 14, 84], ⟨169, true, (160241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [7, 96, 28, 51, 115, 49, 2], ⟨568, true, (203307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 96, 39, 52, 119, 102, 15], ⟨468, true, (13813/100000)⟩⟩]
def state7 : List Endpoint := [⟨468, true, (13813/100000)⟩, ⟨568, true, (203307/1000000)⟩, ⟨169, true, (160241/1000000)⟩, ⟨167, true, (461/4000)⟩, ⟨578, true, (69447/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨278, false, (342543/500000)⟩, ⟨247, false, (597/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 97, 40, 53, 24, 13, 81], ⟨678, true, (116049/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 96, 119, 37, 117, 92, 88], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [12, 88, 32, 120, 122, 96, 2], ⟨478, true, (25801/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [13, 89, 33, 121, 120, 4], ⟨578, true, (139781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [76, 5, 119, 31, 76], ⟨56, false, (145047/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [77, 6, 120, 32, 53, 30], ⟨16, true, (52637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [77, 89, 121, 0, 34, 102, 100], ⟨456, true, (71221/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 6, 122, 37, 132, 120, 119], ⟨236, true, (120619/1000000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (120619/1000000)⟩, ⟨456, true, (71221/500000)⟩, ⟨16, true, (52637/500000)⟩, ⟨56, false, (145047/250000)⟩, ⟨578, true, (139781/1000000)⟩, ⟨478, true, (25801/200000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨678, true, (116049/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨236, true, (120619/1000000)⟩, ⟨456, true, (71221/500000)⟩, ⟨56, false, (145047/250000)⟩, ⟨578, true, (139781/1000000)⟩, ⟨478, true, (25801/200000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (13813/100000)⟩, ⟨568, true, (203307/1000000)⟩, ⟨169, true, (160241/1000000)⟩, ⟨167, true, (461/4000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨278, false, (342543/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (27999/250000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (3/10)⟩, ⟨359, true, (344697/1000000)⟩, ⟨259, true, (315973/1000000)⟩, ⟨125, true, (325251/1000000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨56, true, (284717/1000000)⟩, ⟨45, true, (153661/500000)⟩, ⟨25, true, (161529/500000)⟩, ⟨379, true, (60277/500000)⟩, ⟨689, true, (135519/1000000)⟩, ⟨146, true, (64663/500000)⟩, ⟨14, true, (136269/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4737129188943/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 28, 30, 33, 35, 36, 37, 39, 40, 43, 55, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 87, 89, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126, 128, 129, 130, 132, 133] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [45, 1, 77, 79, 80, 22], ⟨126, true, (50941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [46, 2, 78, 80, 79, 22], ⟨269, true, (68063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 31, 1, 81, 83, 74, 70], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [45, 31, 1, 77, 92, 26, 86], ⟨16, true, (61709/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 63, 73, 14, 94, 30, 93], ⟨27, true, (16623/100000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [45, 60, 2, 75, 32, 10, 59], ⟨679, true, (100809/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [45, 14, 73, 76, 77, 26], ⟨356, true, (69999/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [46, 15, 74, 77, 48, 65], ⟨156, false, (627687/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, false, (627687/1000000)⟩, ⟨356, true, (69999/500000)⟩, ⟨679, true, (100809/1000000)⟩, ⟨27, true, (16623/100000)⟩, ⟨16, true, (61709/500000)⟩, ⟨368, true, (22547/200000)⟩, ⟨269, true, (68063/500000)⟩, ⟨126, true, (50941/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 67, 70, 73, 95, 32, 4], ⟨67, true, (128991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 68, 71, 74, 95, 93, 32], ⟨78, true, (347837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [46, 64, 71, 14, 40, 33, 93], ⟨17, true, (124943/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 20, 68, 70, 42, 79, 8], ⟨378, true, (2147/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [46, 6, 68, 69, 76, 18, 30], ⟨478, true, (13107/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 67, 69, 16, 84, 81, 32], ⟨137, true, (169507/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 68, 70, 17, 7, 11, 81], ⟨367, true, (6373/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 69, 71, 18, 75, 70, 23], ⟨167, true, (131579/1000000)⟩⟩]
def state10 : List Endpoint := [⟨167, true, (131579/1000000)⟩, ⟨367, true, (6373/62500)⟩, ⟨137, true, (169507/500000)⟩, ⟨478, true, (13107/100000)⟩, ⟨378, true, (2147/15625)⟩, ⟨17, true, (124943/1000000)⟩, ⟨78, true, (347837/1000000)⟩, ⟨67, true, (128991/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [11, 101, 92], ⟨25, true, (35223/100000)⟩⟩, ⟨.polynomial 54, [104, 99, 23], ⟨48, true, (32413/100000)⟩⟩, ⟨.polynomial 55, [103, 9, 75], ⟨56, true, (314991/1000000)⟩⟩, ⟨.polynomial 0, [68, 0, 101], ⟨568, false, (58563/125000)⟩⟩, ⟨.polynomial 56, [16, 102, 75], ⟨18, true, (154709/500000)⟩⟩, ⟨.polynomial 57, [21, 98, 14], ⟨235, true, (353617/1000000)⟩⟩, ⟨.polynomial 58, [22, 97, 7], ⟨237, true, (315587/1000000)⟩⟩, ⟨.polynomial 59, [100, 97, 30], ⟨258, true, (389307/1000000)⟩⟩]
def state11 : List Endpoint := [⟨258, true, (389307/1000000)⟩, ⟨237, true, (315587/1000000)⟩, ⟨235, true, (353617/1000000)⟩, ⟨18, true, (154709/500000)⟩, ⟨568, false, (58563/125000)⟩, ⟨56, true, (314991/1000000)⟩, ⟨48, true, (32413/100000)⟩, ⟨25, true, (35223/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [34, 51, 80], ⟨359, true, (350247/1000000)⟩⟩, ⟨.polynomial 61, [95, 22, 80], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 62, [96, 93, 34], ⟨139, true, (346241/1000000)⟩⟩, ⟨.polynomial 63, [89, 88, 32], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 64, [15, 89, 82], ⟨489, true, (31707/100000)⟩⟩, ⟨.polynomial 65, [88, 86, 13], ⟨156, true, (317579/1000000)⟩⟩, ⟨.polynomial 66, [87, 86, 24], ⟨569, true, (286809/1000000)⟩⟩, ⟨.polynomial 2, [121, 115, 14, 63, 83], ⟨28, true, (112697/1000000)⟩⟩]
def state12 : List Endpoint := [⟨28, true, (112697/1000000)⟩, ⟨569, true, (286809/1000000)⟩, ⟨156, true, (317579/1000000)⟩, ⟨489, true, (31707/100000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (346241/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (350247/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨28, true, (112697/1000000)⟩, ⟨569, true, (286809/1000000)⟩, ⟨156, true, (317579/1000000)⟩, ⟨489, true, (31707/100000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (346241/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (350247/1000000)⟩, ⟨258, true, (389307/1000000)⟩, ⟨237, true, (315587/1000000)⟩, ⟨235, true, (353617/1000000)⟩, ⟨18, true, (154709/500000)⟩, ⟨568, false, (58563/125000)⟩, ⟨56, true, (314991/1000000)⟩, ⟨48, true, (32413/100000)⟩, ⟨25, true, (35223/100000)⟩, ⟨167, true, (131579/1000000)⟩, ⟨367, true, (6373/62500)⟩, ⟨137, true, (169507/500000)⟩, ⟨478, true, (13107/100000)⟩, ⟨378, true, (2147/15625)⟩, ⟨17, true, (124943/1000000)⟩, ⟨78, true, (347837/1000000)⟩, ⟨67, true, (128991/1000000)⟩, ⟨27, true, (16623/100000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨56, false, (145047/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (203307/1000000)⟩, ⟨278, false, (342543/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (27999/250000)⟩, ⟨45, true, (153661/500000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 32, 34, 37, 39, 43, 44, 45, 46, 47, 48, 49, 57, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 119, 120, 121, 122] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [85, 80, 38, 13, 52], ⟨36, true, (108567/1000000)⟩⟩, ⟨.polynomial 4, [83, 82, 36, 12, 51], ⟨15, true, (113173/1000000)⟩⟩, ⟨.polynomial 6, [89, 39, 87, 81, 51], ⟨38, true, (6229/62500)⟩⟩, ⟨.polynomial 7, [76, 9, 75, 74, 37], ⟨358, true, (14069/100000)⟩⟩, ⟨.polynomial 11, [89, 79, 87, 14, 60], ⟨357, true, (353/2500)⟩⟩, ⟨.polynomial 12, [88, 13, 87, 80, 61], ⟨578, true, (14601/100000)⟩⟩, ⟨.polynomial 67, [77, 72, 2, 74, 46], ⟨345, true, (61949/500000)⟩⟩, ⟨.polynomial 16, [20, 65, 87, 9, 19], ⟨16, true, (125567/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (125567/1000000)⟩, ⟨345, true, (61949/500000)⟩, ⟨578, true, (14601/100000)⟩, ⟨357, true, (353/2500)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨15, true, (113173/1000000)⟩, ⟨36, true, (108567/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [69, 7, 13, 21, 15, 0, 53], ⟨69, true, (93063/500000)⟩⟩, ⟨.polynomial 69, [69, 6, 26, 91, 4, 89, 40], ⟨356, true, (74377/500000)⟩⟩, ⟨.polynomial 70, [76, 35, 6, 88, 82, 86, 43], ⟨268, true, (53841/500000)⟩⟩, ⟨.polynomial 26, [9, 30, 22, 78, 93, 75, 51], ⟨47, true, (129099/1000000)⟩⟩, ⟨.polynomial 71, [99, 14, 22, 4, 27, 82, 67], ⟨126, true, (121729/1000000)⟩⟩, ⟨.polynomial 28, [49, 71, 79, 5, 27, 15, 65], ⟨146, true, (163373/1000000)⟩⟩, ⟨.polynomial 72, [12, 71, 25, 73, 96, 41, 54], ⟨79, true, (36181/250000)⟩⟩, ⟨.polynomial 32, [86, 72, 21, 74, 11, 42, 55], ⟨379, true, (26007/200000)⟩⟩]
def state14 : List Endpoint := [⟨379, true, (26007/200000)⟩, ⟨79, true, (36181/250000)⟩, ⟨146, true, (163373/1000000)⟩, ⟨126, true, (121729/1000000)⟩, ⟨47, true, (129099/1000000)⟩, ⟨268, true, (53841/500000)⟩, ⟨356, true, (74377/500000)⟩, ⟨69, true, (93063/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 35, [4, 99, 83], ⟨45, true, (315099/1000000)⟩⟩, ⟨.polynomial 38, [9, 97, 75], ⟨18, true, (311567/1000000)⟩⟩, ⟨.polynomial 40, [43, 94, 8], ⟨235, true, (362373/1000000)⟩⟩, ⟨.polynomial 42, [95, 8, 47], ⟨258, true, (403989/1000000)⟩⟩, ⟨.polynomial 73, [14, 79, 77], ⟨589, true, (33201/100000)⟩⟩, ⟨.polynomial 48, [22, 47], ⟨59, true, (124147/1000000)⟩⟩, ⟨.polynomial 74, [31, 52], ⟨234, true, (131417/1000000)⟩⟩, ⟨.polynomial 52, [16], ⟨135, false, (438051/500000)⟩⟩]
def state15 : List Endpoint := [⟨135, false, (438051/500000)⟩, ⟨234, true, (131417/1000000)⟩, ⟨59, true, (124147/1000000)⟩, ⟨589, true, (33201/100000)⟩, ⟨258, true, (403989/1000000)⟩, ⟨235, true, (362373/1000000)⟩, ⟨18, true, (311567/1000000)⟩, ⟨45, true, (315099/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [80, 99, 107, 48, 24, 76], ⟨78, false, (625033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 100, 108, 49, 110, 6], ⟨357, true, (7119/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [82, 101, 109, 50, 108, 6], ⟨578, true, (147989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 17, 40, 26, 108, 32, 88], ⟨169, true, (23001/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [60, 45, 51, 27, 110, 24, 1], ⟨568, true, (231837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 98, 20, 28, 43, 101, 32], ⟨468, true, (3701/25000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [84, 99, 21, 29, 52, 50, 87], ⟨678, true, (32849/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 98, 114, 19, 112, 35, 92], ⟨179, true, (15181/125000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨678, true, (32849/250000)⟩, ⟨468, true, (3701/25000)⟩, ⟨568, true, (231837/1000000)⟩, ⟨169, true, (23001/125000)⟩, ⟨578, true, (147989/1000000)⟩, ⟨357, true, (7119/50000)⟩, ⟨78, false, (625033/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨179, true, (15181/125000)⟩, ⟨678, true, (32849/250000)⟩, ⟨468, true, (3701/25000)⟩, ⟨568, true, (231837/1000000)⟩, ⟨169, true, (23001/125000)⟩, ⟨357, true, (7119/50000)⟩, ⟨78, false, (625033/1000000)⟩, ⟨135, false, (438051/500000)⟩, ⟨234, true, (131417/1000000)⟩, ⟨59, true, (124147/1000000)⟩, ⟨589, true, (33201/100000)⟩, ⟨18, true, (311567/1000000)⟩, ⟨45, true, (315099/1000000)⟩, ⟨379, true, (26007/200000)⟩, ⟨79, true, (36181/250000)⟩, ⟨146, true, (163373/1000000)⟩, ⟨126, true, (121729/1000000)⟩, ⟨268, true, (53841/500000)⟩, ⟨356, true, (74377/500000)⟩, ⟨16, true, (125567/1000000)⟩, ⟨345, true, (61949/500000)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, true, (317579/1000000)⟩, ⟨489, true, (31707/100000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (346241/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨237, true, (315587/1000000)⟩, ⟨56, true, (314991/1000000)⟩, ⟨48, true, (32413/100000)⟩, ⟨25, true, (35223/100000)⟩, ⟨167, true, (131579/1000000)⟩, ⟨137, true, (169507/500000)⟩, ⟨17, true, (124943/1000000)⟩, ⟨67, true, (128991/1000000)⟩, ⟨56, false, (145047/250000)⟩, ⟨278, false, (342543/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 28, 29, 34, 35, 36, 37, 38, 41, 45, 46, 47, 48, 50, 53, 55, 58, 61, 64, 65, 66, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 60, 35, 82, 30, 66, 2], ⟨478, true, (138871/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [37, 61, 36, 83, 82, 4], ⟨578, true, (29681/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [55, 5, 81, 31, 55], ⟨56, false, (275829/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [56, 6, 82, 32, 54, 13], ⟨689, false, (108319/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [56, 62, 83, 23, 16, 72, 70], ⟨456, true, (143403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [57, 63, 84, 24, 19, 5, 62], ⟨679, true, (102901/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 7, 85, 41, 92, 34, 84], ⟨236, true, (126119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 22, 23, 84, 85, 79, 34], ⟨368, true, (114829/1000000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (114829/1000000)⟩, ⟨236, true, (126119/1000000)⟩, ⟨679, true, (102901/1000000)⟩, ⟨456, true, (143403/1000000)⟩, ⟨689, false, (108319/250000)⟩, ⟨56, false, (275829/500000)⟩, ⟨578, true, (29681/200000)⟩, ⟨478, true, (138871/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [56, 66, 25, 24, 84, 33, 32], ⟨469, true, (13981/40000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [46, 10, 26, 82, 94, 43, 20], ⟨16, true, (127691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 33, 80, 28, 49, 55], ⟨456, false, (103979/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 73, 44, 16, 97, 42, 96], ⟨27, true, (19331/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [58, 16, 81, 82, 19, 73], ⟨156, false, (627401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 75, 77, 80, 96, 42, 3], ⟨67, true, (33647/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 76, 78, 81, 44, 95, 25], ⟨78, true, (75113/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 47, 75, 77, 36, 42, 7], ⟨378, true, (147513/1000000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (147513/1000000)⟩, ⟨78, true, (75113/200000)⟩, ⟨67, true, (33647/250000)⟩, ⟨156, false, (627401/1000000)⟩, ⟨27, true, (19331/100000)⟩, ⟨456, false, (103979/250000)⟩, ⟨16, true, (127691/1000000)⟩, ⟨469, true, (13981/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [57, 73, 75, 14, 87, 43, 42], ⟨137, true, (362043/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 74, 76, 15, 35, 9, 86], ⟨367, true, (51713/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [59, 75, 77, 16, 41, 76, 22], ⟨167, true, (71349/500000)⟩⟩, ⟨.polynomial 75, [43, 63], ⟨148, true, (219459/1000000)⟩⟩, ⟨.polynomial 53, [8, 102, 94], ⟨25, true, (37931/100000)⟩⟩, ⟨.polynomial 54, [104, 100, 23], ⟨48, true, (8351/25000)⟩⟩, ⟨.polynomial 55, [104, 8, 82], ⟨56, true, (80147/250000)⟩⟩, ⟨.polynomial 0, [76, 0, 102], ⟨568, false, (462907/1000000)⟩⟩]
def state19 : List Endpoint := [⟨568, false, (462907/1000000)⟩, ⟨56, true, (80147/250000)⟩, ⟨48, true, (8351/25000)⟩, ⟨25, true, (37931/100000)⟩, ⟨148, true, (219459/1000000)⟩, ⟨167, true, (71349/500000)⟩, ⟨367, true, (51713/500000)⟩, ⟨137, true, (362043/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [14, 103, 82], ⟨18, true, (313691/1000000)⟩⟩, ⟨.polynomial 57, [18, 100, 43], ⟨235, true, (367873/1000000)⟩⟩, ⟨.polynomial 58, [19, 99, 8], ⟨237, true, (64509/200000)⟩⟩, ⟨.polynomial 76, [104, 102, 22], ⟨245, true, (329403/1000000)⟩⟩, ⟨.polynomial 60, [33, 41, 87], ⟨359, true, (73083/200000)⟩⟩, ⟨.polynomial 61, [99, 21, 87], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 62, [100, 99, 34], ⟨139, true, (46251/125000)⟩⟩, ⟨.polynomial 63, [95, 94, 31], ⟨149, true, (38431/125000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (38431/125000)⟩, ⟨139, true, (46251/125000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (73083/200000)⟩, ⟨245, true, (329403/1000000)⟩, ⟨237, true, (64509/200000)⟩, ⟨235, true, (367873/1000000)⟩, ⟨18, true, (313691/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 64, [31, 95, 89], ⟨489, true, (324871/1000000)⟩⟩, ⟨.polynomial 65, [95, 93, 14], ⟨156, true, (164349/500000)⟩⟩, ⟨.polynomial 66, [94, 93, 28], ⟨569, true, (288901/1000000)⟩⟩, ⟨.polynomial 77, [33, 94, 92], ⟨589, true, (66881/200000)⟩⟩, ⟨.polynomial 2, [122, 117, 15, 58, 91], ⟨28, true, (58383/500000)⟩⟩, ⟨.polynomial 3, [121, 116, 59, 14, 90], ⟨36, true, (110089/1000000)⟩⟩, ⟨.polynomial 4, [119, 118, 47, 13, 89], ⟨15, true, (118067/1000000)⟩⟩, ⟨.polynomial 6, [125, 60, 123, 117, 89], ⟨38, true, (10309/100000)⟩⟩]
def state21 : List Endpoint := [⟨38, true, (10309/100000)⟩, ⟨15, true, (118067/1000000)⟩, ⟨36, true, (110089/1000000)⟩, ⟨28, true, (58383/500000)⟩, ⟨589, true, (66881/200000)⟩, ⟨569, true, (288901/1000000)⟩, ⟨156, true, (164349/500000)⟩, ⟨489, true, (324871/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨38, true, (10309/100000)⟩, ⟨15, true, (118067/1000000)⟩, ⟨36, true, (110089/1000000)⟩, ⟨28, true, (58383/500000)⟩, ⟨589, true, (66881/200000)⟩, ⟨569, true, (288901/1000000)⟩, ⟨156, true, (164349/500000)⟩, ⟨489, true, (324871/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (46251/125000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (73083/200000)⟩, ⟨245, true, (329403/1000000)⟩, ⟨237, true, (64509/200000)⟩, ⟨235, true, (367873/1000000)⟩, ⟨18, true, (313691/1000000)⟩, ⟨568, false, (462907/1000000)⟩, ⟨56, true, (80147/250000)⟩, ⟨48, true, (8351/25000)⟩, ⟨25, true, (37931/100000)⟩, ⟨148, true, (219459/1000000)⟩, ⟨167, true, (71349/500000)⟩, ⟨367, true, (51713/500000)⟩, ⟨137, true, (362043/1000000)⟩, ⟨378, true, (147513/1000000)⟩, ⟨78, true, (75113/200000)⟩, ⟨67, true, (33647/250000)⟩, ⟨27, true, (19331/100000)⟩, ⟨456, false, (103979/250000)⟩, ⟨469, true, (13981/40000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (126119/1000000)⟩, ⟨689, false, (108319/250000)⟩, ⟨56, false, (275829/500000)⟩, ⟨478, true, (138871/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨568, true, (231837/1000000)⟩, ⟨169, true, (23001/125000)⟩, ⟨78, false, (625033/1000000)⟩, ⟨135, false, (438051/500000)⟩, ⟨234, true, (131417/1000000)⟩, ⟨45, true, (315099/1000000)⟩, ⟨345, true, (61949/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 36, 37, 39, 40, 43, 44, 46, 47, 48, 52, 60, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 7, [42, 10, 76, 75, 45], ⟨358, true, (35303/250000)⟩⟩, ⟨.polynomial 78, [41, 72, 13, 77, 45], ⟨248, true, (140053/1000000)⟩⟩, ⟨.polynomial 11, [90, 80, 88, 16, 63], ⟨357, true, (71561/500000)⟩⟩, ⟨.polynomial 79, [91, 74, 44, 2, 61], ⟨345, true, (62201/500000)⟩⟩, ⟨.polynomial 80, [90, 40, 89, 69, 37], ⟨578, true, (1951/12500)⟩⟩, ⟨.polynomial 16, [22, 68, 88, 11, 21], ⟨16, true, (32611/250000)⟩⟩, ⟨.polynomial 81, [87, 11, 85, 35, 34], ⟨269, true, (142753/1000000)⟩⟩, ⟨.polynomial 68, [73, 9, 16, 24, 18, 1, 46], ⟨69, true, (12593/62500)⟩⟩]
def state22 : List Endpoint := [⟨69, true, (12593/62500)⟩, ⟨269, true, (142753/1000000)⟩, ⟨16, true, (32611/250000)⟩, ⟨578, true, (1951/12500)⟩, ⟨345, true, (62201/500000)⟩, ⟨357, true, (71561/500000)⟩, ⟨248, true, (140053/1000000)⟩, ⟨358, true, (35303/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [73, 8, 30, 93, 5, 91, 46], ⟨356, true, (9467/62500)⟩⟩, ⟨.polynomial 23, [7, 82, 16, 40, 89, 39, 61], ⟨346, true, (76263/500000)⟩⟩, ⟨.polynomial 26, [11, 44, 25, 82, 95, 79, 57], ⟨47, true, (65719/500000)⟩⟩, ⟨.polynomial 71, [101, 17, 25, 5, 30, 85, 71], ⟨126, true, (129871/1000000)⟩⟩, ⟨.polynomial 28, [53, 75, 83, 6, 30, 18, 70], ⟨146, true, (172543/1000000)⟩⟩, ⟨.polynomial 82, [103, 49, 27, 96, 32, 43, 73], ⟨268, true, (4533/40000)⟩⟩, ⟨.polynomial 83, [90, 7, 12, 87, 96, 43, 46], ⟨234, true, (5429/40000)⟩⟩, ⟨.polynomial 84, [35, 88, 25, 44, 91, 52, 60], ⟨689, true, (197877/1000000)⟩⟩]
def state23 : List Endpoint := [⟨689, true, (197877/1000000)⟩, ⟨234, true, (5429/40000)⟩, ⟨268, true, (4533/40000)⟩, ⟨146, true, (172543/1000000)⟩, ⟨126, true, (129871/1000000)⟩, ⟨47, true, (65719/500000)⟩, ⟨346, true, (76263/500000)⟩, ⟨356, true, (9467/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 72, [17, 78, 31, 80, 101, 51, 63], ⟨79, true, (148541/1000000)⟩⟩, ⟨.polynomial 32, [92, 79, 27, 81, 16, 52, 64], ⟨379, true, (13091/100000)⟩⟩, ⟨.polynomial 85, [30, 2, 97, 25, 99, 22, 70], ⟨456, true, (72159/500000)⟩⟩, ⟨.polynomial 86, [21, 45, 41], ⟨37, true, (348103/1000000)⟩⟩, ⟨.polynomial 35, [9, 106, 92], ⟨45, true, (158719/500000)⟩⟩, ⟨.polynomial 38, [15, 104, 84], ⟨18, true, (79111/250000)⟩⟩, ⟨.polynomial 87, [105, 14, 6], ⟨89, true, (98473/200000)⟩⟩, ⟨.polynomial 40, [54, 102, 14], ⟨235, true, (370591/1000000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (370591/1000000)⟩, ⟨89, true, (98473/200000)⟩, ⟨18, true, (79111/250000)⟩, ⟨45, true, (158719/500000)⟩, ⟨37, true, (348103/1000000)⟩, ⟨456, true, (72159/500000)⟩, ⟨379, true, (13091/100000)⟩, ⟨79, true, (148541/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [105, 103, 5], ⟨245, true, (165159/500000)⟩⟩, ⟨.polynomial 89, [11, 18, 9], ⟨289, true, (90791/200000)⟩⟩, ⟨.polynomial 73, [21, 90, 88], ⟨589, true, (1069/3125)⟩⟩, ⟨.polynomial 48, [32, 60], ⟨59, true, (133109/1000000)⟩⟩, ⟨.polynomial 52, [24], ⟨135, false, (437799/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [90, 107, 115, 56, 32, 87], ⟨78, false, (156121/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [91, 108, 116, 57, 118, 6], ⟨357, true, (2242/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 22, 48, 33, 115, 40, 97], ⟨169, true, (97159/500000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (97159/500000)⟩, ⟨357, true, (2242/15625)⟩, ⟨78, false, (156121/250000)⟩, ⟨135, false, (437799/500000)⟩, ⟨59, true, (133109/1000000)⟩, ⟨589, true, (1069/3125)⟩, ⟨289, true, (90791/200000)⟩, ⟨245, true, (165159/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 1, 118, 12, 116, 41, 98], ⟨179, true, (122391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [76, 55, 59, 35, 118, 32, 28], ⟨568, true, (29363/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [93, 107, 26, 36, 52, 110, 41], ⟨468, true, (37647/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [94, 108, 27, 37, 60, 59, 97], ⟨678, true, (68879/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [69, 101, 62, 122, 54, 107, 1], ⟨478, true, (143343/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 102, 63, 123, 122, 3], ⟨578, true, (156597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [96, 4, 121, 55, 96], ⟨56, false, (548591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [97, 5, 122, 56, 95, 12], ⟨689, false, (42661/100000)⟩⟩]
def state26 : List Endpoint := [⟨689, false, (42661/100000)⟩, ⟨56, false, (548591/1000000)⟩, ⟨578, true, (156597/1000000)⟩, ⟨478, true, (143343/1000000)⟩, ⟨678, true, (68879/500000)⟩, ⟨468, true, (37647/250000)⟩, ⟨568, true, (29363/125000)⟩, ⟨179, true, (122391/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨689, false, (42661/100000)⟩, ⟨56, false, (548591/1000000)⟩, ⟨578, true, (156597/1000000)⟩, ⟨478, true, (143343/1000000)⟩, ⟨678, true, (68879/500000)⟩, ⟨468, true, (37647/250000)⟩, ⟨568, true, (29363/125000)⟩, ⟨179, true, (122391/1000000)⟩, ⟨169, true, (97159/500000)⟩, ⟨357, true, (2242/15625)⟩, ⟨78, false, (156121/250000)⟩, ⟨135, false, (437799/500000)⟩, ⟨59, true, (133109/1000000)⟩, ⟨289, true, (90791/200000)⟩, ⟨245, true, (165159/500000)⟩, ⟨89, true, (98473/200000)⟩, ⟨18, true, (79111/250000)⟩, ⟨45, true, (158719/500000)⟩, ⟨379, true, (13091/100000)⟩, ⟨79, true, (148541/1000000)⟩, ⟨689, true, (197877/1000000)⟩, ⟨234, true, (5429/40000)⟩, ⟨268, true, (4533/40000)⟩, ⟨146, true, (172543/1000000)⟩, ⟨126, true, (129871/1000000)⟩, ⟨346, true, (76263/500000)⟩, ⟨356, true, (9467/62500)⟩, ⟨269, true, (142753/1000000)⟩, ⟨16, true, (32611/250000)⟩, ⟨345, true, (62201/500000)⟩, ⟨358, true, (35303/250000)⟩, ⟨38, true, (10309/100000)⟩, ⟨156, true, (164349/500000)⟩, ⟨489, true, (324871/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (46251/125000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨237, true, (64509/200000)⟩, ⟨56, true, (80147/250000)⟩, ⟨48, true, (8351/25000)⟩, ⟨25, true, (37931/100000)⟩, ⟨167, true, (71349/500000)⟩, ⟨137, true, (362043/1000000)⟩, ⟨67, true, (33647/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 34, 36, 39, 40, 46, 47, 48, 49, 50, 53, 57, 58, 59, 61, 63, 66, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [58, 64, 84, 28, 19, 7, 63], ⟨679, true, (103489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 85, 44, 92, 38, 84], ⟨236, true, (7949/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 25, 26, 84, 85, 79, 38], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [57, 67, 25, 27, 84, 37, 36], ⟨469, true, (353343/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [57, 24, 31, 26, 18, 76, 75], ⟨456, true, (9161/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 37, 80, 31, 50, 56], ⟨456, false, (206211/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 74, 48, 15, 97, 46, 96], ⟨27, true, (211383/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [59, 15, 81, 82, 18, 74], ⟨156, false, (627033/1000000)⟩⟩]
def state27 : List Endpoint := [⟨156, false, (627033/1000000)⟩, ⟨27, true, (211383/1000000)⟩, ⟨456, false, (206211/500000)⟩, ⟨456, true, (9161/62500)⟩, ⟨469, true, (353343/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (7949/62500)⟩, ⟨679, true, (103489/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 76, 78, 81, 96, 46, 36], ⟨67, true, (135941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [60, 77, 79, 82, 48, 95, 25], ⟨78, true, (95117/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [59, 73, 79, 13, 91, 23], ⟨279, true, (2396/15625)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 74, 80, 14, 36, 8, 85], ⟨367, true, (103897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 53, 78, 80, 42, 48, 9], ⟨378, true, (74279/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 76, 78, 15, 89, 49, 48], ⟨137, true, (184661/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [61, 77, 79, 16, 46, 78, 22], ⟨167, true, (147603/1000000)⟩⟩, ⟨.polynomial 75, [48, 65], ⟨148, true, (224859/1000000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (224859/1000000)⟩, ⟨167, true, (147603/1000000)⟩, ⟨137, true, (184661/500000)⟩, ⟨378, true, (74279/500000)⟩, ⟨367, true, (103897/1000000)⟩, ⟨279, true, (2396/15625)⟩, ⟨78, true, (95117/250000)⟩, ⟨67, true, (135941/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [9, 103, 95], ⟨25, true, (397383/1000000)⟩⟩, ⟨.polynomial 54, [105, 101, 22], ⟨48, true, (84147/250000)⟩⟩, ⟨.polynomial 55, [105, 9, 84], ⟨56, true, (321941/1000000)⟩⟩, ⟨.polynomial 0, [78, 0, 103], ⟨568, false, (230777/500000)⟩⟩, ⟨.polynomial 57, [18, 100, 46], ⟨235, true, (46457/125000)⟩⟩, ⟨.polynomial 58, [19, 99, 9], ⟨237, true, (324081/1000000)⟩⟩, ⟨.polynomial 76, [104, 102, 17], ⟨245, true, (10393/31250)⟩⟩, ⟨.polynomial 60, [32, 41, 88], ⟨359, true, (183699/500000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (183699/500000)⟩, ⟨245, true, (10393/31250)⟩, ⟨237, true, (324081/1000000)⟩, ⟨235, true, (46457/125000)⟩, ⟨568, false, (230777/500000)⟩, ⟨56, true, (321941/1000000)⟩, ⟨48, true, (84147/250000)⟩, ⟨25, true, (397383/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 61, [99, 21, 88], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 62, [100, 99, 33], ⟨139, true, (190159/500000)⟩⟩, ⟨.polynomial 63, [96, 95, 33], ⟨149, true, (308391/1000000)⟩⟩, ⟨.polynomial 64, [30, 96, 90], ⟨489, true, (329343/1000000)⟩⟩, ⟨.polynomial 65, [96, 94, 13], ⟨156, true, (333603/1000000)⟩⟩, ⟨.polynomial 66, [95, 94, 28], ⟨569, true, (289489/1000000)⟩⟩, ⟨.polynomial 77, [32, 95, 93], ⟨589, true, (342597/1000000)⟩⟩, ⟨.polynomial 2, [122, 117, 14, 62, 92], ⟨28, true, (963/8000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (963/8000)⟩, ⟨589, true, (342597/1000000)⟩, ⟨569, true, (289489/1000000)⟩, ⟨156, true, (333603/1000000)⟩, ⟨489, true, (329343/1000000)⟩, ⟨149, true, (308391/1000000)⟩, ⟨139, true, (190159/500000)⟩, ⟨138, true, (301051/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨28, true, (963/8000)⟩, ⟨589, true, (342597/1000000)⟩, ⟨569, true, (289489/1000000)⟩, ⟨156, true, (333603/1000000)⟩, ⟨489, true, (329343/1000000)⟩, ⟨149, true, (308391/1000000)⟩, ⟨139, true, (190159/500000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨359, true, (183699/500000)⟩, ⟨245, true, (10393/31250)⟩, ⟨237, true, (324081/1000000)⟩, ⟨235, true, (46457/125000)⟩, ⟨568, false, (230777/500000)⟩, ⟨56, true, (321941/1000000)⟩, ⟨48, true, (84147/250000)⟩, ⟨25, true, (397383/1000000)⟩, ⟨148, true, (224859/1000000)⟩, ⟨167, true, (147603/1000000)⟩, ⟨137, true, (184661/500000)⟩, ⟨378, true, (74279/500000)⟩, ⟨367, true, (103897/1000000)⟩, ⟨279, true, (2396/15625)⟩, ⟨78, true, (95117/250000)⟩, ⟨27, true, (211383/1000000)⟩, ⟨456, false, (206211/500000)⟩, ⟨469, true, (353343/1000000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (7949/62500)⟩, ⟨689, false, (42661/100000)⟩, ⟨56, false, (548591/1000000)⟩, ⟨478, true, (143343/1000000)⟩, ⟨568, true, (29363/125000)⟩, ⟨179, true, (122391/1000000)⟩, ⟨169, true, (97159/500000)⟩, ⟨78, false, (156121/250000)⟩, ⟨135, false, (437799/500000)⟩, ⟨59, true, (133109/1000000)⟩, ⟨89, true, (98473/200000)⟩, ⟨18, true, (79111/250000)⟩, ⟨45, true, (158719/500000)⟩, ⟨234, true, (5429/40000)⟩, ⟨345, true, (62201/500000)⟩, ⟨358, true, (35303/250000)⟩, ⟨38, true, (10309/100000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 32, 33, 35, 38, 39, 40, 42, 43, 44, 47, 48, 49, 53, 61, 62, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 3, [87, 82, 43, 13, 58], ⟨36, true, (55751/500000)⟩⟩, ⟨.polynomial 4, [85, 84, 37, 39, 58], ⟨15, true, (121693/1000000)⟩⟩, ⟨.polynomial 6, [91, 44, 89, 83, 58], ⟨38, true, (20631/200000)⟩⟩, ⟨.polynomial 7, [44, 10, 78, 77, 49], ⟨358, true, (7073/50000)⟩⟩, ⟨.polynomial 78, [44, 74, 13, 79, 49], ⟨248, true, (71163/500000)⟩⟩, ⟨.polynomial 11, [92, 82, 90, 16, 66], ⟨357, true, (143631/1000000)⟩⟩, ⟨.polynomial 79, [93, 76, 45, 2, 64], ⟨345, true, (31217/250000)⟩⟩, ⟨.polynomial 90, [5, 1, 92, 81, 67], ⟨157, true, (46789/500000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (46789/500000)⟩, ⟨345, true, (31217/250000)⟩, ⟨357, true, (143631/1000000)⟩, ⟨248, true, (71163/500000)⟩, ⟨358, true, (7073/50000)⟩, ⟨38, true, (20631/200000)⟩, ⟨15, true, (121693/1000000)⟩, ⟨36, true, (55751/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 80, [93, 39, 92, 73, 37], ⟨578, true, (4921/31250)⟩⟩, ⟨.polynomial 16, [22, 72, 91, 12, 21], ⟨16, true, (132087/1000000)⟩⟩, ⟨.polynomial 81, [90, 12, 88, 35, 34], ⟨269, true, (36239/250000)⟩⟩, ⟨.polynomial 68, [77, 10, 17, 24, 19, 1, 46], ⟨69, true, (103551/500000)⟩⟩, ⟨.polynomial 69, [77, 9, 32, 96, 6, 94, 46], ⟨356, true, (76107/500000)⟩⟩, ⟨.polynomial 23, [8, 85, 17, 40, 92, 39, 66], ⟨346, true, (153987/1000000)⟩⟩, ⟨.polynomial 26, [12, 44, 52, 85, 98, 82, 62], ⟨47, true, (26599/200000)⟩⟩, ⟨.polynomial 71, [104, 18, 26, 5, 30, 88, 75], ⟨126, true, (133569/1000000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (133569/1000000)⟩, ⟨47, true, (26599/200000)⟩, ⟨346, true, (153987/1000000)⟩, ⟨356, true, (76107/500000)⟩, ⟨69, true, (103551/500000)⟩, ⟨269, true, (36239/250000)⟩, ⟨16, true, (132087/1000000)⟩, ⟨578, true, (4921/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 28, [55, 79, 86, 6, 30, 19, 74], ⟨146, true, (35161/200000)⟩⟩, ⟨.polynomial 82, [106, 48, 28, 99, 32, 43, 77], ⟨268, true, (2913/25000)⟩⟩, ⟨.polynomial 83, [93, 7, 13, 90, 99, 43, 46], ⟨234, true, (69827/500000)⟩⟩, ⟨.polynomial 84, [35, 91, 26, 44, 94, 52, 65], ⟨689, true, (40321/200000)⟩⟩, ⟨.polynomial 32, [94, 82, 27, 84, 16, 52, 68], ⟨379, true, (13113/100000)⟩⟩, ⟨.polynomial 33, [34, 83, 86, 58, 106, 1, 68], ⟨67, true, (13653/100000)⟩⟩, ⟨.polynomial 85, [31, 2, 100, 26, 102, 23, 75], ⟨456, true, (9237/62500)⟩⟩, ⟨.polynomial 86, [22, 1, 43], ⟨37, true, (351929/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (351929/1000000)⟩, ⟨456, true, (9237/62500)⟩, ⟨67, true, (13653/100000)⟩, ⟨379, true, (13113/100000)⟩, ⟨689, true, (40321/200000)⟩, ⟨234, true, (69827/500000)⟩, ⟨268, true, (2913/25000)⟩, ⟨146, true, (35161/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [9, 109, 95], ⟨45, true, (63799/200000)⟩⟩, ⟨.polynomial 36, [110, 3, 90], ⟨56, true, (32253/100000)⟩⟩, ⟨.polynomial 91, [0, 84, 108], ⟨568, false, (92193/200000)⟩⟩, ⟨.polynomial 38, [17, 109, 90], ⟨18, true, (318087/1000000)⟩⟩, ⟨.polynomial 87, [110, 16, 8], ⟨89, true, (501707/1000000)⟩⟩, ⟨.polynomial 40, [56, 107, 16], ⟨235, true, (186199/500000)⟩⟩, ⟨.polynomial 88, [110, 108, 7], ⟨245, true, (10431/31250)⟩⟩, ⟨.polynomial 89, [13, 20, 11], ⟨289, true, (463081/1000000)⟩⟩]
def state34 : List Endpoint := [⟨289, true, (463081/1000000)⟩, ⟨245, true, (10431/31250)⟩, ⟨235, true, (186199/500000)⟩, ⟨89, true, (501707/1000000)⟩, ⟨18, true, (318087/1000000)⟩, ⟨568, false, (92193/200000)⟩, ⟨56, true, (32253/100000)⟩, ⟨45, true, (63799/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨289, true, (463081/1000000)⟩, ⟨245, true, (10431/31250)⟩, ⟨235, true, (186199/500000)⟩, ⟨89, true, (501707/1000000)⟩, ⟨18, true, (318087/1000000)⟩, ⟨568, false, (92193/200000)⟩, ⟨56, true, (32253/100000)⟩, ⟨45, true, (63799/200000)⟩, ⟨37, true, (351929/1000000)⟩, ⟨67, true, (13653/100000)⟩, ⟨379, true, (13113/100000)⟩, ⟨689, true, (40321/200000)⟩, ⟨234, true, (69827/500000)⟩, ⟨268, true, (2913/25000)⟩, ⟨146, true, (35161/200000)⟩, ⟨126, true, (133569/1000000)⟩, ⟨346, true, (153987/1000000)⟩, ⟨356, true, (76107/500000)⟩, ⟨69, true, (103551/500000)⟩, ⟨269, true, (36239/250000)⟩, ⟨578, true, (4921/31250)⟩, ⟨157, true, (46789/500000)⟩, ⟨345, true, (31217/250000)⟩, ⟨358, true, (7073/50000)⟩, ⟨38, true, (20631/200000)⟩, ⟨15, true, (121693/1000000)⟩, ⟨36, true, (55751/500000)⟩, ⟨28, true, (963/8000)⟩, ⟨569, true, (289489/1000000)⟩, ⟨489, true, (329343/1000000)⟩, ⟨149, true, (308391/1000000)⟩, ⟨139, true, (190159/500000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨237, true, (324081/1000000)⟩, ⟨48, true, (84147/250000)⟩, ⟨25, true, (397383/1000000)⟩, ⟨167, true, (147603/1000000)⟩, ⟨137, true, (184661/500000)⟩, ⟨378, true, (74279/500000)⟩, ⟨367, true, (103897/1000000)⟩, ⟨279, true, (2396/15625)⟩, ⟨78, true, (95117/250000)⟩, ⟨27, true, (211383/1000000)⟩, ⟨56, false, (548591/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 42, 46, 47, 49, 50, 51, 52, 53, 54, 55, 61, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [70, 67, 21], ⟨145, true, (139789/500000)⟩⟩, ⟨.polynomial 93, [22, 65, 37], ⟨156, true, (334181/1000000)⟩⟩, ⟨.polynomial 73, [22, 65, 63], ⟨589, true, (21467/62500)⟩⟩, ⟨.polynomial 48, [31, 46], ⟨59, true, (16781/125000)⟩⟩, ⟨.polynomial 51, [3], ⟨134, false, (360211/500000)⟩⟩, ⟨.polynomial 52, [27], ⟨135, false, (218783/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [66, 82, 90, 48, 33, 63], ⟨78, false, (311999/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 83, 91, 49, 93, 9], ⟨357, true, (143731/1000000)⟩⟩]
def state35 : List Endpoint := [⟨357, true, (143731/1000000)⟩, ⟨78, false, (311999/500000)⟩, ⟨135, false, (218783/250000)⟩, ⟨134, false, (360211/500000)⟩, ⟨59, true, (16781/125000)⟩, ⟨589, true, (21467/62500)⟩, ⟨156, true, (334181/1000000)⟩, ⟨145, true, (139789/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 25, 14, 34, 90, 39, 73], ⟨169, true, (99363/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [68, 1, 93, 17, 34, 82], ⟨157, true, (11699/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 2, 94, 18, 92, 41, 75], ⟨179, true, (24697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [55, 50, 20, 37, 94, 34, 31], ⟨568, true, (117881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 83, 30, 38, 46, 86, 41], ⟨468, true, (30373/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [71, 84, 31, 39, 54, 51, 74], ⟨678, true, (138933/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [57, 78, 23, 98, 48, 83, 1], ⟨478, true, (144273/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [58, 79, 24, 99, 98, 3], ⟨578, true, (78809/500000)⟩⟩]
def state36 : List Endpoint := [⟨578, true, (78809/500000)⟩, ⟨478, true, (144273/1000000)⟩, ⟨678, true, (138933/1000000)⟩, ⟨468, true, (30373/200000)⟩, ⟨568, true, (117881/500000)⟩, ⟨179, true, (24697/200000)⟩, ⟨157, true, (11699/125000)⟩, ⟨169, true, (99363/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [73, 4, 97, 22, 102, 40], ⟨36, true, (22319/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [74, 5, 98, 23, 74], ⟨56, false, (547733/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [75, 6, 99, 24, 74, 15], ⟨689, false, (424521/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 5, 100, 28, 107, 52, 99], ⟨236, true, (1593/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 34, 35, 99, 100, 94, 52], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [74, 83, 34, 36, 99, 51, 50], ⟨469, true, (14193/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [75, 84, 35, 37, 62, 11, 83], ⟨679, true, (52003/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 34, 42, 36, 24, 92, 91], ⟨456, true, (29677/200000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (29677/200000)⟩, ⟨679, true, (52003/500000)⟩, ⟨469, true, (14193/40000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (1593/12500)⟩, ⟨689, false, (424521/1000000)⟩, ⟨56, false, (547733/1000000)⟩, ⟨36, true, (22319/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 22, 96, 41, 69, 74], ⟨456, false, (410657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 15, 62, 17, 113, 60, 112], ⟨27, true, (44291/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [77, 17, 97, 98, 20, 91], ⟨156, false, (626693/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [77, 17, 94, 97, 61, 110, 31], ⟨78, true, (38201/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [76, 89, 94, 13, 106, 28], ⟨279, true, (154563/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [77, 90, 95, 14, 45, 8, 100], ⟨367, true, (20819/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 66, 94, 20, 53, 62, 9], ⟨378, true, (148887/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [77, 92, 94, 15, 104, 63, 62], ⟨137, true, (185957/500000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (185957/500000)⟩, ⟨378, true, (148887/1000000)⟩, ⟨367, true, (20819/200000)⟩, ⟨279, true, (154563/1000000)⟩, ⟨78, true, (38201/100000)⟩, ⟨156, false, (626693/1000000)⟩, ⟨27, true, (44291/200000)⟩, ⟨456, false, (410657/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨137, true, (185957/500000)⟩, ⟨378, true, (148887/1000000)⟩, ⟨367, true, (20819/200000)⟩, ⟨279, true, (154563/1000000)⟩, ⟨78, true, (38201/100000)⟩, ⟨27, true, (44291/200000)⟩, ⟨456, false, (410657/1000000)⟩, ⟨456, true, (29677/200000)⟩, ⟨679, true, (52003/500000)⟩, ⟨469, true, (14193/40000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (1593/12500)⟩, ⟨689, false, (424521/1000000)⟩, ⟨56, false, (547733/1000000)⟩, ⟨36, true, (22319/200000)⟩, ⟨578, true, (78809/500000)⟩, ⟨478, true, (144273/1000000)⟩, ⟨468, true, (30373/200000)⟩, ⟨568, true, (117881/500000)⟩, ⟨179, true, (24697/200000)⟩, ⟨157, true, (11699/125000)⟩, ⟨169, true, (99363/500000)⟩, ⟨357, true, (143731/1000000)⟩, ⟨78, false, (311999/500000)⟩, ⟨135, false, (218783/250000)⟩, ⟨134, false, (360211/500000)⟩, ⟨59, true, (16781/125000)⟩, ⟨156, true, (334181/1000000)⟩, ⟨89, true, (501707/1000000)⟩, ⟨18, true, (318087/1000000)⟩, ⟨568, false, (92193/200000)⟩, ⟨56, true, (32253/100000)⟩, ⟨45, true, (63799/200000)⟩, ⟨379, true, (13113/100000)⟩, ⟨234, true, (69827/500000)⟩, ⟨356, true, (76107/500000)⟩, ⟨345, true, (31217/250000)⟩, ⟨358, true, (7073/50000)⟩, ⟨38, true, (20631/200000)⟩, ⟨489, true, (329343/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 35, 36, 37, 38, 39, 42, 44, 49, 54, 55, 56, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [42, 57, 59, 15, 27, 58, 21], ⟨167, true, (149493/1000000)⟩⟩, ⟨.polynomial 75, [40, 46], ⟨148, true, (113977/500000)⟩⟩, ⟨.polynomial 53, [7, 82, 74], ⟨25, true, (81491/200000)⟩⟩, ⟨.polynomial 54, [84, 80, 20], ⟨48, true, (67573/200000)⟩⟩, ⟨.polynomial 57, [15, 77, 39], ⟨235, true, (186327/500000)⟩⟩, ⟨.polynomial 58, [16, 76, 7], ⟨237, true, (64907/200000)⟩⟩, ⟨.polynomial 76, [81, 79, 13], ⟨245, true, (66877/200000)⟩⟩, ⟨.polynomial 60, [29, 40, 66], ⟨359, true, (367861/1000000)⟩⟩]
def state39 : List Endpoint := [⟨359, true, (367861/1000000)⟩, ⟨245, true, (66877/200000)⟩, ⟨237, true, (64907/200000)⟩, ⟨235, true, (186327/500000)⟩, ⟨48, true, (67573/200000)⟩, ⟨25, true, (81491/200000)⟩, ⟨148, true, (113977/500000)⟩, ⟨167, true, (149493/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [76, 18, 66], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 62, [77, 76, 30], ⟨139, true, (192363/500000)⟩⟩, ⟨.polynomial 63, [73, 72, 29], ⟨149, true, (61897/200000)⟩⟩, ⟨.polynomial 64, [27, 73, 68], ⟨489, true, (330273/1000000)⟩⟩, ⟨.polynomial 65, [32, 72, 11], ⟨156, true, (67217/200000)⟩⟩, ⟨.polynomial 66, [73, 72, 21], ⟨569, true, (145003/500000)⟩⟩, ⟨.polynomial 77, [29, 73, 71], ⟨589, true, (171809/500000)⟩⟩, ⟨.polynomial 2, [99, 94, 12, 53, 70], ⟨28, true, (12159/100000)⟩⟩]
def state40 : List Endpoint := [⟨28, true, (12159/100000)⟩, ⟨589, true, (171809/500000)⟩, ⟨569, true, (145003/500000)⟩, ⟨156, true, (67217/200000)⟩, ⟨489, true, (330273/1000000)⟩, ⟨149, true, (61897/200000)⟩, ⟨139, true, (192363/500000)⟩, ⟨138, true, (12043/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 4, [95, 94, 42, 45, 68], ⟨15, true, (30589/250000)⟩⟩, ⟨.polynomial 6, [101, 54, 99, 93, 68], ⟨38, true, (20637/200000)⟩⟩, ⟨.polynomial 7, [54, 9, 88, 87, 43], ⟨358, true, (141773/1000000)⟩⟩, ⟨.polynomial 78, [53, 84, 12, 89, 60], ⟨248, true, (14407/100000)⟩⟩, ⟨.polynomial 11, [102, 92, 100, 15, 76], ⟨357, true, (71883/500000)⟩⟩, ⟨.polynomial 79, [103, 86, 53, 2, 74], ⟨345, true, (62617/500000)⟩⟩, ⟨.polynomial 90, [5, 1, 102, 91, 77], ⟨157, true, (18741/200000)⟩⟩, ⟨.polynomial 80, [103, 41, 102, 83, 36], ⟨578, true, (19733/125000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (19733/125000)⟩, ⟨157, true, (18741/200000)⟩, ⟨345, true, (62617/500000)⟩, ⟨357, true, (71883/500000)⟩, ⟨248, true, (14407/100000)⟩, ⟨358, true, (141773/1000000)⟩, ⟨38, true, (20637/200000)⟩, ⟨15, true, (30589/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [55, 82, 101, 11, 54], ⟨16, true, (33219/250000)⟩⟩, ⟨.polynomial 81, [100, 11, 98, 34, 31], ⟨269, true, (9127/62500)⟩⟩, ⟨.polynomial 68, [87, 40, 16, 57, 18, 1, 50], ⟨69, true, (6547/31250)⟩⟩, ⟨.polynomial 69, [87, 9, 29, 106, 6, 104, 50], ⟨356, true, (76289/500000)⟩⟩, ⟨.polynomial 23, [8, 95, 16, 39, 102, 38, 76], ⟨346, true, (77211/500000)⟩⟩, ⟨.polynomial 26, [12, 45, 58, 95, 108, 92, 72], ⟨47, true, (66713/500000)⟩⟩, ⟨.polynomial 71, [114, 17, 25, 5, 27, 98, 85], ⟨126, true, (135387/1000000)⟩⟩, ⟨.polynomial 28, [63, 89, 96, 6, 27, 18, 84], ⟨146, true, (177497/1000000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (177497/1000000)⟩, ⟨126, true, (135387/1000000)⟩, ⟨47, true, (66713/500000)⟩, ⟨346, true, (77211/500000)⟩, ⟨356, true, (76289/500000)⟩, ⟨69, true, (6547/31250)⟩, ⟨269, true, (9127/62500)⟩, ⟨16, true, (33219/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 82, [116, 50, 27, 109, 29, 42, 87], ⟨268, true, (2361/20000)⟩⟩, ⟨.polynomial 83, [103, 7, 13, 100, 109, 42, 45], ⟨234, true, (35321/250000)⟩⟩, ⟨.polynomial 84, [32, 101, 25, 43, 104, 55, 59], ⟨689, true, (203367/1000000)⟩⟩, ⟨.polynomial 32, [104, 92, 26, 94, 16, 54, 78], ⟨379, true, (32841/250000)⟩⟩, ⟨.polynomial 33, [67, 93, 96, 64, 116, 1, 78], ⟨67, true, (138101/1000000)⟩⟩, ⟨.polynomial 85, [30, 2, 110, 25, 112, 22, 85], ⟨456, true, (149087/1000000)⟩⟩, ⟨.polynomial 86, [52, 1, 40], ⟨37, true, (353791/1000000)⟩⟩, ⟨.polynomial 35, [9, 119, 105], ⟨45, true, (159713/500000)⟩⟩]
def state43 : List Endpoint := [⟨45, true, (159713/500000)⟩, ⟨37, true, (353791/1000000)⟩, ⟨456, true, (149087/1000000)⟩, ⟨67, true, (138101/1000000)⟩, ⟨379, true, (32841/250000)⟩, ⟨689, true, (203367/1000000)⟩, ⟨234, true, (35321/250000)⟩, ⟨268, true, (2361/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨45, true, (159713/500000)⟩, ⟨37, true, (353791/1000000)⟩, ⟨456, true, (149087/1000000)⟩, ⟨67, true, (138101/1000000)⟩, ⟨379, true, (32841/250000)⟩, ⟨689, true, (203367/1000000)⟩, ⟨234, true, (35321/250000)⟩, ⟨268, true, (2361/20000)⟩, ⟨146, true, (177497/1000000)⟩, ⟨126, true, (135387/1000000)⟩, ⟨346, true, (77211/500000)⟩, ⟨356, true, (76289/500000)⟩, ⟨69, true, (6547/31250)⟩, ⟨269, true, (9127/62500)⟩, ⟨16, true, (33219/250000)⟩, ⟨578, true, (19733/125000)⟩, ⟨157, true, (18741/200000)⟩, ⟨345, true, (62617/500000)⟩, ⟨358, true, (141773/1000000)⟩, ⟨38, true, (20637/200000)⟩, ⟨15, true, (30589/250000)⟩, ⟨28, true, (12159/100000)⟩, ⟨569, true, (145003/500000)⟩, ⟨489, true, (330273/1000000)⟩, ⟨149, true, (61897/200000)⟩, ⟨139, true, (192363/500000)⟩, ⟨138, true, (12043/40000)⟩, ⟨237, true, (64907/200000)⟩, ⟨48, true, (67573/200000)⟩, ⟨25, true, (81491/200000)⟩, ⟨167, true, (149493/1000000)⟩, ⟨137, true, (185957/500000)⟩, ⟨378, true, (148887/1000000)⟩, ⟨367, true, (20819/200000)⟩, ⟨279, true, (154563/1000000)⟩, ⟨78, true, (38201/100000)⟩, ⟨27, true, (44291/200000)⟩, ⟨236, true, (1593/12500)⟩, ⟨56, false, (547733/1000000)⟩, ⟨36, true, (22319/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 28, 29, 30, 31, 34, 36, 37, 39, 40, 41, 42, 43, 44, 45, 51, 53, 54, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 36, [80, 3, 60], ⟨56, true, (324101/1000000)⟩⟩, ⟨.polynomial 91, [0, 54, 78], ⟨568, false, (229697/500000)⟩⟩, ⟨.polynomial 38, [16, 79, 60], ⟨18, true, (79719/250000)⟩⟩, ⟨.polynomial 87, [80, 15, 8], ⟨89, true, (505871/1000000)⟩⟩, ⟨.polynomial 40, [41, 77, 15], ⟨235, true, (186509/500000)⟩⟩, ⟨.polynomial 88, [80, 78, 7], ⟨245, true, (335087/1000000)⟩⟩, ⟨.polynomial 89, [13, 19, 11], ⟨289, true, (467449/1000000)⟩⟩, ⟨.polynomial 92, [73, 70, 23], ⟨145, true, (55941/200000)⟩⟩]
def state44 : List Endpoint := [⟨145, true, (55941/200000)⟩, ⟨289, true, (467449/1000000)⟩, ⟨245, true, (335087/1000000)⟩, ⟨235, true, (186509/500000)⟩, ⟨89, true, (505871/1000000)⟩, ⟨18, true, (79719/250000)⟩, ⟨568, false, (229697/500000)⟩, ⟨56, true, (324101/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 93, [24, 68, 38], ⟨156, true, (168099/500000)⟩⟩, ⟨.polynomial 73, [24, 68, 66], ⟨589, true, (42983/125000)⟩⟩, ⟨.polynomial 48, [32, 48], ⟨59, true, (134731/1000000)⟩⟩, ⟨.polynomial 51, [3], ⟨134, false, (144059/200000)⟩⟩, ⟨.polynomial 52, [29], ⟨135, false, (437383/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [69, 85, 93, 49, 34, 66], ⟨78, false, (311917/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 86, 94, 50, 96, 9], ⟨357, true, (28763/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 26, 14, 54, 93, 40, 76], ⟨169, true, (200871/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (200871/1000000)⟩, ⟨357, true, (28763/200000)⟩, ⟨78, false, (311917/500000)⟩, ⟨135, false, (437383/500000)⟩, ⟨134, false, (144059/200000)⟩, ⟨59, true, (134731/1000000)⟩, ⟨589, true, (42983/125000)⟩, ⟨156, true, (168099/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 1, 96, 17, 36, 85], ⟨157, true, (5857/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 2, 97, 18, 95, 42, 78], ⟨179, true, (123953/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [58, 51, 21, 57, 97, 36, 33], ⟨568, true, (118107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [73, 86, 31, 58, 47, 89, 42], ⟨468, true, (152159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [74, 87, 32, 59, 55, 52, 77], ⟨678, true, (139349/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 81, 24, 101, 49, 86, 1], ⟨478, true, (7231/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [60, 82, 25, 102, 101, 3], ⟨578, true, (157941/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [76, 4, 100, 22, 76], ⟨56, false, (547281/1000000)⟩⟩]
def state46 : List Endpoint := [⟨56, false, (547281/1000000)⟩, ⟨578, true, (157941/1000000)⟩, ⟨478, true, (7231/50000)⟩, ⟨678, true, (139349/1000000)⟩, ⟨468, true, (152159/1000000)⟩, ⟨568, true, (118107/500000)⟩, ⟨179, true, (123953/1000000)⟩, ⟨157, true, (5857/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [77, 5, 101, 23, 76, 14], ⟨689, false, (105727/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 4, 102, 28, 109, 52, 101], ⟨236, true, (31879/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 34, 35, 101, 102, 96, 52], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [76, 85, 34, 36, 101, 51, 50], ⟨469, true, (44477/125000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [77, 86, 35, 37, 62, 10, 85], ⟨679, true, (20853/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [77, 34, 42, 36, 23, 94, 93], ⟨456, true, (149169/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 21, 98, 41, 71, 76], ⟨456, false, (409971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 14, 62, 16, 115, 60, 114], ⟨27, true, (226693/1000000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (226693/1000000)⟩, ⟨456, false, (409971/1000000)⟩, ⟨456, true, (149169/1000000)⟩, ⟨679, true, (20853/200000)⟩, ⟨469, true, (44477/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (31879/250000)⟩, ⟨689, false, (105727/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨27, true, (226693/1000000)⟩, ⟨456, false, (409971/1000000)⟩, ⟨456, true, (149169/1000000)⟩, ⟨679, true, (20853/200000)⟩, ⟨469, true, (44477/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (31879/250000)⟩, ⟨689, false, (105727/250000)⟩, ⟨56, false, (547281/1000000)⟩, ⟨578, true, (157941/1000000)⟩, ⟨478, true, (7231/50000)⟩, ⟨468, true, (152159/1000000)⟩, ⟨568, true, (118107/500000)⟩, ⟨179, true, (123953/1000000)⟩, ⟨157, true, (5857/62500)⟩, ⟨169, true, (200871/1000000)⟩, ⟨357, true, (28763/200000)⟩, ⟨78, false, (311917/500000)⟩, ⟨135, false, (437383/500000)⟩, ⟨134, false, (144059/200000)⟩, ⟨59, true, (134731/1000000)⟩, ⟨156, true, (168099/500000)⟩, ⟨289, true, (467449/1000000)⟩, ⟨89, true, (505871/1000000)⟩, ⟨18, true, (79719/250000)⟩, ⟨568, false, (229697/500000)⟩, ⟨56, true, (324101/1000000)⟩, ⟨45, true, (159713/500000)⟩, ⟨379, true, (32841/250000)⟩, ⟨234, true, (35321/250000)⟩, ⟨346, true, (77211/500000)⟩, ⟨356, true, (76289/500000)⟩, ⟨345, true, (62617/500000)⟩, ⟨358, true, (141773/1000000)⟩, ⟨38, true, (20637/200000)⟩, ⟨489, true, (330273/1000000)⟩, ⟨139, true, (192363/500000)⟩, ⟨138, true, (12043/40000)⟩, ⟨48, true, (67573/200000)⟩, ⟨167, true, (149493/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 29, 30, 31, 32, 36, 38, 42, 43, 49, 50, 51, 55, 57, 58, 60, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [47, 15, 65, 66, 18, 60], ⟨156, false, (25057/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [47, 15, 63, 65, 39, 78, 25], ⟨78, true, (76551/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [46, 58, 63, 12, 74, 24], ⟨279, true, (77573/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [47, 59, 64, 13, 33, 8, 68], ⟨367, true, (104153/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 43, 63, 18, 37, 41, 9], ⟨378, true, (149061/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 61, 63, 14, 72, 42, 41], ⟨137, true, (372973/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 62, 64, 15, 27, 63, 21], ⟨167, true, (150303/1000000)⟩⟩, ⟨.polynomial 75, [42, 52], ⟨148, true, (114299/500000)⟩⟩]
def state48 : List Endpoint := [⟨148, true, (114299/500000)⟩, ⟨167, true, (150303/1000000)⟩, ⟨137, true, (372973/1000000)⟩, ⟨378, true, (149061/1000000)⟩, ⟨367, true, (104153/1000000)⟩, ⟨279, true, (77573/500000)⟩, ⟨78, true, (76551/200000)⟩, ⟨156, false, (25057/40000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [8, 86, 78], ⟨25, true, (412693/1000000)⟩⟩, ⟨.polynomial 54, [88, 84, 20], ⟨48, true, (338159/1000000)⟩⟩, ⟨.polynomial 57, [16, 81, 41], ⟨235, true, (186547/500000)⟩⟩, ⟨.polynomial 58, [17, 80, 7], ⟨237, true, (324669/1000000)⟩⟩, ⟨.polynomial 76, [85, 83, 14], ⟨245, true, (335169/1000000)⟩⟩, ⟨.polynomial 60, [29, 41, 71], ⟨359, true, (368179/1000000)⟩⟩, ⟨.polynomial 61, [80, 19, 71], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 62, [81, 80, 30], ⟨139, true, (386871/1000000)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (386871/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨359, true, (368179/1000000)⟩, ⟨245, true, (335169/1000000)⟩, ⟨237, true, (324669/1000000)⟩, ⟨235, true, (186547/500000)⟩, ⟨48, true, (338159/1000000)⟩, ⟨25, true, (412693/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 63, [78, 77, 29], ⟨149, true, (309953/1000000)⟩⟩, ⟨.polynomial 64, [27, 78, 73], ⟨489, true, (16531/50000)⟩⟩, ⟨.polynomial 65, [32, 77, 11], ⟨156, true, (67403/200000)⟩⟩, ⟨.polynomial 66, [78, 77, 22], ⟨569, true, (58053/200000)⟩⟩, ⟨.polynomial 77, [29, 78, 76], ⟨589, true, (343941/1000000)⟩⟩, ⟨.polynomial 2, [103, 98, 12, 55, 75], ⟨28, true, (6111/50000)⟩⟩, ⟨.polynomial 4, [99, 98, 42, 46, 73], ⟨15, true, (30663/250000)⟩⟩, ⟨.polynomial 6, [105, 56, 103, 97, 73], ⟨38, true, (12903/125000)⟩⟩]
def state50 : List Endpoint := [⟨38, true, (12903/125000)⟩, ⟨15, true, (30663/250000)⟩, ⟨28, true, (6111/50000)⟩, ⟨589, true, (343941/1000000)⟩, ⟨569, true, (58053/200000)⟩, ⟨156, true, (67403/200000)⟩, ⟨489, true, (16531/50000)⟩, ⟨149, true, (309953/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 7, [56, 9, 92, 91, 43], ⟨358, true, (141951/1000000)⟩⟩, ⟨.polynomial 78, [54, 88, 12, 93, 66], ⟨248, true, (36201/250000)⟩⟩, ⟨.polynomial 11, [106, 96, 104, 15, 81], ⟨357, true, (5753/40000)⟩⟩, ⟨.polynomial 79, [107, 90, 54, 2, 79], ⟨345, true, (15671/125000)⟩⟩, ⟨.polynomial 90, [5, 1, 106, 95, 82], ⟨157, true, (46881/500000)⟩⟩, ⟨.polynomial 94, [109, 88, 107, 60, 37], ⟨357, true, (143859/1000000)⟩⟩, ⟨.polynomial 80, [108, 42, 107, 89, 38], ⟨578, true, (19759/125000)⟩⟩, ⟨.polynomial 95, [57, 36, 106, 62, 56], ⟨36, true, (56037/500000)⟩⟩]
def state51 : List Endpoint := [⟨36, true, (56037/500000)⟩, ⟨578, true, (19759/125000)⟩, ⟨357, true, (143859/1000000)⟩, ⟨157, true, (46881/500000)⟩, ⟨345, true, (15671/125000)⟩, ⟨357, true, (5753/40000)⟩, ⟨248, true, (36201/250000)⟩, ⟨358, true, (141951/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 16, [58, 89, 107, 13, 57], ⟨16, true, (33459/250000)⟩⟩, ⟨.polynomial 81, [106, 13, 104, 37, 34], ⟨269, true, (458/3125)⟩⟩, ⟨.polynomial 68, [94, 2, 18, 60, 20, 1, 52], ⟨69, true, (10579/50000)⟩⟩, ⟨.polynomial 69, [94, 11, 31, 112, 5, 110, 52], ⟨356, true, (76351/500000)⟩⟩, ⟨.polynomial 23, [10, 101, 18, 42, 108, 41, 84], ⟨346, true, (154581/1000000)⟩⟩, ⟨.polynomial 26, [14, 47, 61, 101, 114, 99, 80], ⟨47, true, (8351/62500)⟩⟩, ⟨.polynomial 71, [120, 19, 27, 5, 29, 104, 92], ⟨126, true, (34129/250000)⟩⟩, ⟨.polynomial 82, [121, 51, 28, 114, 30, 44, 93], ⟨268, true, (118833/1000000)⟩⟩]
def state52 : List Endpoint := [⟨268, true, (118833/1000000)⟩, ⟨126, true, (34129/250000)⟩, ⟨47, true, (8351/62500)⟩, ⟨346, true, (154581/1000000)⟩, ⟨356, true, (76351/500000)⟩, ⟨69, true, (10579/50000)⟩, ⟨269, true, (458/3125)⟩, ⟨16, true, (33459/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨268, true, (118833/1000000)⟩, ⟨126, true, (34129/250000)⟩, ⟨47, true, (8351/62500)⟩, ⟨346, true, (154581/1000000)⟩, ⟨356, true, (76351/500000)⟩, ⟨69, true, (10579/50000)⟩, ⟨269, true, (458/3125)⟩, ⟨16, true, (33459/250000)⟩, ⟨36, true, (56037/500000)⟩, ⟨578, true, (19759/125000)⟩, ⟨357, true, (143859/1000000)⟩, ⟨157, true, (46881/500000)⟩, ⟨345, true, (15671/125000)⟩, ⟨248, true, (36201/250000)⟩, ⟨358, true, (141951/1000000)⟩, ⟨38, true, (12903/125000)⟩, ⟨15, true, (30663/250000)⟩, ⟨28, true, (6111/50000)⟩, ⟨589, true, (343941/1000000)⟩, ⟨569, true, (58053/200000)⟩, ⟨489, true, (16531/50000)⟩, ⟨149, true, (309953/1000000)⟩, ⟨139, true, (386871/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨245, true, (335169/1000000)⟩, ⟨237, true, (324669/1000000)⟩, ⟨48, true, (338159/1000000)⟩, ⟨25, true, (412693/1000000)⟩, ⟨148, true, (114299/500000)⟩, ⟨167, true, (150303/1000000)⟩, ⟨137, true, (372973/1000000)⟩, ⟨378, true, (149061/1000000)⟩, ⟨367, true, (104153/1000000)⟩, ⟨279, true, (77573/500000)⟩, ⟨78, true, (76551/200000)⟩, ⟨27, true, (226693/1000000)⟩, ⟨469, true, (44477/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨689, false, (105727/250000)⟩, ⟨56, false, (547281/1000000)⟩, ⟨179, true, (123953/1000000)⟩, ⟨169, true, (200871/1000000)⟩, ⟨134, false, (144059/200000)⟩, ⟨89, true, (505871/1000000)⟩, ⟨56, true, (324101/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 44, 45, 47, 48, 53, 55, 59, 63, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [73, 6, 13, 70, 79, 36, 38], ⟨234, true, (71159/500000)⟩⟩, ⟨.polynomial 84, [29, 71, 24, 37, 74, 42, 43], ⟨689, true, (102089/500000)⟩⟩, ⟨.polynomial 32, [74, 63, 25, 65, 16, 42, 50], ⟨379, true, (13147/100000)⟩⟩, ⟨.polynomial 33, [47, 64, 67, 46, 86, 1, 50], ⟨67, true, (138981/1000000)⟩⟩, ⟨.polynomial 85, [28, 2, 80, 24, 82, 22, 57], ⟨456, true, (149651/1000000)⟩⟩, ⟨.polynomial 86, [13, 1, 37], ⟨37, true, (44401/125000)⟩⟩, ⟨.polynomial 35, [8, 89, 75], ⟨45, true, (4994/15625)⟩⟩, ⟨.polynomial 36, [90, 3, 71], ⟨56, true, (324981/1000000)⟩⟩]
def state53 : List Endpoint := [⟨56, true, (324981/1000000)⟩, ⟨45, true, (4994/15625)⟩, ⟨37, true, (44401/125000)⟩, ⟨456, true, (149651/1000000)⟩, ⟨67, true, (138981/1000000)⟩, ⟨379, true, (13147/100000)⟩, ⟨689, true, (102089/500000)⟩, ⟨234, true, (71159/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 91, [0, 65, 88], ⟨568, false, (229257/500000)⟩⟩, ⟨.polynomial 38, [16, 89, 71], ⟨18, true, (79959/250000)⟩⟩, ⟨.polynomial 87, [90, 15, 8], ⟨89, true, (254379/500000)⟩⟩, ⟨.polynomial 88, [89, 87, 6], ⟨245, true, (335651/1000000)⟩⟩, ⟨.polynomial 89, [12, 18, 10], ⟨289, true, (469571/1000000)⟩⟩, ⟨.polynomial 92, [82, 80, 24], ⟨145, true, (139881/500000)⟩⟩, ⟨.polynomial 93, [25, 78, 43], ⟨156, true, (67413/200000)⟩⟩, ⟨.polynomial 73, [24, 78, 76], ⟨589, true, (43009/125000)⟩⟩]
def state54 : List Endpoint := [⟨589, true, (43009/125000)⟩, ⟨156, true, (67413/200000)⟩, ⟨145, true, (139881/500000)⟩, ⟨289, true, (469571/1000000)⟩, ⟨245, true, (335651/1000000)⟩, ⟨89, true, (254379/500000)⟩, ⟨18, true, (79959/250000)⟩, ⟨568, false, (229257/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [35, 55], ⟨59, true, (6749/50000)⟩⟩, ⟨.polynomial 51, [3], ⟨134, false, (360119/500000)⟩⟩, ⟨.polynomial 52, [30], ⟨135, false, (109329/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [79, 94, 102, 54, 36, 76], ⟨78, false, (623749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 24, 12, 28, 101, 42, 85], ⟨169, true, (201959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 31, 104, 15, 37, 93], ⟨157, true, (93767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 32, 105, 16, 103, 44, 87], ⟨179, true, (124181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [68, 55, 19, 31, 105, 37, 32], ⟨568, true, (236431/1000000)⟩⟩]
def state55 : List Endpoint := [⟨568, true, (236431/1000000)⟩, ⟨179, true, (124181/1000000)⟩, ⟨157, true, (93767/1000000)⟩, ⟨169, true, (201959/1000000)⟩, ⟨78, false, (623749/1000000)⟩, ⟨135, false, (109329/125000)⟩, ⟨134, false, (360119/500000)⟩, ⟨59, true, (6749/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 94, 29, 32, 50, 97, 44], ⟨468, true, (1219/8000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 95, 30, 33, 59, 56, 86], ⟨678, true, (4363/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [65, 90, 22, 109, 111, 30], ⟨357, true, (3597/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 91, 23, 110, 53, 95, 2], ⟨478, true, (144749/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 92, 24, 111, 110, 4], ⟨578, true, (158109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [86, 5, 109, 21, 86], ⟨56, false, (68383/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [87, 6, 110, 22, 86, 14], ⟨689, false, (211003/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 111, 27, 118, 56, 110], ⟨236, true, (127541/1000000)⟩⟩]
def state56 : List Endpoint := [⟨236, true, (127541/1000000)⟩, ⟨689, false, (211003/500000)⟩, ⟨56, false, (68383/125000)⟩, ⟨578, true, (158109/1000000)⟩, ⟨478, true, (144749/1000000)⟩, ⟨357, true, (3597/25000)⟩, ⟨678, true, (4363/31250)⟩, ⟨468, true, (1219/8000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨236, true, (127541/1000000)⟩, ⟨689, false, (211003/500000)⟩, ⟨56, false, (68383/125000)⟩, ⟨578, true, (158109/1000000)⟩, ⟨478, true, (144749/1000000)⟩, ⟨357, true, (3597/25000)⟩, ⟨468, true, (1219/8000)⟩, ⟨568, true, (236431/1000000)⟩, ⟨179, true, (124181/1000000)⟩, ⟨157, true, (93767/1000000)⟩, ⟨169, true, (201959/1000000)⟩, ⟨78, false, (623749/1000000)⟩, ⟨135, false, (109329/125000)⟩, ⟨134, false, (360119/500000)⟩, ⟨59, true, (6749/50000)⟩, ⟨156, true, (67413/200000)⟩, ⟨289, true, (469571/1000000)⟩, ⟨245, true, (335651/1000000)⟩, ⟨89, true, (254379/500000)⟩, ⟨18, true, (79959/250000)⟩, ⟨568, false, (229257/500000)⟩, ⟨56, true, (324981/1000000)⟩, ⟨45, true, (4994/15625)⟩, ⟨379, true, (13147/100000)⟩, ⟨234, true, (71159/500000)⟩, ⟨268, true, (118833/1000000)⟩, ⟨126, true, (34129/250000)⟩, ⟨346, true, (154581/1000000)⟩, ⟨356, true, (76351/500000)⟩, ⟨345, true, (15671/125000)⟩, ⟨358, true, (141951/1000000)⟩, ⟨38, true, (12903/125000)⟩, ⟨489, true, (16531/50000)⟩, ⟨149, true, (309953/1000000)⟩, ⟨139, true, (386871/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨48, true, (338159/1000000)⟩, ⟨25, true, (412693/1000000)⟩, ⟨167, true, (150303/1000000)⟩, ⟨137, true, (372973/1000000)⟩, ⟨279, true, (77573/500000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 29, 31, 32, 33, 35, 36, 44, 46, 47, 52, 53, 54, 55, 58, 59, 61, 62, 65, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [51, 59, 25, 26, 74, 33, 32], ⟨469, true, (4453/12500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [52, 60, 26, 27, 41, 9, 59], ⟨679, true, (13049/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 17, 70, 30, 45, 50], ⟨456, false, (5121/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 12, 42, 8, 87, 40, 86], ⟨27, true, (14333/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [53, 14, 71, 72, 16, 66], ⟨156, false, (626327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [53, 14, 69, 71, 41, 84, 24], ⟨78, true, (95863/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [52, 64, 69, 10, 80, 22], ⟨279, true, (15543/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [53, 65, 70, 11, 34, 48, 74], ⟨367, true, (4167/40000)⟩⟩]
def state57 : List Endpoint := [⟨367, true, (4167/40000)⟩, ⟨279, true, (15543/100000)⟩, ⟨78, true, (95863/250000)⟩, ⟨156, false, (626327/1000000)⟩, ⟨27, true, (14333/62500)⟩, ⟨456, false, (5121/12500)⟩, ⟨679, true, (13049/125000)⟩, ⟨469, true, (4453/12500)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 46, 69, 17, 38, 43, 49], ⟨378, true, (18643/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [53, 67, 69, 12, 78, 44, 43], ⟨137, true, (93371/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [54, 68, 70, 13, 25, 69, 20], ⟨167, true, (30139/200000)⟩⟩, ⟨.polynomial 75, [43, 58], ⟨148, true, (114419/500000)⟩⟩, ⟨.polynomial 53, [8, 92, 84], ⟨25, true, (12979/31250)⟩⟩, ⟨.polynomial 54, [94, 90, 19], ⟨48, true, (2707/8000)⟩⟩, ⟨.polynomial 57, [14, 87, 42], ⟨235, true, (373243/1000000)⟩⟩, ⟨.polynomial 58, [15, 86, 7], ⟨237, true, (81179/250000)⟩⟩]
def state58 : List Endpoint := [⟨237, true, (81179/250000)⟩, ⟨235, true, (373243/1000000)⟩, ⟨48, true, (2707/8000)⟩, ⟨25, true, (12979/31250)⟩, ⟨148, true, (114419/500000)⟩, ⟨167, true, (30139/200000)⟩, ⟨137, true, (93371/250000)⟩, ⟨378, true, (18643/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 60, [21, 39, 76], ⟨359, true, (7367/20000)⟩⟩, ⟨.polynomial 62, [85, 84, 27], ⟨139, true, (387959/1000000)⟩⟩, ⟨.polynomial 63, [82, 81, 26], ⟨149, true, (310181/1000000)⟩⟩, ⟨.polynomial 64, [23, 82, 77], ⟨489, true, (330749/1000000)⟩⟩, ⟨.polynomial 65, [29, 81, 9], ⟨156, true, (168731/500000)⟩⟩, ⟨.polynomial 66, [82, 81, 19], ⟨569, true, (36299/125000)⟩⟩, ⟨.polynomial 77, [25, 82, 80], ⟨589, true, (344109/1000000)⟩⟩, ⟨.polynomial 2, [107, 102, 10, 54, 79], ⟨28, true, (122549/1000000)⟩⟩]
def state59 : List Endpoint := [⟨28, true, (122549/1000000)⟩, ⟨589, true, (344109/1000000)⟩, ⟨569, true, (36299/125000)⟩, ⟨156, true, (168731/500000)⟩, ⟨489, true, (330749/1000000)⟩, ⟨149, true, (310181/1000000)⟩, ⟨139, true, (387959/1000000)⟩, ⟨359, true, (7367/20000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 4, [103, 102, 38, 43, 77], ⟨15, true, (122891/1000000)⟩⟩, ⟨.polynomial 6, [109, 55, 107, 101, 77], ⟨38, true, (51623/500000)⟩⟩, ⟨.polynomial 7, [55, 61, 96, 95, 39], ⟨358, true, (71009/500000)⟩⟩, ⟨.polynomial 78, [51, 92, 44, 97, 70], ⟨248, true, (29053/200000)⟩⟩, ⟨.polynomial 79, [110, 93, 50, 1, 82], ⟨345, true, (125423/1000000)⟩⟩, ⟨.polynomial 90, [4, 34, 109, 98, 85], ⟨157, true, (93809/1000000)⟩⟩, ⟨.polynomial 94, [112, 91, 110, 58, 32], ⟨357, true, (143937/1000000)⟩⟩, ⟨.polynomial 80, [111, 38, 110, 92, 33], ⟨578, true, (158171/1000000)⟩⟩]
def state60 : List Endpoint := [⟨578, true, (158171/1000000)⟩, ⟨357, true, (143937/1000000)⟩, ⟨157, true, (93809/1000000)⟩, ⟨345, true, (125423/1000000)⟩, ⟨248, true, (29053/200000)⟩, ⟨358, true, (71009/500000)⟩, ⟨38, true, (51623/500000)⟩, ⟨15, true, (122891/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 95, [53, 73, 109, 60, 52], ⟨36, true, (22507/200000)⟩⟩, ⟨.polynomial 16, [54, 92, 110, 12, 53], ⟨16, true, (67181/500000)⟩⟩, ⟨.polynomial 81, [109, 12, 107, 33, 31], ⟨269, true, (146789/1000000)⟩⟩, ⟨.polynomial 68, [97, 2, 17, 56, 18, 1, 47], ⟨69, true, (212703/1000000)⟩⟩, ⟨.polynomial 69, [97, 10, 28, 115, 5, 113, 47], ⟨356, true, (76381/500000)⟩⟩, ⟨.polynomial 23, [9, 104, 17, 37, 111, 78, 87], ⟨346, true, (77329/500000)⟩⟩, ⟨.polynomial 26, [13, 42, 57, 104, 117, 102, 83], ⟨47, true, (133783/1000000)⟩⟩, ⟨.polynomial 71, [123, 18, 24, 5, 26, 107, 95], ⟨126, true, (13709/100000)⟩⟩]
def state61 : List Endpoint := [⟨126, true, (13709/100000)⟩, ⟨47, true, (133783/1000000)⟩, ⟨346, true, (77329/500000)⟩, ⟨356, true, (76381/500000)⟩, ⟨69, true, (212703/1000000)⟩, ⟨269, true, (146789/1000000)⟩, ⟨16, true, (67181/500000)⟩, ⟨36, true, (22507/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨126, true, (13709/100000)⟩, ⟨47, true, (133783/1000000)⟩, ⟨346, true, (77329/500000)⟩, ⟨356, true, (76381/500000)⟩, ⟨69, true, (212703/1000000)⟩, ⟨269, true, (146789/1000000)⟩, ⟨16, true, (67181/500000)⟩, ⟨36, true, (22507/200000)⟩, ⟨578, true, (158171/1000000)⟩, ⟨357, true, (143937/1000000)⟩, ⟨157, true, (93809/1000000)⟩, ⟨345, true, (125423/1000000)⟩, ⟨248, true, (29053/200000)⟩, ⟨358, true, (71009/500000)⟩, ⟨38, true, (51623/500000)⟩, ⟨15, true, (122891/1000000)⟩, ⟨28, true, (122549/1000000)⟩, ⟨589, true, (344109/1000000)⟩, ⟨569, true, (36299/125000)⟩, ⟨156, true, (168731/500000)⟩, ⟨489, true, (330749/1000000)⟩, ⟨149, true, (310181/1000000)⟩, ⟨139, true, (387959/1000000)⟩, ⟨237, true, (81179/250000)⟩, ⟨235, true, (373243/1000000)⟩, ⟨48, true, (2707/8000)⟩, ⟨25, true, (12979/31250)⟩, ⟨148, true, (114419/500000)⟩, ⟨167, true, (30139/200000)⟩, ⟨137, true, (93371/250000)⟩, ⟨378, true, (18643/125000)⟩, ⟨367, true, (4167/40000)⟩, ⟨279, true, (15543/100000)⟩, ⟨78, true, (95863/250000)⟩, ⟨27, true, (14333/62500)⟩, ⟨469, true, (4453/12500)⟩, ⟨689, false, (211003/500000)⟩, ⟨56, false, (68383/125000)⟩, ⟨568, true, (236431/1000000)⟩, ⟨179, true, (124181/1000000)⟩, ⟨169, true, (201959/1000000)⟩, ⟨134, false, (360119/500000)⟩, ⟨245, true, (335651/1000000)⟩, ⟨89, true, (254379/500000)⟩, ⟨56, true, (324981/1000000)⟩, ⟨45, true, (4994/15625)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 39, 41, 42, 47, 48, 50, 53, 57, 58, 61, 62, 75, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 28, [45, 64, 70, 6, 25, 19, 59], ⟨146, true, (11153/62500)⟩⟩, ⟨.polynomial 82, [90, 39, 25, 83, 27, 48, 62], ⟨268, true, (59609/500000)⟩⟩, ⟨.polynomial 83, [77, 7, 14, 74, 83, 37, 38], ⟨234, true, (35717/250000)⟩⟩, ⟨.polynomial 84, [30, 75, 49, 38, 78, 43, 44], ⟨689, true, (204543/1000000)⟩⟩, ⟨.polynomial 32, [78, 67, 50, 69, 17, 43, 55], ⟨379, true, (65759/500000)⟩⟩, ⟨.polynomial 33, [49, 68, 71, 48, 90, 1, 55], ⟨67, true, (8721/62500)⟩⟩, ⟨.polynomial 85, [48, 2, 84, 26, 86, 23, 61], ⟨456, true, (74967/500000)⟩⟩, ⟨.polynomial 86, [14, 1, 38], ⟨37, true, (178123/500000)⟩⟩]
def state62 : List Endpoint := [⟨37, true, (178123/500000)⟩, ⟨456, true, (74967/500000)⟩, ⟨67, true, (8721/62500)⟩, ⟨379, true, (65759/500000)⟩, ⟨689, true, (204543/1000000)⟩, ⟨234, true, (35717/250000)⟩, ⟨268, true, (59609/500000)⟩, ⟨146, true, (11153/62500)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 35, [9, 93, 79], ⟨45, true, (319783/1000000)⟩⟩, ⟨.polynomial 36, [94, 3, 75], ⟨56, true, (10173/31250)⟩⟩, ⟨.polynomial 91, [0, 69, 92], ⟨568, false, (457959/1000000)⟩⟩, ⟨.polynomial 38, [17, 93, 75], ⟨18, true, (160181/500000)⟩⟩, ⟨.polynomial 87, [94, 16, 8], ⟨89, true, (255123/500000)⟩⟩, ⟨.polynomial 88, [93, 91, 6], ⟨245, true, (167967/500000)⟩⟩, ⟨.polynomial 89, [12, 19, 10], ⟨289, true, (9411/20000)⟩⟩, ⟨.polynomial 96, [17, 88, 14], ⟨134, true, (213053/500000)⟩⟩]
def state63 : List Endpoint := [⟨134, true, (213053/500000)⟩, ⟨289, true, (9411/20000)⟩, ⟨245, true, (167967/500000)⟩, ⟨89, true, (255123/500000)⟩, ⟨18, true, (160181/500000)⟩, ⟨568, false, (457959/1000000)⟩, ⟨56, true, (10173/31250)⟩, ⟨45, true, (319783/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 92, [87, 85, 26], ⟨145, true, (279809/1000000)⟩⟩, ⟨.polynomial 93, [27, 83, 45], ⟨156, true, (10547/31250)⟩⟩, ⟨.polynomial 73, [26, 83, 81], ⟨589, true, (344171/1000000)⟩⟩, ⟨.polynomial 48, [37, 56], ⟨59, true, (1351/10000)⟩⟩, ⟨.polynomial 51, [3], ⟨134, false, (720191/1000000)⟩⟩, ⟨.polynomial 51, [5], ⟨145, false, (286947/500000)⟩⟩, ⟨.polynomial 52, [33], ⟨135, false, (874577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [85, 100, 108, 57, 39, 82], ⟨78, false, (124741/200000)⟩⟩]
def state64 : List Endpoint := [⟨78, false, (124741/200000)⟩, ⟨135, false, (874577/1000000)⟩, ⟨145, false, (286947/500000)⟩, ⟨134, false, (720191/1000000)⟩, ⟨59, true, (1351/10000)⟩, ⟨589, true, (344171/1000000)⟩, ⟨156, true, (10547/31250)⟩, ⟨145, true, (279809/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 27, 14, 31, 107, 46, 91], ⟨169, true, (202549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 34, 110, 17, 40, 99], ⟨157, true, (93817/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 35, 111, 18, 109, 48, 93], ⟨179, true, (15537/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [75, 58, 21, 34, 111, 40, 35], ⟨568, true, (59131/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [88, 100, 32, 35, 53, 103, 48], ⟨468, true, (38137/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [89, 101, 33, 36, 62, 59, 92], ⟨678, true, (13979/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [67, 96, 24, 115, 117, 33], ⟨357, true, (35987/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [68, 97, 25, 116, 56, 101, 2], ⟨478, true, (36209/250000)⟩⟩]
def state65 : List Endpoint := [⟨478, true, (36209/250000)⟩, ⟨357, true, (35987/250000)⟩, ⟨678, true, (13979/100000)⟩, ⟨468, true, (38137/250000)⟩, ⟨568, true, (59131/250000)⟩, ⟨179, true, (15537/125000)⟩, ⟨157, true, (93817/1000000)⟩, ⟨169, true, (202549/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨478, true, (36209/250000)⟩, ⟨357, true, (35987/250000)⟩, ⟨678, true, (13979/100000)⟩, ⟨468, true, (38137/250000)⟩, ⟨568, true, (59131/250000)⟩, ⟨179, true, (15537/125000)⟩, ⟨157, true, (93817/1000000)⟩, ⟨169, true, (202549/1000000)⟩, ⟨78, false, (124741/200000)⟩, ⟨135, false, (874577/1000000)⟩, ⟨145, false, (286947/500000)⟩, ⟨134, false, (720191/1000000)⟩, ⟨59, true, (1351/10000)⟩, ⟨589, true, (344171/1000000)⟩, ⟨156, true, (10547/31250)⟩, ⟨289, true, (9411/20000)⟩, ⟨245, true, (167967/500000)⟩, ⟨89, true, (255123/500000)⟩, ⟨18, true, (160181/500000)⟩, ⟨568, false, (457959/1000000)⟩, ⟨56, true, (10173/31250)⟩, ⟨45, true, (319783/1000000)⟩, ⟨67, true, (8721/62500)⟩, ⟨379, true, (65759/500000)⟩, ⟨234, true, (35717/250000)⟩, ⟨268, true, (59609/500000)⟩, ⟨126, true, (13709/100000)⟩, ⟨346, true, (77329/500000)⟩, ⟨356, true, (76381/500000)⟩, ⟨345, true, (125423/1000000)⟩, ⟨358, true, (71009/500000)⟩, ⟨38, true, (51623/500000)⟩, ⟨489, true, (330749/1000000)⟩, ⟨149, true, (310181/1000000)⟩, ⟨139, true, (387959/1000000)⟩, ⟨237, true, (81179/250000)⟩, ⟨48, true, (2707/8000)⟩, ⟨25, true, (12979/31250)⟩, ⟨167, true, (30139/200000)⟩, ⟨137, true, (93371/250000)⟩, ⟨279, true, (15543/100000)⟩, ⟨56, false, (68383/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 26, 27, 29, 30, 32, 34, 35, 43, 45, 46, 52, 53, 54, 55, 57, 58, 60, 61, 64, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [41, 62, 22, 81, 80, 4], ⟨578, true, (158187/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [56, 5, 79, 21, 56], ⟨56, false, (546971/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [57, 6, 80, 22, 56, 15], ⟨689, false, (1317/3125)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 81, 25, 88, 38, 80], ⟨236, true, (2551/20000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [56, 64, 29, 30, 79, 37, 36], ⟨469, true, (8911/25000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [57, 65, 30, 31, 45, 10, 64], ⟨679, true, (52227/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 20, 75, 34, 51, 16], ⟨456, false, (409487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 13, 46, 8, 92, 44, 91], ⟨27, true, (28831/125000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (28831/125000)⟩, ⟨456, false, (409487/1000000)⟩, ⟨679, true, (52227/500000)⟩, ⟨469, true, (8911/25000)⟩, ⟨236, true, (2551/20000)⟩, ⟨689, false, (1317/3125)⟩, ⟨56, false, (546971/1000000)⟩, ⟨578, true, (158187/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [58, 15, 76, 77, 17, 71], ⟨156, false, (626287/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [19, 15, 74, 76, 45, 89, 27], ⟨78, true, (76771/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [58, 69, 74, 10, 85, 25], ⟨279, true, (3889/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [59, 70, 75, 11, 38, 54, 79], ⟨367, true, (20837/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 50, 74, 18, 42, 54, 55], ⟨378, true, (149179/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [59, 72, 74, 12, 83, 55, 47], ⟨137, true, (373743/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [60, 73, 75, 13, 28, 74, 21], ⟨167, true, (150901/1000000)⟩⟩, ⟨.polynomial 75, [47, 64], ⟨148, true, (228927/1000000)⟩⟩]
def state67 : List Endpoint := [⟨148, true, (228927/1000000)⟩, ⟨167, true, (150901/1000000)⟩, ⟨137, true, (373743/1000000)⟩, ⟨378, true, (149179/1000000)⟩, ⟨367, true, (20837/200000)⟩, ⟨279, true, (3889/25000)⟩, ⟨78, true, (76771/200000)⟩, ⟨156, false, (626287/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 53, [8, 97, 89], ⟨25, true, (52081/125000)⟩⟩, ⟨.polynomial 54, [99, 95, 20], ⟨48, true, (84637/250000)⟩⟩, ⟨.polynomial 57, [14, 92, 46], ⟨235, true, (5833/15625)⟩⟩, ⟨.polynomial 58, [15, 91, 7], ⟨237, true, (64947/200000)⟩⟩, ⟨.polynomial 60, [21, 43, 81], ⟨359, true, (184233/500000)⟩⟩, ⟨.polynomial 62, [90, 89, 28], ⟨139, true, (388549/1000000)⟩⟩, ⟨.polynomial 63, [87, 86, 27], ⟨149, true, (38787/125000)⟩⟩, ⟨.polynomial 64, [23, 87, 82], ⟨489, true, (82709/250000)⟩⟩]
def state68 : List Endpoint := [⟨489, true, (82709/250000)⟩, ⟨149, true, (38787/125000)⟩, ⟨139, true, (388549/1000000)⟩, ⟨359, true, (184233/500000)⟩, ⟨237, true, (64947/200000)⟩, ⟨235, true, (5833/15625)⟩, ⟨48, true, (84637/250000)⟩, ⟨25, true, (52081/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 65, [30, 86, 9], ⟨156, true, (168859/500000)⟩⟩, ⟨.polynomial 66, [87, 86, 19], ⟨569, true, (145227/500000)⟩⟩, ⟨.polynomial 77, [25, 87, 85], ⟨589, true, (344187/1000000)⟩⟩, ⟨.polynomial 2, [112, 107, 10, 58, 84], ⟨28, true, (24543/200000)⟩⟩, ⟨.polynomial 4, [108, 107, 40, 46, 82], ⟨15, true, (15377/125000)⟩⟩, ⟨.polynomial 6, [114, 59, 112, 106, 82], ⟨38, true, (51627/500000)⟩⟩, ⟨.polynomial 7, [59, 72, 101, 100, 41], ⟨358, true, (142051/1000000)⟩⟩, ⟨.polynomial 78, [55, 97, 47, 102, 76], ⟨248, true, (72759/500000)⟩⟩]
def state69 : List Endpoint := [⟨248, true, (72759/500000)⟩, ⟨358, true, (142051/1000000)⟩, ⟨38, true, (51627/500000)⟩, ⟨15, true, (15377/125000)⟩, ⟨28, true, (24543/200000)⟩, ⟨589, true, (344187/1000000)⟩, ⟨569, true, (145227/500000)⟩, ⟨156, true, (168859/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 79, [115, 98, 53, 1, 87], ⟨345, true, (62731/500000)⟩⟩, ⟨.polynomial 90, [4, 34, 114, 103, 90], ⟨157, true, (93839/1000000)⟩⟩, ⟨.polynomial 94, [117, 96, 115, 62, 32], ⟨357, true, (35993/250000)⟩⟩, ⟨.polynomial 80, [116, 39, 115, 97, 33], ⟨578, true, (79107/500000)⟩⟩, ⟨.polynomial 95, [56, 79, 114, 64, 55], ⟨36, true, (112823/1000000)⟩⟩, ⟨.polynomial 16, [57, 97, 115, 12, 56], ⟨16, true, (13469/100000)⟩⟩, ⟨.polynomial 81, [114, 12, 112, 33, 31], ⟨269, true, (73459/500000)⟩⟩, ⟨.polynomial 68, [102, 2, 17, 59, 18, 1, 48], ⟨69, true, (213369/1000000)⟩⟩]
def state70 : List Endpoint := [⟨69, true, (213369/1000000)⟩, ⟨269, true, (73459/500000)⟩, ⟨16, true, (13469/100000)⟩, ⟨36, true, (112823/1000000)⟩, ⟨578, true, (79107/500000)⟩, ⟨357, true, (35993/250000)⟩, ⟨157, true, (93839/1000000)⟩, ⟨345, true, (62731/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨69, true, (213369/1000000)⟩, ⟨269, true, (73459/500000)⟩, ⟨16, true, (13469/100000)⟩, ⟨36, true, (112823/1000000)⟩, ⟨578, true, (79107/500000)⟩, ⟨357, true, (35993/250000)⟩, ⟨157, true, (93839/1000000)⟩, ⟨345, true, (62731/500000)⟩, ⟨248, true, (72759/500000)⟩, ⟨358, true, (142051/1000000)⟩, ⟨38, true, (51627/500000)⟩, ⟨15, true, (15377/125000)⟩, ⟨28, true, (24543/200000)⟩, ⟨589, true, (344187/1000000)⟩, ⟨569, true, (145227/500000)⟩, ⟨156, true, (168859/500000)⟩, ⟨489, true, (82709/250000)⟩, ⟨149, true, (38787/125000)⟩, ⟨139, true, (388549/1000000)⟩, ⟨237, true, (64947/200000)⟩, ⟨235, true, (5833/15625)⟩, ⟨48, true, (84637/250000)⟩, ⟨25, true, (52081/125000)⟩, ⟨148, true, (228927/1000000)⟩, ⟨167, true, (150901/1000000)⟩, ⟨137, true, (373743/1000000)⟩, ⟨378, true, (149179/1000000)⟩, ⟨367, true, (20837/200000)⟩, ⟨279, true, (3889/25000)⟩, ⟨78, true, (76771/200000)⟩, ⟨27, true, (28831/125000)⟩, ⟨469, true, (8911/25000)⟩, ⟨236, true, (2551/20000)⟩, ⟨689, false, (1317/3125)⟩, ⟨56, false, (546971/1000000)⟩, ⟨478, true, (36209/250000)⟩, ⟨568, true, (59131/250000)⟩, ⟨179, true, (15537/125000)⟩, ⟨169, true, (202549/1000000)⟩, ⟨78, false, (124741/200000)⟩, ⟨134, false, (720191/1000000)⟩, ⟨245, true, (167967/500000)⟩, ⟨89, true, (255123/500000)⟩, ⟨18, true, (160181/500000)⟩, ⟨56, true, (10173/31250)⟩, ⟨45, true, (319783/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 36, 37, 38, 40, 44, 45, 47, 48, 51, 56, 57, 58, 60, 61, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 69, [66, 10, 27, 84, 5, 82, 39], ⟨356, true, (15279/100000)⟩⟩, ⟨.polynomial 23, [9, 73, 17, 33, 80, 48, 56], ⟨346, true, (154701/1000000)⟩⟩, ⟨.polynomial 26, [13, 37, 45, 73, 86, 71, 53], ⟨47, true, (1071/8000)⟩⟩, ⟨.polynomial 71, [92, 18, 23, 5, 25, 76, 64], ⟨126, true, (2147/15625)⟩⟩, ⟨.polynomial 28, [49, 68, 74, 6, 25, 19, 63], ⟨146, true, (89333/500000)⟩⟩, ⟨.polynomial 82, [94, 41, 25, 87, 27, 52, 66], ⟨268, true, (119409/1000000)⟩⟩, ⟨.polynomial 83, [81, 7, 14, 78, 87, 37, 39], ⟨234, true, (35797/250000)⟩⟩, ⟨.polynomial 84, [30, 79, 53, 38, 82, 45, 47], ⟨689, true, (204727/1000000)⟩⟩]
def state71 : List Endpoint := [⟨689, true, (204727/1000000)⟩, ⟨234, true, (35797/250000)⟩, ⟨268, true, (119409/1000000)⟩, ⟨146, true, (89333/500000)⟩, ⟨126, true, (2147/15625)⟩, ⟨47, true, (1071/8000)⟩, ⟨346, true, (154701/1000000)⟩, ⟨356, true, (15279/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 32, [82, 71, 54, 73, 17, 45, 59], ⟨379, true, (65771/500000)⟩⟩, ⟨.polynomial 33, [53, 72, 75, 51, 94, 1, 59], ⟨67, true, (34959/250000)⟩⟩, ⟨.polynomial 85, [51, 2, 88, 26, 90, 23, 65], ⟨456, true, (18761/125000)⟩⟩, ⟨.polynomial 86, [14, 1, 38], ⟨37, true, (89211/250000)⟩⟩, ⟨.polynomial 35, [9, 97, 83], ⟨45, true, (2559/8000)⟩⟩, ⟨.polynomial 36, [98, 3, 79], ⟨56, true, (81459/250000)⟩⟩, ⟨.polynomial 91, [0, 73, 96], ⟨568, false, (457659/1000000)⟩⟩, ⟨.polynomial 38, [17, 97, 79], ⟨18, true, (32069/100000)⟩⟩]
def state72 : List Endpoint := [⟨18, true, (32069/100000)⟩, ⟨568, false, (457659/1000000)⟩, ⟨56, true, (81459/250000)⟩, ⟨45, true, (2559/8000)⟩, ⟨37, true, (89211/250000)⟩, ⟨456, true, (18761/125000)⟩, ⟨67, true, (34959/250000)⟩, ⟨379, true, (65771/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 87, [98, 16, 8], ⟨89, true, (63887/125000)⟩⟩, ⟨.polynomial 88, [97, 95, 6], ⟨245, true, (42011/125000)⟩⟩, ⟨.polynomial 89, [12, 19, 10], ⟨289, true, (235527/500000)⟩⟩, ⟨.polynomial 96, [17, 92, 14], ⟨134, true, (426367/1000000)⟩⟩, ⟨.polynomial 92, [91, 89, 26], ⟨145, true, (279839/1000000)⟩⟩, ⟨.polynomial 93, [27, 87, 45], ⟨156, true, (16887/50000)⟩⟩, ⟨.polynomial 48, [36, 56], ⟨59, true, (27031/200000)⟩⟩, ⟨.polynomial 51, [2], ⟨134, false, (720161/1000000)⟩⟩]
def state73 : List Endpoint := [⟨134, false, (720161/1000000)⟩, ⟨59, true, (27031/200000)⟩, ⟨156, true, (16887/50000)⟩, ⟨145, true, (279839/1000000)⟩, ⟨134, true, (426367/1000000)⟩, ⟨289, true, (235527/500000)⟩, ⟨245, true, (42011/125000)⟩, ⟨89, true, (63887/125000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 51, [4], ⟨145, false, (573633/1000000)⟩⟩, ⟨.polynomial 52, [32], ⟨135, false, (437269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [88, 103, 111, 56, 38, 85], ⟨78, false, (311841/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [88, 26, 13, 30, 110, 45, 94], ⟨169, true, (20287/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [89, 33, 113, 16, 39, 102], ⟨157, true, (93843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 34, 114, 17, 112, 47, 96], ⟨179, true, (124359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [78, 57, 20, 33, 114, 39, 34], ⟨568, true, (23657/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [91, 103, 31, 34, 52, 106, 47], ⟨468, true, (152661/1000000)⟩⟩]
def state74 : List Endpoint := [⟨468, true, (152661/1000000)⟩, ⟨568, true, (23657/100000)⟩, ⟨179, true, (124359/1000000)⟩, ⟨157, true, (93843/1000000)⟩, ⟨169, true, (20287/100000)⟩, ⟨78, false, (311841/500000)⟩, ⟨135, false, (437269/500000)⟩, ⟨145, false, (573633/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨468, true, (152661/1000000)⟩, ⟨568, true, (23657/100000)⟩, ⟨179, true, (124359/1000000)⟩, ⟨157, true, (93843/1000000)⟩, ⟨169, true, (20287/100000)⟩, ⟨78, false, (311841/500000)⟩, ⟨135, false, (437269/500000)⟩, ⟨145, false, (573633/1000000)⟩, ⟨134, false, (720161/1000000)⟩, ⟨59, true, (27031/200000)⟩, ⟨156, true, (16887/50000)⟩, ⟨289, true, (235527/500000)⟩, ⟨245, true, (42011/125000)⟩, ⟨89, true, (63887/125000)⟩, ⟨18, true, (32069/100000)⟩, ⟨568, false, (457659/1000000)⟩, ⟨56, true, (81459/250000)⟩, ⟨45, true, (2559/8000)⟩, ⟨67, true, (34959/250000)⟩, ⟨379, true, (65771/500000)⟩, ⟨234, true, (35797/250000)⟩, ⟨268, true, (119409/1000000)⟩, ⟨126, true, (2147/15625)⟩, ⟨346, true, (154701/1000000)⟩, ⟨356, true, (15279/100000)⟩, ⟨69, true, (213369/1000000)⟩, ⟨36, true, (112823/1000000)⟩, ⟨345, true, (62731/500000)⟩, ⟨358, true, (142051/1000000)⟩, ⟨38, true, (51627/500000)⟩, ⟨489, true, (82709/250000)⟩, ⟨149, true, (38787/125000)⟩, ⟨139, true, (388549/1000000)⟩, ⟨237, true, (64947/200000)⟩, ⟨48, true, (84637/250000)⟩, ⟨25, true, (52081/125000)⟩, ⟨167, true, (150901/1000000)⟩, ⟨137, true, (373743/1000000)⟩, ⟨378, true, (149179/1000000)⟩, ⟨279, true, (3889/25000)⟩, ⟨78, true, (76771/200000)⟩, ⟨56, false, (546971/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 28, 30, 31, 32, 35, 39, 41, 42, 48, 49, 50, 51, 53, 54, 56, 57, 58, 60, 61, 66, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [56, 68, 25, 26, 40, 38, 59], ⟨678, true, (139889/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [42, 63, 19, 82, 84, 25], ⟨357, true, (143977/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 64, 20, 83, 36, 68, 2], ⟨478, true, (144893/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [44, 65, 21, 84, 83, 4], ⟨578, true, (79111/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [59, 5, 82, 20, 59], ⟨56, false, (21877/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 83, 23, 90, 38, 82], ⟨236, true, (25511/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [58, 66, 27, 28, 81, 37, 36], ⟨469, true, (71309/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [59, 67, 28, 29, 46, 9, 66], ⟨679, true, (20897/200000)⟩⟩]
def state75 : List Endpoint := [⟨679, true, (20897/200000)⟩, ⟨469, true, (71309/200000)⟩, ⟨236, true, (25511/200000)⟩, ⟨56, false, (21877/40000)⟩, ⟨578, true, (79111/500000)⟩, ⟨478, true, (144893/1000000)⟩, ⟨357, true, (143977/1000000)⟩, ⟨678, true, (139889/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 11, 45, 6, 93, 43, 92], ⟨27, true, (115657/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [59, 13, 77, 78, 15, 72], ⟨156, false, (626259/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [17, 13, 75, 77, 44, 90, 24], ⟨78, true, (192067/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [59, 70, 75, 8, 86, 22], ⟨279, true, (38907/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [60, 71, 76, 9, 35, 55, 80], ⟨367, true, (104191/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 49, 75, 16, 41, 55, 56], ⟨378, true, (149197/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 73, 75, 10, 84, 56, 46], ⟨137, true, (186941/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [61, 74, 76, 11, 25, 75, 19], ⟨167, true, (37753/250000)⟩⟩]
def state76 : List Endpoint := [⟨167, true, (37753/250000)⟩, ⟨137, true, (186941/500000)⟩, ⟨378, true, (149197/1000000)⟩, ⟨367, true, (104191/1000000)⟩, ⟨279, true, (38907/250000)⟩, ⟨78, true, (192067/500000)⟩, ⟨156, false, (626259/1000000)⟩, ⟨27, true, (115657/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 75, [46, 65], ⟨148, true, (228987/1000000)⟩⟩, ⟨.polynomial 53, [8, 98, 90], ⟨25, true, (208657/500000)⟩⟩, ⟨.polynomial 54, [100, 96, 18], ⟨48, true, (338661/1000000)⟩⟩, ⟨.polynomial 57, [13, 93, 43], ⟨235, true, (74669/200000)⟩⟩, ⟨.polynomial 58, [14, 92, 7], ⟨237, true, (162373/500000)⟩⟩, ⟨.polynomial 60, [19, 40, 82], ⟨359, true, (368519/1000000)⟩⟩, ⟨.polynomial 62, [91, 90, 26], ⟨139, true, (38887/100000)⟩⟩, ⟨.polynomial 63, [88, 87, 25], ⟨149, true, (310359/1000000)⟩⟩]
def state77 : List Endpoint := [⟨149, true, (310359/1000000)⟩, ⟨139, true, (38887/100000)⟩, ⟨359, true, (368519/1000000)⟩, ⟨237, true, (162373/500000)⟩, ⟨235, true, (74669/200000)⟩, ⟨48, true, (338661/1000000)⟩, ⟨25, true, (208657/500000)⟩, ⟨148, true, (228987/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 64, [21, 88, 83], ⟨489, true, (330893/1000000)⟩⟩, ⟨.polynomial 65, [28, 87, 9], ⟨156, true, (67571/200000)⟩⟩, ⟨.polynomial 66, [88, 87, 18], ⟨569, true, (58097/200000)⟩⟩, ⟨.polynomial 2, [112, 107, 9, 56, 84], ⟨28, true, (122797/1000000)⟩⟩, ⟨.polynomial 4, [108, 107, 37, 42, 82], ⟨15, true, (61543/500000)⟩⟩, ⟨.polynomial 6, [114, 57, 112, 106, 82], ⟨38, true, (51629/500000)⟩⟩, ⟨.polynomial 7, [57, 72, 101, 100, 38], ⟨358, true, (142073/1000000)⟩⟩, ⟨.polynomial 78, [51, 97, 43, 102, 76], ⟨248, true, (72831/500000)⟩⟩]
def state78 : List Endpoint := [⟨248, true, (72831/500000)⟩, ⟨358, true, (142073/1000000)⟩, ⟨38, true, (51629/500000)⟩, ⟨15, true, (61543/500000)⟩, ⟨28, true, (122797/1000000)⟩, ⟨569, true, (58097/200000)⟩, ⟨156, true, (67571/200000)⟩, ⟨489, true, (330893/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨248, true, (72831/500000)⟩, ⟨358, true, (142073/1000000)⟩, ⟨38, true, (51629/500000)⟩, ⟨15, true, (61543/500000)⟩, ⟨28, true, (122797/1000000)⟩, ⟨569, true, (58097/200000)⟩, ⟨156, true, (67571/200000)⟩, ⟨489, true, (330893/1000000)⟩, ⟨149, true, (310359/1000000)⟩, ⟨139, true, (38887/100000)⟩, ⟨359, true, (368519/1000000)⟩, ⟨237, true, (162373/500000)⟩, ⟨235, true, (74669/200000)⟩, ⟨48, true, (338661/1000000)⟩, ⟨25, true, (208657/500000)⟩, ⟨148, true, (228987/1000000)⟩, ⟨167, true, (37753/250000)⟩, ⟨137, true, (186941/500000)⟩, ⟨378, true, (149197/1000000)⟩, ⟨367, true, (104191/1000000)⟩, ⟨279, true, (38907/250000)⟩, ⟨78, true, (192067/500000)⟩, ⟨27, true, (115657/500000)⟩, ⟨469, true, (71309/200000)⟩, ⟨236, true, (25511/200000)⟩, ⟨56, false, (21877/40000)⟩, ⟨357, true, (143977/1000000)⟩, ⟨568, true, (23657/100000)⟩, ⟨179, true, (124359/1000000)⟩, ⟨169, true, (20287/100000)⟩, ⟨78, false, (311841/500000)⟩, ⟨135, false, (437269/500000)⟩, ⟨134, false, (720161/1000000)⟩, ⟨89, true, (63887/125000)⟩, ⟨568, false, (457659/1000000)⟩, ⟨56, true, (81459/250000)⟩, ⟨45, true, (2559/8000)⟩, ⟨356, true, (15279/100000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 30, 33, 34, 36, 37, 38, 40, 45, 47, 48, 49, 56, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 79, [77, 61, 36, 1, 50], ⟨345, true, (25097/200000)⟩⟩, ⟨.polynomial 90, [4, 27, 76, 66, 53], ⟨157, true, (18771/200000)⟩⟩, ⟨.polynomial 94, [79, 59, 77, 39, 27], ⟨357, true, (143989/1000000)⟩⟩, ⟨.polynomial 80, [78, 30, 77, 60, 28], ⟨578, true, (31647/200000)⟩⟩, ⟨.polynomial 95, [39, 43, 76, 41, 38], ⟨36, true, (56489/500000)⟩⟩, ⟨.polynomial 16, [40, 60, 77, 11, 39], ⟨16, true, (134867/1000000)⟩⟩, ⟨.polynomial 68, [64, 1, 15, 41, 16, 0, 37], ⟨69, true, (21373/100000)⟩⟩, ⟨.polynomial 69, [64, 9, 26, 81, 4, 79, 37], ⟨356, true, (76403/500000)⟩⟩]
def state79 : List Endpoint := [⟨356, true, (76403/500000)⟩, ⟨69, true, (21373/100000)⟩, ⟨16, true, (134867/1000000)⟩, ⟨36, true, (56489/500000)⟩, ⟨578, true, (31647/200000)⟩, ⟨357, true, (143989/1000000)⟩, ⟨157, true, (18771/200000)⟩, ⟨345, true, (25097/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 23, [8, 71, 15, 32, 77, 47, 54], ⟨346, true, (77363/500000)⟩⟩, ⟨.polynomial 71, [88, 15, 21, 3, 23, 73, 61], ⟨126, true, (137573/1000000)⟩⟩, ⟨.polynomial 28, [46, 65, 71, 4, 23, 16, 60], ⟨146, true, (178791/1000000)⟩⟩, ⟨.polynomial 82, [90, 38, 23, 83, 25, 50, 63], ⟨268, true, (7469/62500)⟩⟩, ⟨.polynomial 84, [27, 75, 50, 35, 78, 41, 44], ⟨689, true, (204829/1000000)⟩⟩, ⟨.polynomial 32, [78, 67, 51, 69, 14, 41, 56], ⟨379, true, (32889/250000)⟩⟩, ⟨.polynomial 33, [49, 68, 71, 47, 89, 1, 56], ⟨67, true, (35001/250000)⟩⟩, ⟨.polynomial 86, [10, 0, 34], ⟨37, true, (357173/1000000)⟩⟩]
def state80 : List Endpoint := [⟨37, true, (357173/1000000)⟩, ⟨67, true, (35001/250000)⟩, ⟨379, true, (32889/250000)⟩, ⟨689, true, (204829/1000000)⟩, ⟨268, true, (7469/62500)⟩, ⟨146, true, (178791/1000000)⟩, ⟨126, true, (137573/1000000)⟩, ⟨346, true, (77363/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 36, [91, 1, 73], ⟨56, true, (81501/250000)⟩⟩, ⟨.polynomial 91, [0, 67, 89], ⟨568, false, (457491/1000000)⟩⟩, ⟨.polynomial 38, [12, 90, 73], ⟨18, true, (320867/1000000)⟩⟩, ⟨.polynomial 87, [91, 12, 6], ⟨89, true, (511559/1000000)⟩⟩, ⟨.polynomial 96, [11, 84, 9], ⟨134, true, (426517/1000000)⟩⟩, ⟨.polynomial 92, [83, 81, 19], ⟨145, true, (55971/200000)⟩⟩, ⟨.polynomial 93, [20, 79, 38], ⟨156, true, (337867/1000000)⟩⟩, ⟨.polynomial 48, [28, 48], ⟨59, true, (135183/1000000)⟩⟩]
def state81 : List Endpoint := [⟨59, true, (135183/1000000)⟩, ⟨156, true, (337867/1000000)⟩, ⟨145, true, (55971/200000)⟩, ⟨134, true, (426517/1000000)⟩, ⟨89, true, (511559/1000000)⟩, ⟨18, true, (320867/1000000)⟩, ⟨568, false, (457491/1000000)⟩, ⟨56, true, (81501/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 51, [2], ⟨134, false, (144029/200000)⟩⟩, ⟨.polynomial 51, [4], ⟨145, false, (573483/1000000)⟩⟩, ⟨.polynomial 52, [25], ⟨135, false, (174903/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [80, 94, 102, 49, 31, 77], ⟨78, false, (623671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 20, 11, 23, 101, 37, 86], ⟨169, true, (101523/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 26, 104, 13, 32, 94], ⟨157, true, (2933/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 27, 105, 14, 103, 39, 88], ⟨179, true, (124393/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [71, 50, 16, 26, 105, 32, 27], ⟨568, true, (236597/1000000)⟩⟩]
def state82 : List Endpoint := [⟨568, true, (236597/1000000)⟩, ⟨179, true, (124393/1000000)⟩, ⟨157, true, (2933/31250)⟩, ⟨169, true, (101523/500000)⟩, ⟨78, false, (623671/1000000)⟩, ⟨135, false, (174903/200000)⟩, ⟨145, false, (573483/1000000)⟩, ⟨134, false, (144029/200000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨568, true, (236597/1000000)⟩, ⟨179, true, (124393/1000000)⟩, ⟨157, true, (2933/31250)⟩, ⟨169, true, (101523/500000)⟩, ⟨78, false, (623671/1000000)⟩, ⟨135, false, (174903/200000)⟩, ⟨145, false, (573483/1000000)⟩, ⟨134, false, (144029/200000)⟩, ⟨59, true, (135183/1000000)⟩, ⟨156, true, (337867/1000000)⟩, ⟨89, true, (511559/1000000)⟩, ⟨18, true, (320867/1000000)⟩, ⟨568, false, (457491/1000000)⟩, ⟨56, true, (81501/250000)⟩, ⟨67, true, (35001/250000)⟩, ⟨379, true, (32889/250000)⟩, ⟨268, true, (7469/62500)⟩, ⟨126, true, (137573/1000000)⟩, ⟨346, true, (77363/500000)⟩, ⟨356, true, (76403/500000)⟩, ⟨69, true, (21373/100000)⟩, ⟨36, true, (56489/500000)⟩, ⟨345, true, (25097/200000)⟩, ⟨358, true, (142073/1000000)⟩, ⟨489, true, (330893/1000000)⟩, ⟨149, true, (310359/1000000)⟩, ⟨237, true, (162373/500000)⟩, ⟨48, true, (338661/1000000)⟩, ⟨25, true, (208657/500000)⟩, ⟨137, true, (186941/500000)⟩, ⟨378, true, (149197/1000000)⟩, ⟨279, true, (38907/250000)⟩, ⟨78, true, (192067/500000)⟩, ⟨56, false, (21877/40000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 27, 31, 33, 39, 40, 43, 45, 46, 49, 50, 52, 53, 57, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [45, 55, 20, 21, 27, 58, 24], ⟨468, true, (76363/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [46, 56, 21, 22, 33, 31, 48], ⟨678, true, (139949/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [35, 52, 16, 69, 71, 21], ⟨357, true, (17999/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 53, 17, 70, 30, 57, 2], ⟨478, true, (4529/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [37, 54, 18, 71, 70, 4], ⟨578, true, (989/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [49, 5, 69, 18, 49], ⟨56, false, (273449/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 70, 20, 77, 32, 69], ⟨236, true, (127557/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [48, 55, 23, 24, 68, 32, 31], ⟨469, true, (89151/250000)⟩⟩]
def state83 : List Endpoint := [⟨469, true, (89151/250000)⟩, ⟨236, true, (127557/1000000)⟩, ⟨56, false, (273449/500000)⟩, ⟨578, true, (989/6250)⟩, ⟨478, true, (4529/31250)⟩, ⟨357, true, (17999/125000)⟩, ⟨678, true, (139949/1000000)⟩, ⟨468, true, (76363/500000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [49, 56, 24, 25, 39, 9, 55], ⟨679, true, (104501/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 18, 65, 28, 45, 15], ⟨456, false, (81831/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 12, 39, 7, 81, 38, 80], ⟨27, true, (115827/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [50, 58, 63, 7, 29, 46, 66], ⟨367, true, (52097/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [49, 59, 61, 7, 21, 60, 15], ⟨167, true, (4721/31250)⟩⟩, ⟨.polynomial 75, [37, 53], ⟨148, true, (229027/1000000)⟩⟩, ⟨.polynomial 53, [3, 81, 73], ⟨25, true, (208827/500000)⟩⟩, ⟨.polynomial 54, [83, 79, 14], ⟨48, true, (169363/500000)⟩⟩]
def state84 : List Endpoint := [⟨48, true, (169363/500000)⟩, ⟨25, true, (208827/500000)⟩, ⟨148, true, (229027/1000000)⟩, ⟨167, true, (4721/31250)⟩, ⟨367, true, (52097/500000)⟩, ⟨27, true, (115827/500000)⟩, ⟨456, false, (81831/200000)⟩, ⟨679, true, (104501/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 57, [9, 76, 35], ⟨235, true, (373363/1000000)⟩⟩, ⟨.polynomial 60, [14, 32, 66], ⟨359, true, (92137/250000)⟩⟩, ⟨.polynomial 62, [74, 73, 21], ⟨139, true, (194523/500000)⟩⟩, ⟨.polynomial 63, [72, 71, 20], ⟨149, true, (310393/1000000)⟩⟩, ⟨.polynomial 64, [16, 72, 67], ⟨489, true, (20683/62500)⟩⟩, ⟨.polynomial 65, [23, 71, 8], ⟨156, true, (42241/125000)⟩⟩, ⟨.polynomial 66, [72, 71, 13], ⟨569, true, (290501/1000000)⟩⟩, ⟨.polynomial 4, [89, 88, 31, 34, 66], ⟨15, true, (30781/250000)⟩⟩]
def state85 : List Endpoint := [⟨15, true, (30781/250000)⟩, ⟨569, true, (290501/1000000)⟩, ⟨156, true, (42241/125000)⟩, ⟨489, true, (20683/62500)⟩, ⟨149, true, (310393/1000000)⟩, ⟨139, true, (194523/500000)⟩, ⟨359, true, (92137/250000)⟩, ⟨235, true, (373363/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨15, true, (30781/250000)⟩, ⟨569, true, (290501/1000000)⟩, ⟨156, true, (42241/125000)⟩, ⟨489, true, (20683/62500)⟩, ⟨149, true, (310393/1000000)⟩, ⟨139, true, (194523/500000)⟩, ⟨359, true, (92137/250000)⟩, ⟨235, true, (373363/1000000)⟩, ⟨48, true, (169363/500000)⟩, ⟨25, true, (208827/500000)⟩, ⟨148, true, (229027/1000000)⟩, ⟨167, true, (4721/31250)⟩, ⟨367, true, (52097/500000)⟩, ⟨456, false, (81831/200000)⟩, ⟨469, true, (89151/250000)⟩, ⟨236, true, (127557/1000000)⟩, ⟨56, false, (273449/500000)⟩, ⟨357, true, (17999/125000)⟩, ⟨568, true, (236597/1000000)⟩, ⟨179, true, (124393/1000000)⟩, ⟨169, true, (101523/500000)⟩, ⟨78, false, (623671/1000000)⟩, ⟨135, false, (174903/200000)⟩, ⟨134, false, (144029/200000)⟩, ⟨89, true, (511559/1000000)⟩, ⟨568, false, (457491/1000000)⟩, ⟨56, true, (81501/250000)⟩, ⟨356, true, (76403/500000)⟩, ⟨345, true, (25097/200000)⟩, ⟨358, true, (142073/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨589, false, (43597060849/63001000000)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 21, 24, 25, 27, 28, 29, 31, 34, 36, 37, 43, 46, 47, 58, 59, 61, 62, 63, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 93, 95] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 6, [59, 29, 58, 54, 36], ⟨38, true, (103261/1000000)⟩⟩, ⟨.polynomial 7, [29, 31, 51, 50, 24], ⟨358, true, (71043/500000)⟩⟩, ⟨.polynomial 90, [2, 19, 59, 51, 40], ⟨157, true, (93863/1000000)⟩⟩, ⟨.polynomial 94, [61, 45, 60, 30, 19], ⟨357, true, (143999/1000000)⟩⟩, ⟨.polynomial 95, [30, 35, 59, 31, 29], ⟨36, true, (22613/200000)⟩⟩, ⟨.polynomial 16, [31, 45, 60, 7, 30], ⟨16, true, (26993/200000)⟩⟩, ⟨.polynomial 81, [59, 7, 57, 20, 19], ⟨269, true, (29417/200000)⟩⟩, ⟨.polynomial 68, [50, 2, 12, 33, 13, 1, 29], ⟨69, true, (213931/1000000)⟩⟩]
def state86 : List Endpoint := [⟨69, true, (213931/1000000)⟩, ⟨269, true, (29417/200000)⟩, ⟨16, true, (26993/200000)⟩, ⟨36, true, (22613/200000)⟩, ⟨357, true, (143999/1000000)⟩, ⟨157, true, (93863/1000000)⟩, ⟨358, true, (71043/500000)⟩, ⟨38, true, (103261/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 69, [50, 7, 20, 64, 4, 63, 29], ⟨356, true, (76407/500000)⟩⟩, ⟨.polynomial 71, [68, 11, 16, 3, 18, 57, 47], ⟨126, true, (68831/500000)⟩⟩, ⟨.polynomial 82, [69, 28, 17, 65, 19, 41, 48], ⟨268, true, (59777/500000)⟩⟩, ⟨.polynomial 84, [21, 58, 41, 25, 61, 31, 34], ⟨689, true, (102443/500000)⟩⟩, ⟨.polynomial 32, [61, 51, 42, 53, 10, 31, 45], ⟨379, true, (32891/250000)⟩⟩, ⟨.polynomial 33, [39, 52, 55, 37, 70, 1, 45], ⟨67, true, (2189/15625)⟩⟩, ⟨.polynomial 38, [8, 69, 54], ⟨18, true, (64193/200000)⟩⟩, ⟨.polynomial 40, [30, 66, 6], ⟨235, true, (373371/1000000)⟩⟩]
def state87 : List Endpoint := [⟨235, true, (373371/1000000)⟩, ⟨18, true, (64193/200000)⟩, ⟨67, true, (2189/15625)⟩, ⟨379, true, (32891/250000)⟩, ⟨689, true, (102443/500000)⟩, ⟨268, true, (59777/500000)⟩, ⟨126, true, (68831/500000)⟩, ⟨356, true, (76407/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨235, true, (373371/1000000)⟩, ⟨18, true, (64193/200000)⟩, ⟨67, true, (2189/15625)⟩, ⟨379, true, (32891/250000)⟩, ⟨689, true, (102443/500000)⟩, ⟨268, true, (59777/500000)⟩, ⟨126, true, (68831/500000)⟩, ⟨69, true, (213931/1000000)⟩, ⟨269, true, (29417/200000)⟩, ⟨36, true, (22613/200000)⟩, ⟨357, true, (143999/1000000)⟩, ⟨157, true, (93863/1000000)⟩, ⟨569, true, (290501/1000000)⟩, ⟨489, true, (20683/62500)⟩, ⟨149, true, (310393/1000000)⟩, ⟨48, true, (169363/500000)⟩, ⟨167, true, (4721/31250)⟩, ⟨56, false, (273449/500000)⟩, ⟨489, false, (43861988337/63001000000)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 17, 19, 20, 24, 27, 32, 50, 51, 53, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 68, 72, 73] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 89, [5, 8, 4], ⟨289, true, (18861/40000)⟩⟩, ⟨.polynomial 45, [11, 4, 24], ⟨359, true, (368563/1000000)⟩⟩, ⟨.polynomial 93, [13, 26, 18], ⟨156, true, (67587/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [23, 31, 10, 12, 18, 33, 16], ⟨468, true, (152763/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [21, 28, 6, 38, 19, 31, 0], ⟨478, true, (36237/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [24, 27, 10, 11, 37, 19, 18], ⟨469, true, (356637/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [24, 27, 31, 1, 38, 5], ⟨279, true, (155691/1000000)⟩⟩]
def state88 : List Endpoint := [⟨279, true, (155691/1000000)⟩, ⟨469, true, (356637/1000000)⟩, ⟨478, true, (36237/250000)⟩, ⟨468, true, (152763/1000000)⟩, ⟨156, true, (67587/200000)⟩, ⟨359, true, (368563/1000000)⟩, ⟨289, true, (18861/40000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-64193/200000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-373371/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-368563/1000000),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-310393/1000000),[])]
def factor5 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-290501/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-67587/200000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-155691/1000000),[])]
def factor8 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-356637/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (64193/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((64193/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (373371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((373371/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (368563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((368563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (310393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((310393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (290501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((290501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (67587/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((67587/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (155691/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((155691/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (356637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((356637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(55553/100000)), ((31/251),(125781/250000)), ((124219/250000),(220/251)), ((23343/55000),(220/251)), ((232953/500000),(220/251)), ((44447/100000),(220/251)), ((290637/1000000),(35161/50000)), ((43301/200000),(14239/25000)), ((53079/200000),(365241/500000)), ((261411/500000),(220/251)), ((709459/1000000),1), ((31/251),(128801/250000)), ((31/251),(505719/1000000)), ((372361/500000),1)]

def box0 : Box := [((31/251),(55553/100000)), ((31/251),(125781/250000)), ((124219/250000),(220/251)), ((23343/55000),(220/251)), ((232953/500000),(220/251)), ((44447/100000),(220/251)), ((289181/1000000),(353199/500000)), ((43301/200000),(614203/1000000)), ((108659/500000),(730983/1000000)), ((104177/200000),(220/251)), ((706723/1000000),1), ((31/251),(520941/1000000)), ((31/251),(126983/250000)), ((372339/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(55553/100000)⟩, ⟨0,5,true,(44447/100000)⟩, ⟨1,1,false,(125781/250000)⟩, ⟨1,2,true,(124219/250000)⟩, ⟨2,12,false,(126983/250000)⟩, ⟨3,4,true,(232953/500000)⟩, ⟨4,13,true,(372339/500000)⟩, ⟨5,7,false,(614203/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(55553/100000)), ((31/251),(125781/250000)), ((124219/250000),(220/251)), ((23343/55000),(220/251)), ((232953/500000),(220/251)), ((44447/100000),(220/251)), ((290637/1000000),(35161/50000)), ((43301/200000),(14239/25000)), ((265381/1000000),(730983/1000000)), ((130703/250000),(220/251)), ((709459/1000000),1), ((31/251),(520941/1000000)), ((31/251),(505719/1000000)), ((372339/500000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(505719/1000000)⟩, ⟨6,7,false,(590479/1000000)⟩, ⟨7,8,true,(265381/1000000)⟩, ⟨8,9,true,(130703/250000)⟩, ⟨9,6,true,(290637/1000000)⟩, ⟨10,6,false,(35161/50000)⟩, ⟨11,7,false,(14239/25000)⟩, ⟨12,10,true,(709459/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨12,11,false,(128801/250000)⟩, ⟨4,13,true,(372361/500000)⟩, ⟨13,8,false,(365241/500000)⟩, ⟨7,8,true,(53079/200000)⟩, ⟨8,9,true,(261411/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state88, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  exact coordinate_bounds p hbox hs hstate88


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (3,7,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-596207919437/5020000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5651218988613/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2200568123/100000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((11617463/157502500))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((970299786669/12550000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1715467284741/31375000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((4629636831/500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((201779961071/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (3,7,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (13078701961/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (26277892707/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (765190542717/1255000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5272257893/6300100000)⟩, ⟨28, false, (34546981/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (10715057/25100000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119454898483/275000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,8,9) false (21783159059/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21783159059/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (5272257893/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((5272257893/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43840699521/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43840699521/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (622237643983/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((622237643983/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (14384943/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((14384943/25100000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (13078701961/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((13078701961/15750250000))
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
    cap_seed hs (2,1,8) false (13102200581/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((13102200581/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (26277892707/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((26277892707/31500500000))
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
    cap_seed hs (0,5,6) false (765190542717/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((765190542717/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (52334999539/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52334999539/63001000000))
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
    cap_seed hs (0,3,4) true (5272257893/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5272257893/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (34546981/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((34546981/62750000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (10715057/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-10715057/25100000))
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
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (119454898483/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-119454898483/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 3 5 1 8
def clause : Clause := [[(-1,[135, 489]), (1,[158, 349]), (-1,[138, 459]), (-1,[358, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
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
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (3,8,4,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def terms : SignedPoly := earSupportTerms (4,8,0,1,9) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.2
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 4 8 0 1 9 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 85, 78], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [96, 87, 94, 92, 29], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [97, 85, 96, 92, 27], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [94, 81, 93, 88, 24], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [87, 84, 86, 85, 23], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [79, 72, 78, 73, 17], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [101, 62, 97, 80, 24], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [67, 59, 65, 64, 18], ⟨358, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨234, true, (103239/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨568, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 48, 75, 66, 18], ⟨248, true, (112413/1000000)⟩⟩, ⟨.polynomial 9, [68, 49, 67, 51, 19], ⟨148, true, (174679/1000000)⟩⟩, ⟨.polynomial 10, [101, 75, 94, 87, 38], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 11, [95, 75, 94, 76, 39], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [7, 45, 95, 49, 15], ⟨59, true, (111543/1000000)⟩⟩, ⟨.polynomial 13, [11, 50, 93, 70, 20], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 14, [95, 56, 94, 4, 14], ⟨14, true, (34089/250000)⟩⟩, ⟨.polynomial 15, [100, 47, 93, 54, 14], ⟨16, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (102863/1000000)⟩, ⟨14, true, (34089/250000)⟩, ⟨15, true, (21567/200000)⟩, ⟨59, true, (111543/1000000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (174679/1000000)⟩, ⟨248, true, (112413/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [83, 46, 77, 57, 20], ⟨279, true, (32509/250000)⟩⟩, ⟨.polynomial 17, [88, 101, 60, 111, 86, 3, 40], ⟨127, true, (69877/500000)⟩⟩, ⟨.polynomial 18, [55, 11, 69, 101, 73, 99, 27], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 19, [54, 12, 67, 102, 74, 97, 38], ⟨356, true, (134179/1000000)⟩⟩, ⟨.polynomial 20, [50, 92, 60, 85, 61, 84, 34], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 21, [106, 72, 56, 19, 8, 75, 30], ⟨69, true, (134409/1000000)⟩⟩, ⟨.polynomial 22, [13, 70, 62, 98, 89, 71, 34], ⟨346, true, (115167/1000000)⟩⟩, ⟨.polynomial 23, [117, 66, 88, 8, 107, 94, 29], ⟨27, true, (13789/100000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (13789/100000)⟩, ⟨346, true, (115167/1000000)⟩, ⟨69, true, (134409/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨356, true, (134179/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨127, true, (69877/500000)⟩, ⟨279, true, (32509/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 3, 105, 70, 107, 67, 27], ⟨47, true, (2429/20000)⟩⟩, ⟨.polynomial 25, [82, 65, 77, 69, 17, 67, 35], ⟨158, true, (151187/500000)⟩⟩, ⟨.polynomial 26, [115, 58, 71, 10, 113, 65, 47], ⟨146, true, (64663/500000)⟩⟩, ⟨.polynomial 27, [7, 107, 112, 78, 23, 64, 52], ⟨169, true, (57/500)⟩⟩, ⟨.polynomial 28, [20, 107, 111, 78, 21, 64, 53], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 29, [3, 77, 81, 64, 21, 1, 38], ⟨689, true, (135583/1000000)⟩⟩, ⟨.polynomial 30, [87, 60, 82, 64, 22, 61, 33], ⟨379, true, (60341/500000)⟩⟩, ⟨.polynomial 31, [116, 61, 67, 12, 115, 1, 32], ⟨67, true, (19759/200000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (19759/200000)⟩, ⟨379, true, (60341/500000)⟩, ⟨689, true, (135583/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩, ⟨146, true, (64663/500000)⟩, ⟨158, true, (151187/500000)⟩, ⟨47, true, (2429/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (19759/200000)⟩, ⟨379, true, (60341/500000)⟩, ⟨689, true, (135583/1000000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (57/500)⟩, ⟨146, true, (64663/500000)⟩, ⟨47, true, (2429/20000)⟩, ⟨27, true, (13789/100000)⟩, ⟨346, true, (115167/1000000)⟩, ⟨69, true, (134409/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨356, true, (134179/1000000)⟩, ⟨127, true, (69877/500000)⟩, ⟨279, true, (32509/250000)⟩, ⟨16, true, (102863/1000000)⟩, ⟨14, true, (34089/250000)⟩, ⟨15, true, (21567/200000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨258, false, (26277892707/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (765190542717/1255000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (5272257893/6300100000)⟩, ⟨28, false, (34546981/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (119454898483/275000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 24, 25, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 84, 85, 86, 89, 90, 92, 94, 95, 97, 98, 99, 102, 103, 106, 107, 108, 110, 112, 115, 116, 119, 120, 123, 124, 125, 127] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [7, 84, 73], ⟨25, true, (32389/100000)⟩⟩, ⟨.polynomial 33, [7, 85, 63], ⟨45, true, (6149/20000)⟩⟩, ⟨.polynomial 34, [86, 2, 55], ⟨56, true, (56959/200000)⟩⟩, ⟨.polynomial 35, [87, 43, 20], ⟨78, false, (10193/15625)⟩⟩, ⟨.polynomial 36, [18, 85, 54], ⟨18, true, (288863/1000000)⟩⟩, ⟨.polynomial 37, [5, 86, 8], ⟨78, true, (287729/1000000)⟩⟩, ⟨.polynomial 38, [86, 80, 17], ⟨235, true, (320179/1000000)⟩⟩, ⟨.polynomial 39, [80, 19, 62], ⟨125, true, (162877/500000)⟩⟩]
def state4 : List Endpoint := [⟨125, true, (162877/500000)⟩, ⟨235, true, (320179/1000000)⟩, ⟨78, true, (287729/1000000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨78, false, (10193/15625)⟩, ⟨56, true, (56959/200000)⟩, ⟨45, true, (6149/20000)⟩, ⟨25, true, (32389/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 21, 59], ⟨259, true, (79009/250000)⟩⟩, ⟨.polynomial 41, [40, 27, 64], ⟨137, false, (10193/15625)⟩⟩, ⟨.polynomial 42, [28, 11, 61], ⟨359, true, (13793/40000)⟩⟩, ⟨.polynomial 43, [78, 75, 15], ⟨139, true, (3/10)⟩⟩, ⟨.polynomial 44, [22, 69, 61], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 45, [30, 64, 62], ⟨589, true, (317143/1000000)⟩⟩, ⟨.polynomial 46, [66, 55], ⟨59, true, (56357/500000)⟩⟩, ⟨.polynomial 47, [10, 11], ⟨17, true, (104659/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (104659/1000000)⟩, ⟨59, true, (56357/500000)⟩, ⟨589, true, (317143/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (3/10)⟩, ⟨359, true, (13793/40000)⟩, ⟨137, false, (10193/15625)⟩, ⟨259, true, (79009/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [81, 6], ⟨378, true, (20217/200000)⟩⟩, ⟨.polynomial 49, [80], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 50, [86], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [67, 95, 105, 107, 66, 61], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [67, 93, 104, 27, 110, 64], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 94, 105, 28, 43, 61], ⟨78, false, (626307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [69, 95, 106, 29, 70, 58], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,8, true⟩, [70, 96, 107, 30, 69, 57], ⟨278, false, (341769/500000)⟩⟩]
def state6 : List Endpoint := [⟨278, false, (341769/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨378, true, (20217/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 97, 108, 31, 111, 17], ⟨357, true, (136693/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [70, 33, 111, 46, 9, 91, 84], ⟨167, true, (57637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 37, 23, 47, 108, 14, 80], ⟨169, true, (160259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 91, 36, 48, 112, 96, 14], ⟨468, true, (34557/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [71, 92, 37, 49, 111, 47, 14], ⟨568, true, (203377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [72, 93, 38, 50, 23, 12, 78], ⟨678, true, (29027/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [72, 92, 114, 36, 112, 88, 84], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [11, 84, 31, 115, 116, 92, 3], ⟨478, true, (6451/50000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (6451/50000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨678, true, (29027/250000)⟩, ⟨568, true, (203377/1000000)⟩, ⟨468, true, (34557/250000)⟩, ⟨169, true, (160259/1000000)⟩, ⟨167, true, (57637/500000)⟩, ⟨357, true, (136693/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [12, 85, 32, 116, 115, 3], ⟨578, true, (8737/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [73, 4, 114, 30, 73], ⟨56, false, (290059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [74, 5, 115, 31, 50, 29], ⟨16, true, (1053/10000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [74, 85, 116, 0, 33, 98, 96], ⟨456, true, (71229/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 6, 117, 36, 126, 115, 114], ⟨236, true, (120619/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [73, 1, 111, 113, 114, 29], ⟨126, true, (102453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 2, 112, 114, 113, 29], ⟨269, true, (27227/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 44, 1, 115, 117, 108, 104], ⟨368, true, (22547/200000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (22547/200000)⟩, ⟨269, true, (27227/200000)⟩, ⟨126, true, (102453/1000000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨456, true, (71229/500000)⟩, ⟨16, true, (1053/10000)⟩, ⟨56, false, (290059/500000)⟩, ⟨578, true, (8737/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨368, true, (22547/200000)⟩, ⟨269, true, (27227/200000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨56, false, (290059/500000)⟩, ⟨578, true, (8737/62500)⟩, ⟨478, true, (6451/50000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (203377/1000000)⟩, ⟨468, true, (34557/250000)⟩, ⟨169, true, (160259/1000000)⟩, ⟨167, true, (57637/500000)⟩, ⟨357, true, (136693/1000000)⟩, ⟨278, false, (341769/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨78, false, (626307/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (56357/500000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (3/10)⟩, ⟨359, true, (13793/40000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨56, true, (56959/200000)⟩, ⟨45, true, (6149/20000)⟩, ⟨25, true, (32389/100000)⟩, ⟨379, true, (60341/500000)⟩, ⟨689, true, (135583/1000000)⟩, ⟨14, true, (34089/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨569, false, (29616111/50200000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 27, 28, 29, 35, 37, 38, 39, 41, 42, 55, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 82, 83, 84, 87, 89, 90, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [40, 27, 1, 71, 85, 22, 79], ⟨16, true, (6171/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [40, 57, 67, 12, 87, 26, 86], ⟨27, true, (33299/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [40, 54, 2, 69, 28, 8, 53], ⟨679, true, (50413/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [40, 12, 67, 70, 71, 24], ⟨356, true, (28003/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [41, 13, 68, 71, 43, 59], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 61, 64, 67, 88, 28, 4], ⟨67, true, (129059/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [42, 62, 65, 68, 88, 86, 28], ⟨78, true, (43493/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [41, 58, 65, 12, 35, 29, 86], ⟨17, true, (12497/100000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (12497/100000)⟩, ⟨78, true, (43493/125000)⟩, ⟨67, true, (129059/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨356, true, (28003/200000)⟩, ⟨679, true, (50413/500000)⟩, ⟨27, true, (33299/200000)⟩, ⟨16, true, (6171/50000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 18, 62, 64, 37, 73, 8], ⟨378, true, (2147/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [41, 6, 62, 63, 70, 17, 28], ⟨478, true, (26217/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [41, 61, 63, 14, 78, 75, 30], ⟨137, true, (339057/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [42, 62, 64, 15, 7, 11, 75], ⟨367, true, (12747/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [43, 63, 65, 16, 69, 64, 21], ⟨167, true, (131611/1000000)⟩⟩, ⟨.polynomial 51, [11, 94, 86], ⟨25, true, (70499/200000)⟩⟩, ⟨.polynomial 52, [97, 92, 22], ⟨48, true, (81057/250000)⟩⟩, ⟨.polynomial 53, [96, 9, 69], ⟨56, true, (315059/1000000)⟩⟩]
def state10 : List Endpoint := [⟨56, true, (315059/1000000)⟩, ⟨48, true, (81057/250000)⟩, ⟨25, true, (70499/200000)⟩, ⟨167, true, (131611/1000000)⟩, ⟨367, true, (12747/125000)⟩, ⟨137, true, (339057/1000000)⟩, ⟨478, true, (26217/200000)⟩, ⟨378, true, (2147/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 0, [62, 0, 94], ⟨568, false, (117109/250000)⟩⟩, ⟨.polynomial 54, [16, 95, 69], ⟨18, true, (15471/50000)⟩⟩, ⟨.polynomial 55, [20, 92, 14], ⟨235, true, (176817/500000)⟩⟩, ⟨.polynomial 56, [21, 91, 7], ⟨237, true, (63119/200000)⟩⟩, ⟨.polynomial 57, [94, 91, 27], ⟨258, true, (389377/1000000)⟩⟩, ⟨.polynomial 58, [32, 47, 74], ⟨359, true, (2803/8000)⟩⟩, ⟨.polynomial 59, [89, 22, 74], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 60, [90, 87, 32], ⟨139, true, (346259/1000000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (346259/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (2803/8000)⟩, ⟨258, true, (389377/1000000)⟩, ⟨237, true, (63119/200000)⟩, ⟨235, true, (176817/500000)⟩, ⟨18, true, (15471/50000)⟩, ⟨568, false, (117109/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [83, 82, 30], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 62, [15, 83, 76], ⟨489, true, (63417/200000)⟩⟩, ⟨.polynomial 63, [82, 80, 13], ⟨156, true, (317611/1000000)⟩⟩, ⟨.polynomial 64, [81, 80, 24], ⟨569, true, (143413/500000)⟩⟩, ⟨.polynomial 2, [114, 108, 14, 58, 77], ⟨28, true, (56363/500000)⟩⟩, ⟨.polynomial 3, [113, 107, 59, 13, 75], ⟨36, true, (4343/40000)⟩⟩, ⟨.polynomial 4, [110, 109, 48, 12, 74], ⟨15, true, (56713/500000)⟩⟩, ⟨.polynomial 6, [117, 60, 115, 108, 74], ⟨38, true, (6229/62500)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (6229/62500)⟩, ⟨15, true, (56713/500000)⟩, ⟨36, true, (4343/40000)⟩, ⟨28, true, (56363/500000)⟩, ⟨569, true, (143413/500000)⟩, ⟨156, true, (317611/1000000)⟩, ⟨489, true, (63417/200000)⟩, ⟨149, true, (304069/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [102, 9, 101, 100, 49], ⟨358, true, (14069/100000)⟩⟩, ⟨.polynomial 10, [117, 106, 114, 14, 83], ⟨357, true, (70601/500000)⟩⟩, ⟨.polynomial 11, [115, 13, 114, 107, 84], ⟨578, true, (7301/50000)⟩⟩, ⟨.polynomial 65, [103, 96, 2, 98, 68], ⟨345, true, (124029/1000000)⟩⟩, ⟨.polynomial 15, [20, 88, 114, 9, 19], ⟨16, true, (25121/200000)⟩⟩, ⟨.polynomial 66, [92, 7, 13, 21, 15, 0, 76], ⟨69, true, (93097/500000)⟩⟩, ⟨.polynomial 67, [92, 6, 26, 118, 4, 116, 52], ⟨356, true, (148763/1000000)⟩⟩, ⟨.polynomial 68, [100, 41, 6, 115, 108, 113, 55], ⟨268, true, (53841/500000)⟩⟩]
def state13 : List Endpoint := [⟨268, true, (53841/500000)⟩, ⟨356, true, (148763/1000000)⟩, ⟨69, true, (93097/500000)⟩, ⟨16, true, (25121/200000)⟩, ⟨345, true, (124029/1000000)⟩, ⟨578, true, (7301/50000)⟩, ⟨357, true, (70601/500000)⟩, ⟨358, true, (14069/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨268, true, (53841/500000)⟩, ⟨356, true, (148763/1000000)⟩, ⟨69, true, (93097/500000)⟩, ⟨16, true, (25121/200000)⟩, ⟨345, true, (124029/1000000)⟩, ⟨578, true, (7301/50000)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨15, true, (56713/500000)⟩, ⟨36, true, (4343/40000)⟩, ⟨28, true, (56363/500000)⟩, ⟨569, true, (143413/500000)⟩, ⟨156, true, (317611/1000000)⟩, ⟨489, true, (63417/200000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (346259/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨237, true, (63119/200000)⟩, ⟨235, true, (176817/500000)⟩, ⟨18, true, (15471/50000)⟩, ⟨56, true, (315059/1000000)⟩, ⟨48, true, (81057/250000)⟩, ⟨25, true, (70499/200000)⟩, ⟨167, true, (131611/1000000)⟩, ⟨367, true, (12747/125000)⟩, ⟨137, true, (339057/1000000)⟩, ⟨478, true, (26217/200000)⟩, ⟨378, true, (2147/15625)⟩, ⟨17, true, (12497/100000)⟩, ⟨78, true, (43493/125000)⟩, ⟨67, true, (129059/1000000)⟩, ⟨27, true, (33299/200000)⟩, ⟨236, true, (120619/1000000)⟩, ⟨56, false, (290059/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨568, true, (203377/1000000)⟩, ⟨278, false, (341769/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨45, true, (6149/20000)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 42, 43, 46, 47, 52, 53, 55, 56, 57, 64, 71, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 24, [8, 26, 19, 69, 83, 66, 43], ⟨47, true, (129277/1000000)⟩⟩, ⟨.polynomial 69, [89, 13, 19, 4, 23, 73, 58], ⟨126, true, (60889/500000)⟩⟩, ⟨.polynomial 26, [43, 62, 70, 5, 23, 14, 56], ⟨146, true, (81719/500000)⟩⟩, ⟨.polynomial 70, [11, 62, 22, 64, 86, 37, 46], ⟨79, true, (28981/200000)⟩⟩, ⟨.polynomial 30, [77, 63, 20, 65, 10, 38, 47], ⟨379, true, (32543/250000)⟩⟩, ⟨.polynomial 33, [4, 89, 74], ⟨45, true, (315277/1000000)⟩⟩, ⟨.polynomial 36, [9, 87, 66], ⟨18, true, (62321/200000)⟩⟩, ⟨.polynomial 38, [39, 84, 8], ⟨235, true, (181191/500000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (181191/500000)⟩, ⟨18, true, (62321/200000)⟩, ⟨45, true, (315277/1000000)⟩, ⟨379, true, (32543/250000)⟩, ⟨79, true, (28981/200000)⟩, ⟨146, true, (81719/500000)⟩, ⟨126, true, (60889/500000)⟩, ⟨47, true, (129277/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [85, 8, 43], ⟨258, true, (404059/1000000)⟩⟩, ⟨.polynomial 45, [14, 70, 68], ⟨589, true, (16601/50000)⟩⟩, ⟨.polynomial 46, [21, 43], ⟨59, true, (62087/500000)⟩⟩, ⟨.polynomial 72, [28, 48], ⟨234, true, (6571/50000)⟩⟩, ⟨.polynomial 50, [16], ⟨135, false, (875971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [71, 89, 97, 44, 23, 67], ⟨78, false, (625029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 90, 98, 45, 100, 6], ⟨357, true, (142381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 91, 99, 46, 98, 6], ⟨578, true, (147999/1000000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (147999/1000000)⟩, ⟨357, true, (142381/1000000)⟩, ⟨78, false, (625029/1000000)⟩, ⟨135, false, (875971/1000000)⟩, ⟨234, true, (6571/50000)⟩, ⟨59, true, (62087/500000)⟩, ⟨589, true, (16601/50000)⟩, ⟨258, true, (404059/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 17, 36, 25, 98, 31, 79], ⟨169, true, (92017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [55, 41, 47, 26, 100, 23, 1], ⟨568, true, (115923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 89, 20, 27, 39, 92, 31], ⟨468, true, (5927/40000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 90, 21, 28, 48, 46, 78], ⟨678, true, (26299/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [75, 89, 104, 19, 102, 34, 83], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 83, 51, 105, 42, 89, 2], ⟨478, true, (138913/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [55, 84, 52, 106, 105, 4], ⟨578, true, (18553/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [77, 5, 104, 43, 77], ⟨56, false, (551649/1000000)⟩⟩]
def state16 : List Endpoint := [⟨56, false, (551649/1000000)⟩, ⟨578, true, (18553/125000)⟩, ⟨478, true, (138913/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨678, true, (26299/200000)⟩, ⟨468, true, (5927/40000)⟩, ⟨568, true, (115923/500000)⟩, ⟨169, true, (92017/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [78, 6, 105, 44, 76, 14], ⟨689, false, (433207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [78, 85, 106, 28, 19, 95, 93], ⟨456, true, (5737/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [79, 86, 107, 29, 22, 5, 85], ⟨679, true, (25731/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 7, 108, 57, 115, 44, 107], ⟨236, true, (3153/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [78, 25, 26, 107, 108, 102, 44], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [78, 89, 29, 27, 107, 43, 42], ⟨469, true, (349567/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [66, 10, 30, 105, 117, 58, 23], ⟨16, true, (127779/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 43, 103, 32, 70, 77], ⟨456, false, (415413/1000000)⟩⟩]
def state17 : List Endpoint := [⟨456, false, (415413/1000000)⟩, ⟨16, true, (127779/1000000)⟩, ⟨469, true, (349567/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (3153/25000)⟩, ⟨679, true, (25731/250000)⟩, ⟨456, true, (5737/40000)⟩, ⟨689, false, (433207/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨456, false, (415413/1000000)⟩, ⟨16, true, (127779/1000000)⟩, ⟨469, true, (349567/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨236, true, (3153/25000)⟩, ⟨679, true, (25731/250000)⟩, ⟨456, true, (5737/40000)⟩, ⟨689, false, (433207/1000000)⟩, ⟨56, false, (551649/1000000)⟩, ⟨578, true, (18553/125000)⟩, ⟨478, true, (138913/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨468, true, (5927/40000)⟩, ⟨568, true, (115923/500000)⟩, ⟨169, true, (92017/500000)⟩, ⟨357, true, (142381/1000000)⟩, ⟨78, false, (625029/1000000)⟩, ⟨135, false, (875971/1000000)⟩, ⟨234, true, (6571/50000)⟩, ⟨59, true, (62087/500000)⟩, ⟨18, true, (62321/200000)⟩, ⟨45, true, (315277/1000000)⟩, ⟨379, true, (32543/250000)⟩, ⟨356, true, (148763/1000000)⟩, ⟨345, true, (124029/1000000)⟩, ⟨358, true, (14069/100000)⟩, ⟨38, true, (6229/62500)⟩, ⟨156, true, (317611/1000000)⟩, ⟨489, true, (63417/200000)⟩, ⟨139, true, (346259/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨56, true, (315059/1000000)⟩, ⟨48, true, (81057/250000)⟩, ⟨25, true, (70499/200000)⟩, ⟨167, true, (131611/1000000)⟩, ⟨137, true, (339057/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 25, 26, 27, 33, 36, 38, 39, 44, 45, 47, 48, 52, 53, 54, 55, 57, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 60, 35, 15, 83, 33, 82], ⟨27, true, (193441/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [45, 15, 67, 68, 18, 60], ⟨156, false, (125461/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 62, 64, 67, 82, 33, 3], ⟨67, true, (67339/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [46, 63, 65, 68, 35, 81, 23], ⟨78, true, (187853/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 38, 62, 64, 29, 34, 7], ⟨378, true, (147519/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 60, 62, 14, 73, 35, 34], ⟨137, true, (362093/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [45, 61, 63, 15, 29, 9, 72], ⟨367, true, (20687/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [46, 62, 64, 16, 34, 63, 21], ⟨167, true, (71373/500000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (71373/500000)⟩, ⟨367, true, (20687/200000)⟩, ⟨137, true, (362093/1000000)⟩, ⟨378, true, (147519/1000000)⟩, ⟨78, true, (187853/500000)⟩, ⟨67, true, (67339/500000)⟩, ⟨156, false, (125461/200000)⟩, ⟨27, true, (193441/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 73, [36, 50], ⟨148, true, (220109/1000000)⟩⟩, ⟨.polynomial 51, [8, 88, 80], ⟨25, true, (379441/1000000)⟩⟩, ⟨.polynomial 52, [90, 86, 22], ⟨48, true, (13367/40000)⟩⟩, ⟨.polynomial 53, [90, 8, 69], ⟨56, true, (160339/500000)⟩⟩, ⟨.polynomial 0, [63, 0, 88], ⟨568, false, (462817/1000000)⟩⟩, ⟨.polynomial 54, [14, 89, 69], ⟨18, true, (313779/1000000)⟩⟩, ⟨.polynomial 55, [18, 86, 37], ⟨235, true, (367883/1000000)⟩⟩, ⟨.polynomial 56, [19, 85, 8], ⟨237, true, (64511/200000)⟩⟩]
def state19 : List Endpoint := [⟨237, true, (64511/200000)⟩, ⟨235, true, (367883/1000000)⟩, ⟨18, true, (313779/1000000)⟩, ⟨568, false, (462817/1000000)⟩, ⟨56, true, (160339/500000)⟩, ⟨48, true, (13367/40000)⟩, ⟨25, true, (379441/1000000)⟩, ⟨148, true, (220109/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 74, [90, 88, 22], ⟨245, true, (13177/40000)⟩⟩, ⟨.polynomial 58, [32, 39, 74], ⟨359, true, (365553/1000000)⟩⟩, ⟨.polynomial 59, [85, 21, 74], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 60, [86, 85, 33], ⟨139, true, (185017/500000)⟩⟩, ⟨.polynomial 61, [82, 81, 31], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 62, [31, 82, 76], ⟨489, true, (324913/1000000)⟩⟩, ⟨.polynomial 63, [82, 80, 14], ⟨156, true, (164373/500000)⟩⟩, ⟨.polynomial 64, [81, 80, 28], ⟨569, true, (72231/250000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (72231/250000)⟩, ⟨156, true, (164373/500000)⟩, ⟨489, true, (324913/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (185017/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (365553/1000000)⟩, ⟨245, true, (13177/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 75, [33, 81, 79], ⟨589, true, (41803/125000)⟩⟩, ⟨.polynomial 2, [108, 103, 15, 51, 78], ⟨28, true, (116781/1000000)⟩⟩, ⟨.polynomial 3, [107, 102, 52, 14, 77], ⟨36, true, (1101/10000)⟩⟩, ⟨.polynomial 4, [105, 104, 46, 13, 76], ⟨15, true, (11809/100000)⟩⟩, ⟨.polynomial 6, [111, 53, 109, 103, 76], ⟨38, true, (10309/100000)⟩⟩, ⟨.polynomial 7, [53, 10, 98, 97, 67], ⟨358, true, (141267/1000000)⟩⟩, ⟨.polynomial 76, [48, 94, 13, 99, 67], ⟨248, true, (7003/50000)⟩⟩, ⟨.polynomial 10, [112, 102, 110, 16, 85], ⟨357, true, (143123/1000000)⟩⟩]
def state21 : List Endpoint := [⟨357, true, (143123/1000000)⟩, ⟨248, true, (7003/50000)⟩, ⟨358, true, (141267/1000000)⟩, ⟨38, true, (10309/100000)⟩, ⟨15, true, (11809/100000)⟩, ⟨36, true, (1101/10000)⟩, ⟨28, true, (116781/1000000)⟩, ⟨589, true, (41803/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 77, [113, 96, 53, 2, 83], ⟨345, true, (2489/20000)⟩⟩, ⟨.polynomial 78, [112, 46, 111, 91, 41], ⟨578, true, (39021/250000)⟩⟩, ⟨.polynomial 15, [22, 90, 110, 11, 21], ⟨16, true, (130497/1000000)⟩⟩, ⟨.polynomial 79, [109, 11, 107, 37, 35], ⟨269, true, (142941/1000000)⟩⟩, ⟨.polynomial 66, [95, 9, 16, 24, 18, 1, 53], ⟨69, true, (20161/100000)⟩⟩, ⟨.polynomial 67, [95, 8, 30, 115, 5, 113, 53], ⟨356, true, (151483/1000000)⟩⟩, ⟨.polynomial 22, [7, 104, 16, 42, 111, 41, 83], ⟨346, true, (152533/1000000)⟩⟩, ⟨.polynomial 24, [11, 49, 25, 104, 117, 101, 79], ⟨47, true, (131597/1000000)⟩⟩]
def state22 : List Endpoint := [⟨47, true, (131597/1000000)⟩, ⟨346, true, (152533/1000000)⟩, ⟨356, true, (151483/1000000)⟩, ⟨69, true, (20161/100000)⟩, ⟨269, true, (142941/1000000)⟩, ⟨16, true, (130497/1000000)⟩, ⟨578, true, (39021/250000)⟩, ⟨345, true, (2489/20000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [123, 17, 25, 5, 30, 107, 93], ⟨126, true, (64957/500000)⟩⟩, ⟨.polynomial 26, [62, 97, 105, 6, 30, 18, 92], ⟨146, true, (172637/1000000)⟩⟩, ⟨.polynomial 80, [125, 55, 27, 118, 32, 45, 95], ⟨268, true, (1771/15625)⟩⟩, ⟨.polynomial 81, [112, 7, 12, 109, 118, 45, 50], ⟨234, true, (67899/500000)⟩⟩, ⟨.polynomial 82, [35, 110, 25, 46, 113, 58, 82], ⟨689, true, (98991/500000)⟩⟩, ⟨.polynomial 70, [17, 100, 31, 102, 123, 56, 85], ⟨79, true, (14871/100000)⟩⟩, ⟨.polynomial 30, [114, 101, 27, 103, 16, 57, 86], ⟨379, true, (131057/1000000)⟩⟩, ⟨.polynomial 83, [30, 2, 119, 25, 121, 22, 92], ⟨456, true, (9023/62500)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (9023/62500)⟩, ⟨379, true, (131057/1000000)⟩, ⟨79, true, (14871/100000)⟩, ⟨689, true, (98991/500000)⟩, ⟨234, true, (67899/500000)⟩, ⟨268, true, (1771/15625)⟩, ⟨146, true, (172637/1000000)⟩, ⟨126, true, (64957/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨456, true, (9023/62500)⟩, ⟨379, true, (131057/1000000)⟩, ⟨79, true, (14871/100000)⟩, ⟨689, true, (98991/500000)⟩, ⟨234, true, (67899/500000)⟩, ⟨268, true, (1771/15625)⟩, ⟨146, true, (172637/1000000)⟩, ⟨126, true, (64957/500000)⟩, ⟨47, true, (131597/1000000)⟩, ⟨346, true, (152533/1000000)⟩, ⟨356, true, (151483/1000000)⟩, ⟨69, true, (20161/100000)⟩, ⟨269, true, (142941/1000000)⟩, ⟨16, true, (130497/1000000)⟩, ⟨578, true, (39021/250000)⟩, ⟨345, true, (2489/20000)⟩, ⟨358, true, (141267/1000000)⟩, ⟨38, true, (10309/100000)⟩, ⟨36, true, (1101/10000)⟩, ⟨28, true, (116781/1000000)⟩, ⟨569, true, (72231/250000)⟩, ⟨156, true, (164373/500000)⟩, ⟨489, true, (324913/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (185017/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨237, true, (64511/200000)⟩, ⟨56, true, (160339/500000)⟩, ⟨48, true, (13367/40000)⟩, ⟨25, true, (379441/1000000)⟩, ⟨167, true, (71373/500000)⟩, ⟨367, true, (20687/200000)⟩, ⟨137, true, (362093/1000000)⟩, ⟨378, true, (147519/1000000)⟩, ⟨78, true, (187853/500000)⟩, ⟨67, true, (67339/500000)⟩, ⟨27, true, (193441/1000000)⟩, ⟨236, true, (3153/25000)⟩, ⟨56, false, (551649/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 32, 36, 37, 38, 40, 41, 42, 43, 44, 45, 47, 52, 56, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 84, [18, 35, 31], ⟨37, true, (348213/1000000)⟩⟩, ⟨.polynomial 33, [9, 83, 69], ⟨45, true, (317597/1000000)⟩⟩, ⟨.polynomial 36, [15, 81, 61], ⟨18, true, (316497/1000000)⟩⟩, ⟨.polynomial 85, [82, 14, 6], ⟨89, true, (30787/62500)⟩⟩, ⟨.polynomial 38, [41, 79, 14], ⟨235, true, (370603/1000000)⟩⟩, ⟨.polynomial 86, [82, 80, 5], ⟨245, true, (5162/15625)⟩⟩, ⟨.polynomial 87, [11, 18, 9], ⟨289, true, (454267/1000000)⟩⟩, ⟨.polynomial 45, [21, 67, 65], ⟨589, true, (85521/250000)⟩⟩]
def state24 : List Endpoint := [⟨589, true, (85521/250000)⟩, ⟨289, true, (454267/1000000)⟩, ⟨245, true, (5162/15625)⟩, ⟨235, true, (370603/1000000)⟩, ⟨89, true, (30787/62500)⟩, ⟨18, true, (316497/1000000)⟩, ⟨45, true, (317597/1000000)⟩, ⟨37, true, (348213/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [28, 46], ⟨59, true, (66561/500000)⟩⟩, ⟨.polynomial 50, [24], ⟨135, false, (17511/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [67, 84, 92, 46, 29, 64], ⟨78, false, (312241/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 85, 93, 47, 95, 6], ⟨357, true, (143489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 22, 39, 30, 92, 36, 74], ⟨169, true, (48589/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 1, 95, 12, 93, 37, 75], ⟨179, true, (61197/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [53, 45, 49, 32, 95, 30, 28], ⟨568, true, (234949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 84, 26, 33, 43, 87, 37], ⟨468, true, (150737/1000000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (150737/1000000)⟩, ⟨568, true, (234949/1000000)⟩, ⟨179, true, (61197/500000)⟩, ⟨169, true, (48589/250000)⟩, ⟨357, true, (143489/1000000)⟩, ⟨78, false, (312241/500000)⟩, ⟨135, false, (17511/20000)⟩, ⟨59, true, (66561/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [71, 85, 27, 34, 50, 49, 74], ⟨678, true, (137881/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [55, 78, 52, 99, 45, 84, 1], ⟨478, true, (4481/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [56, 79, 53, 100, 99, 3], ⟨578, true, (156607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [73, 4, 98, 46, 73], ⟨56, false, (274273/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [74, 5, 99, 47, 72, 12], ⟨689, false, (10663/25000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 7,9, false⟩, [74, 80, 100, 34, 23, 7, 79], ⟨679, true, (103511/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 101, 57, 108, 48, 100], ⟨236, true, (63593/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 29, 30, 100, 101, 95, 48], ⟨368, true, (115051/1000000)⟩⟩]
def state26 : List Endpoint := [⟨368, true, (115051/1000000)⟩, ⟨236, true, (63593/500000)⟩, ⟨679, true, (103511/1000000)⟩, ⟨689, false, (10663/25000)⟩, ⟨56, false, (274273/500000)⟩, ⟨578, true, (156607/1000000)⟩, ⟨478, true, (4481/31250)⟩, ⟨678, true, (137881/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [73, 83, 29, 31, 100, 47, 46], ⟨469, true, (35339/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [73, 28, 37, 30, 19, 92, 91], ⟨456, true, (18327/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 47, 96, 36, 66, 72], ⟨456, false, (20597/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 90, 59, 15, 113, 56, 112], ⟨27, true, (10573/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [75, 15, 97, 98, 18, 90], ⟨156, false, (313499/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [75, 92, 94, 97, 112, 56, 42], ⟨67, true, (13603/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [76, 93, 95, 98, 58, 111, 27], ⟨78, true, (23789/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [75, 89, 95, 13, 107, 24], ⟨279, true, (7673/50000)⟩⟩]
def state27 : List Endpoint := [⟨279, true, (7673/50000)⟩, ⟨78, true, (23789/62500)⟩, ⟨67, true, (13603/100000)⟩, ⟨156, false, (313499/500000)⟩, ⟨27, true, (10573/50000)⟩, ⟨456, false, (20597/50000)⟩, ⟨456, true, (18327/125000)⟩, ⟨469, true, (35339/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨279, true, (7673/50000)⟩, ⟨78, true, (23789/62500)⟩, ⟨67, true, (13603/100000)⟩, ⟨156, false, (313499/500000)⟩, ⟨27, true, (10573/50000)⟩, ⟨456, false, (20597/50000)⟩, ⟨456, true, (18327/125000)⟩, ⟨469, true, (35339/100000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨236, true, (63593/500000)⟩, ⟨679, true, (103511/1000000)⟩, ⟨689, false, (10663/25000)⟩, ⟨56, false, (274273/500000)⟩, ⟨578, true, (156607/1000000)⟩, ⟨478, true, (4481/31250)⟩, ⟨468, true, (150737/1000000)⟩, ⟨568, true, (234949/1000000)⟩, ⟨179, true, (61197/500000)⟩, ⟨169, true, (48589/250000)⟩, ⟨357, true, (143489/1000000)⟩, ⟨78, false, (312241/500000)⟩, ⟨135, false, (17511/20000)⟩, ⟨59, true, (66561/500000)⟩, ⟨89, true, (30787/62500)⟩, ⟨18, true, (316497/1000000)⟩, ⟨45, true, (317597/1000000)⟩, ⟨379, true, (131057/1000000)⟩, ⟨234, true, (67899/500000)⟩, ⟨346, true, (152533/1000000)⟩, ⟨356, true, (151483/1000000)⟩, ⟨345, true, (2489/20000)⟩, ⟨358, true, (141267/1000000)⟩, ⟨38, true, (10309/100000)⟩, ⟨156, true, (164373/500000)⟩, ⟨489, true, (324913/1000000)⟩, ⟨139, true, (185017/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨167, true, (71373/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 30, 33, 36, 41, 42, 47, 48, 49, 53, 54, 56, 57, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [43, 56, 62, 14, 28, 8, 67], ⟨367, true, (103903/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [4, 38, 60, 62, 32, 37, 9], ⟨378, true, (5943/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 58, 60, 15, 71, 38, 37], ⟨137, true, (184689/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [44, 59, 61, 16, 36, 60, 21], ⟨167, true, (73829/500000)⟩⟩, ⟨.polynomial 73, [38, 48], ⟨148, true, (225543/1000000)⟩⟩, ⟨.polynomial 51, [9, 85, 77], ⟨25, true, (19873/50000)⟩⟩, ⟨.polynomial 52, [87, 83, 21], ⟨48, true, (336737/1000000)⟩⟩, ⟨.polynomial 53, [87, 9, 66], ⟨56, true, (32203/100000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (32203/100000)⟩, ⟨48, true, (336737/1000000)⟩, ⟨25, true, (19873/50000)⟩, ⟨148, true, (225543/1000000)⟩, ⟨167, true, (73829/500000)⟩, ⟨137, true, (184689/500000)⟩, ⟨378, true, (5943/40000)⟩, ⟨367, true, (103903/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [60, 0, 85], ⟨568, false, (92293/200000)⟩⟩, ⟨.polynomial 55, [18, 82, 38], ⟨235, true, (371669/1000000)⟩⟩, ⟨.polynomial 56, [19, 81, 9], ⟨237, true, (324089/1000000)⟩⟩, ⟨.polynomial 74, [86, 84, 17], ⟨245, true, (41577/125000)⟩⟩, ⟨.polynomial 58, [31, 38, 70], ⟨359, true, (183773/500000)⟩⟩, ⟨.polynomial 59, [81, 21, 70], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 60, [82, 81, 32], ⟨139, true, (95089/250000)⟩⟩, ⟨.polynomial 61, [78, 77, 32], ⟨149, true, (154197/500000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (154197/500000)⟩, ⟨139, true, (95089/250000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨359, true, (183773/500000)⟩, ⟨245, true, (41577/125000)⟩, ⟨237, true, (324089/1000000)⟩, ⟨235, true, (371669/1000000)⟩, ⟨568, false, (92293/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [30, 78, 72], ⟨489, true, (20587/62500)⟩⟩, ⟨.polynomial 63, [78, 76, 13], ⟨156, true, (166829/500000)⟩⟩, ⟨.polynomial 64, [77, 76, 28], ⟨569, true, (289511/1000000)⟩⟩, ⟨.polynomial 75, [32, 77, 75], ⟨589, true, (342607/1000000)⟩⟩, ⟨.polynomial 2, [104, 99, 14, 52, 74], ⟨28, true, (1881/15625)⟩⟩, ⟨.polynomial 3, [103, 98, 53, 13, 73], ⟨36, true, (13939/125000)⟩⟩, ⟨.polynomial 4, [101, 100, 44, 46, 73], ⟨15, true, (60853/500000)⟩⟩, ⟨.polynomial 6, [107, 54, 105, 99, 73], ⟨38, true, (51581/500000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (51581/500000)⟩, ⟨15, true, (60853/500000)⟩, ⟨36, true, (13939/125000)⟩, ⟨28, true, (1881/15625)⟩, ⟨589, true, (342607/1000000)⟩, ⟨569, true, (289511/1000000)⟩, ⟨156, true, (166829/500000)⟩, ⟨489, true, (20587/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 7, [54, 10, 94, 93, 64], ⟨358, true, (3537/25000)⟩⟩, ⟨.polynomial 76, [52, 90, 13, 95, 64], ⟨248, true, (142361/1000000)⟩⟩, ⟨.polynomial 10, [108, 98, 106, 16, 81], ⟨357, true, (143633/1000000)⟩⟩, ⟨.polynomial 77, [109, 92, 52, 2, 79], ⟨345, true, (124901/1000000)⟩⟩, ⟨.polynomial 88, [5, 1, 108, 97, 82], ⟨157, true, (4679/50000)⟩⟩, ⟨.polynomial 78, [109, 45, 108, 88, 41], ⟨578, true, (157493/1000000)⟩⟩, ⟨.polynomial 15, [22, 87, 107, 12, 21], ⟨16, true, (66071/500000)⟩⟩, ⟨.polynomial 79, [106, 12, 104, 38, 36], ⟨269, true, (145141/1000000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (145141/1000000)⟩, ⟨16, true, (66071/500000)⟩, ⟨578, true, (157493/1000000)⟩, ⟨157, true, (4679/50000)⟩, ⟨345, true, (124901/1000000)⟩, ⟨357, true, (143633/1000000)⟩, ⟨248, true, (142361/1000000)⟩, ⟨358, true, (3537/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 66, [92, 10, 17, 24, 19, 1, 53], ⟨69, true, (51803/250000)⟩⟩, ⟨.polynomial 67, [92, 9, 32, 112, 6, 110, 53], ⟨356, true, (152223/1000000)⟩⟩, ⟨.polynomial 22, [8, 101, 17, 43, 108, 42, 81], ⟨346, true, (76999/500000)⟩⟩, ⟨.polynomial 24, [12, 49, 59, 101, 114, 98, 77], ⟨47, true, (133151/1000000)⟩⟩, ⟨.polynomial 69, [120, 18, 26, 5, 30, 104, 90], ⟨126, true, (16701/125000)⟩⟩, ⟨.polynomial 26, [62, 94, 102, 6, 30, 19, 89], ⟨146, true, (87953/500000)⟩⟩, ⟨.polynomial 80, [122, 54, 28, 115, 32, 46, 92], ⟨268, true, (14567/125000)⟩⟩, ⟨.polynomial 81, [109, 7, 13, 106, 115, 46, 50], ⟨234, true, (69871/500000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (69871/500000)⟩, ⟨268, true, (14567/125000)⟩, ⟨146, true, (87953/500000)⟩, ⟨126, true, (16701/125000)⟩, ⟨47, true, (133151/1000000)⟩, ⟨346, true, (76999/500000)⟩, ⟨356, true, (152223/1000000)⟩, ⟨69, true, (51803/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨234, true, (69871/500000)⟩, ⟨268, true, (14567/125000)⟩, ⟨146, true, (87953/500000)⟩, ⟨126, true, (16701/125000)⟩, ⟨47, true, (133151/1000000)⟩, ⟨346, true, (76999/500000)⟩, ⟨356, true, (152223/1000000)⟩, ⟨69, true, (51803/250000)⟩, ⟨269, true, (145141/1000000)⟩, ⟨16, true, (66071/500000)⟩, ⟨578, true, (157493/1000000)⟩, ⟨157, true, (4679/50000)⟩, ⟨345, true, (124901/1000000)⟩, ⟨358, true, (3537/25000)⟩, ⟨38, true, (51581/500000)⟩, ⟨15, true, (60853/500000)⟩, ⟨36, true, (13939/125000)⟩, ⟨28, true, (1881/15625)⟩, ⟨589, true, (342607/1000000)⟩, ⟨569, true, (289511/1000000)⟩, ⟨489, true, (20587/62500)⟩, ⟨149, true, (154197/500000)⟩, ⟨139, true, (95089/250000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨245, true, (41577/125000)⟩, ⟨237, true, (324089/1000000)⟩, ⟨56, true, (32203/100000)⟩, ⟨48, true, (336737/1000000)⟩, ⟨25, true, (19873/50000)⟩, ⟨148, true, (225543/1000000)⟩, ⟨167, true, (73829/500000)⟩, ⟨137, true, (184689/500000)⟩, ⟨378, true, (5943/40000)⟩, ⟨367, true, (103903/1000000)⟩, ⟨279, true, (7673/50000)⟩, ⟨78, true, (23789/62500)⟩, ⟨27, true, (10573/50000)⟩, ⟨469, true, (35339/100000)⟩, ⟨236, true, (63593/500000)⟩, ⟨56, false, (274273/500000)⟩, ⟨179, true, (61197/500000)⟩, ⟨169, true, (48589/250000)⟩, ⟨89, true, (30787/62500)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 47, 49, 52, 57, 58, 63, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 82, [29, 71, 23, 37, 74, 41, 45], ⟨689, true, (100859/500000)⟩⟩, ⟨.polynomial 30, [74, 62, 24, 64, 14, 41, 48], ⟨379, true, (16409/125000)⟩⟩, ⟨.polynomial 31, [28, 63, 66, 44, 86, 1, 48], ⟨67, true, (34171/250000)⟩⟩, ⟨.polynomial 83, [27, 2, 80, 23, 82, 21, 55], ⟨456, true, (147851/1000000)⟩⟩, ⟨.polynomial 84, [20, 1, 37], ⟨37, true, (352099/1000000)⟩⟩, ⟨.polynomial 33, [9, 89, 75], ⟨45, true, (319151/1000000)⟩⟩, ⟨.polynomial 34, [90, 3, 70], ⟨56, true, (80671/250000)⟩⟩, ⟨.polynomial 89, [0, 64, 88], ⟨568, false, (460811/1000000)⟩⟩]
def state33 : List Endpoint := [⟨568, false, (460811/1000000)⟩, ⟨56, true, (80671/250000)⟩, ⟨45, true, (319151/1000000)⟩, ⟨37, true, (352099/1000000)⟩, ⟨456, true, (147851/1000000)⟩, ⟨67, true, (34171/250000)⟩, ⟨379, true, (16409/125000)⟩, ⟨689, true, (100859/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 36, [17, 89, 70], ⟨18, true, (159071/500000)⟩⟩, ⟨.polynomial 85, [90, 16, 8], ⟨89, true, (50193/100000)⟩⟩, ⟨.polynomial 38, [48, 87, 16], ⟨235, true, (372409/1000000)⟩⟩, ⟨.polynomial 86, [90, 88, 7], ⟨245, true, (333851/1000000)⟩⟩, ⟨.polynomial 87, [13, 20, 11], ⟨289, true, (92679/200000)⟩⟩, ⟨.polynomial 90, [83, 80, 24], ⟨145, true, (13979/50000)⟩⟩, ⟨.polynomial 91, [25, 78, 44], ⟨156, true, (167119/500000)⟩⟩, ⟨.polynomial 45, [25, 78, 76], ⟨589, true, (343493/1000000)⟩⟩]
def state34 : List Endpoint := [⟨589, true, (343493/1000000)⟩, ⟨156, true, (167119/500000)⟩, ⟨145, true, (13979/50000)⟩, ⟨289, true, (92679/200000)⟩, ⟨245, true, (333851/1000000)⟩, ⟨235, true, (372409/1000000)⟩, ⟨89, true, (50193/100000)⟩, ⟨18, true, (159071/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [35, 55], ⟨59, true, (134271/1000000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (36021/50000)⟩⟩, ⟨.polynomial 50, [30], ⟨135, false, (875099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [79, 95, 103, 55, 36, 76], ⟨78, false, (623997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 96, 104, 56, 106, 9], ⟨357, true, (143733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 27, 14, 37, 103, 43, 86], ⟨169, true, (198791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 1, 106, 17, 37, 95], ⟨157, true, (46797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 2, 107, 18, 105, 45, 88], ⟨179, true, (123489/1000000)⟩⟩]
def state35 : List Endpoint := [⟨179, true, (123489/1000000)⟩, ⟨157, true, (46797/500000)⟩, ⟨169, true, (198791/1000000)⟩, ⟨357, true, (143733/1000000)⟩, ⟨78, false, (623997/1000000)⟩, ⟨135, false, (875099/1000000)⟩, ⟨134, false, (36021/50000)⟩, ⟨59, true, (134271/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [67, 57, 21, 40, 107, 37, 34], ⟨568, true, (47157/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 96, 32, 41, 52, 99, 45], ⟨468, true, (7601/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [84, 97, 33, 42, 61, 58, 87], ⟨678, true, (139063/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [66, 91, 24, 111, 54, 96, 1], ⟨478, true, (144329/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [67, 92, 25, 112, 111, 3], ⟨578, true, (78817/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [86, 4, 110, 22, 115, 43], ⟨36, true, (22323/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [87, 5, 111, 23, 87], ⟨56, false, (54771/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [88, 6, 112, 24, 87, 15], ⟨689, false, (106091/250000)⟩⟩]
def state36 : List Endpoint := [⟨689, false, (106091/250000)⟩, ⟨56, false, (54771/100000)⟩, ⟨36, true, (22323/200000)⟩, ⟨578, true, (78817/500000)⟩, ⟨478, true, (144329/1000000)⟩, ⟨678, true, (139063/1000000)⟩, ⟨468, true, (7601/50000)⟩, ⟨568, true, (47157/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 5, 113, 29, 120, 57, 112], ⟨236, true, (127441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [87, 35, 36, 112, 113, 107, 56], ⟨368, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [87, 96, 35, 37, 112, 55, 54], ⟨469, true, (2839/8000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [88, 97, 36, 38, 69, 11, 96], ⟨679, true, (10403/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [88, 35, 44, 37, 24, 105, 104], ⟨456, true, (148429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [18, 22, 109, 43, 81, 87], ⟨456, false, (410181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 15, 69, 17, 126, 66, 125], ⟨27, true, (27689/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [90, 17, 110, 111, 20, 104], ⟨156, false, (156667/250000)⟩⟩]
def state37 : List Endpoint := [⟨156, false, (156667/250000)⟩, ⟨27, true, (27689/125000)⟩, ⟨456, false, (410181/1000000)⟩, ⟨456, true, (148429/1000000)⟩, ⟨679, true, (10403/100000)⟩, ⟨469, true, (2839/8000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (127441/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨156, false, (156667/250000)⟩, ⟨27, true, (27689/125000)⟩, ⟨456, false, (410181/1000000)⟩, ⟨456, true, (148429/1000000)⟩, ⟨679, true, (10403/100000)⟩, ⟨469, true, (2839/8000)⟩, ⟨368, true, (4603/40000)⟩, ⟨236, true, (127441/1000000)⟩, ⟨689, false, (106091/250000)⟩, ⟨56, false, (54771/100000)⟩, ⟨36, true, (22323/200000)⟩, ⟨578, true, (78817/500000)⟩, ⟨478, true, (144329/1000000)⟩, ⟨468, true, (7601/50000)⟩, ⟨568, true, (47157/200000)⟩, ⟨179, true, (123489/1000000)⟩, ⟨157, true, (46797/500000)⟩, ⟨169, true, (198791/1000000)⟩, ⟨357, true, (143733/1000000)⟩, ⟨78, false, (623997/1000000)⟩, ⟨135, false, (875099/1000000)⟩, ⟨134, false, (36021/50000)⟩, ⟨59, true, (134271/1000000)⟩, ⟨156, true, (167119/500000)⟩, ⟨289, true, (92679/200000)⟩, ⟨89, true, (50193/100000)⟩, ⟨18, true, (159071/500000)⟩, ⟨568, false, (460811/1000000)⟩, ⟨56, true, (80671/250000)⟩, ⟨45, true, (319151/1000000)⟩, ⟨379, true, (16409/125000)⟩, ⟨234, true, (69871/500000)⟩, ⟨346, true, (76999/500000)⟩, ⟨356, true, (152223/1000000)⟩, ⟨345, true, (124901/1000000)⟩, ⟨358, true, (3537/25000)⟩, ⟨38, true, (51581/500000)⟩, ⟨489, true, (20587/62500)⟩, ⟨139, true, (95089/250000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨48, true, (336737/1000000)⟩, ⟨167, true, (73829/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 30, 31, 32, 33, 34, 38, 40, 45, 46, 52, 53, 54, 60, 62, 63, 67, 70, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 16, 65, 68, 40, 81, 26], ⟨78, true, (38217/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [47, 60, 65, 13, 77, 25], ⟨279, true, (3867/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [48, 61, 66, 14, 34, 8, 71], ⟨367, true, (52051/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 44, 65, 19, 38, 42, 9], ⟨378, true, (4653/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 63, 65, 15, 75, 43, 42], ⟨137, true, (14879/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [49, 64, 66, 16, 28, 65, 22], ⟨167, true, (74779/500000)⟩⟩, ⟨.polynomial 73, [43, 53], ⟨148, true, (57163/250000)⟩⟩, ⟨.polynomial 51, [8, 89, 81], ⟨25, true, (50939/125000)⟩⟩]
def state38 : List Endpoint := [⟨25, true, (50939/125000)⟩, ⟨148, true, (57163/250000)⟩, ⟨167, true, (74779/500000)⟩, ⟨137, true, (14879/40000)⟩, ⟨378, true, (4653/31250)⟩, ⟨367, true, (52051/500000)⟩, ⟨279, true, (3867/25000)⟩, ⟨78, true, (38217/100000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [91, 87, 21], ⟨48, true, (16901/50000)⟩⟩, ⟨.polynomial 55, [16, 84, 42], ⟨235, true, (46583/125000)⟩⟩, ⟨.polynomial 56, [17, 83, 7], ⟨237, true, (324543/1000000)⟩⟩, ⟨.polynomial 74, [88, 86, 14], ⟨245, true, (334429/1000000)⟩⟩, ⟨.polynomial 58, [30, 42, 73], ⟨359, true, (73601/200000)⟩⟩, ⟨.polynomial 59, [83, 19, 73], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 60, [84, 83, 31], ⟨139, true, (384791/1000000)⟩⟩, ⟨.polynomial 61, [80, 79, 30], ⟨149, true, (309489/1000000)⟩⟩]
def state39 : List Endpoint := [⟨149, true, (309489/1000000)⟩, ⟨139, true, (384791/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨359, true, (73601/200000)⟩, ⟨245, true, (334429/1000000)⟩, ⟨237, true, (324543/1000000)⟩, ⟨235, true, (46583/125000)⟩, ⟨48, true, (16901/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [28, 80, 75], ⟨489, true, (330329/1000000)⟩⟩, ⟨.polynomial 63, [33, 79, 11], ⟨156, true, (42019/125000)⟩⟩, ⟨.polynomial 64, [80, 79, 22], ⟨569, true, (29003/100000)⟩⟩, ⟨.polynomial 75, [30, 80, 78], ⟨589, true, (171817/500000)⟩⟩, ⟨.polynomial 2, [106, 101, 12, 56, 77], ⟨28, true, (76/625)⟩⟩, ⟨.polynomial 4, [102, 101, 43, 47, 75], ⟨15, true, (122373/1000000)⟩⟩, ⟨.polynomial 6, [108, 57, 106, 100, 75], ⟨38, true, (25797/250000)⟩⟩, ⟨.polynomial 7, [57, 9, 95, 94, 44], ⟨358, true, (141787/1000000)⟩⟩]
def state40 : List Endpoint := [⟨358, true, (141787/1000000)⟩, ⟨38, true, (25797/250000)⟩, ⟨15, true, (122373/1000000)⟩, ⟨28, true, (76/625)⟩, ⟨589, true, (171817/500000)⟩, ⟨569, true, (29003/100000)⟩, ⟨156, true, (42019/125000)⟩, ⟨489, true, (330329/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 76, [55, 91, 12, 96, 67], ⟨248, true, (14411/100000)⟩⟩, ⟨.polynomial 10, [109, 99, 107, 15, 83], ⟨357, true, (143767/1000000)⟩⟩, ⟨.polynomial 77, [110, 93, 55, 2, 81], ⟨345, true, (7829/62500)⟩⟩, ⟨.polynomial 88, [5, 1, 109, 98, 84], ⟨157, true, (23427/250000)⟩⟩, ⟨.polynomial 78, [110, 42, 109, 90, 37], ⟨578, true, (1263/8000)⟩⟩, ⟨.polynomial 15, [57, 89, 108, 11, 56], ⟨16, true, (26593/200000)⟩⟩, ⟨.polynomial 79, [107, 11, 105, 35, 32], ⟨269, true, (73109/500000)⟩⟩, ⟨.polynomial 66, [94, 41, 16, 59, 18, 1, 51], ⟨69, true, (41933/200000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (41933/200000)⟩, ⟨269, true, (73109/500000)⟩, ⟨16, true, (26593/200000)⟩, ⟨578, true, (1263/8000)⟩, ⟨157, true, (23427/250000)⟩, ⟨345, true, (7829/62500)⟩, ⟨357, true, (143767/1000000)⟩, ⟨248, true, (14411/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 67, [94, 9, 29, 113, 6, 111, 51], ⟨356, true, (76293/500000)⟩⟩, ⟨.polynomial 22, [8, 102, 16, 40, 109, 39, 83], ⟨346, true, (30887/200000)⟩⟩, ⟨.polynomial 24, [12, 46, 60, 102, 115, 99, 79], ⟨47, true, (26717/200000)⟩⟩, ⟨.polynomial 69, [121, 17, 25, 5, 27, 105, 92], ⟨126, true, (135439/1000000)⟩⟩, ⟨.polynomial 26, [65, 96, 103, 6, 27, 18, 91], ⟨146, true, (22201/125000)⟩⟩, ⟨.polynomial 80, [123, 51, 27, 116, 29, 43, 94], ⟨268, true, (118061/1000000)⟩⟩, ⟨.polynomial 81, [110, 7, 13, 107, 116, 43, 46], ⟨234, true, (141397/1000000)⟩⟩, ⟨.polynomial 82, [32, 108, 25, 44, 111, 56, 60], ⟨689, true, (203487/1000000)⟩⟩]
def state42 : List Endpoint := [⟨689, true, (203487/1000000)⟩, ⟨234, true, (141397/1000000)⟩, ⟨268, true, (118061/1000000)⟩, ⟨146, true, (22201/125000)⟩, ⟨126, true, (135439/1000000)⟩, ⟨47, true, (26717/200000)⟩, ⟨346, true, (30887/200000)⟩, ⟨356, true, (76293/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨689, true, (203487/1000000)⟩, ⟨234, true, (141397/1000000)⟩, ⟨268, true, (118061/1000000)⟩, ⟨146, true, (22201/125000)⟩, ⟨126, true, (135439/1000000)⟩, ⟨47, true, (26717/200000)⟩, ⟨346, true, (30887/200000)⟩, ⟨356, true, (76293/500000)⟩, ⟨69, true, (41933/200000)⟩, ⟨269, true, (73109/500000)⟩, ⟨16, true, (26593/200000)⟩, ⟨578, true, (1263/8000)⟩, ⟨157, true, (23427/250000)⟩, ⟨345, true, (7829/62500)⟩, ⟨358, true, (141787/1000000)⟩, ⟨38, true, (25797/250000)⟩, ⟨15, true, (122373/1000000)⟩, ⟨28, true, (76/625)⟩, ⟨589, true, (171817/500000)⟩, ⟨569, true, (29003/100000)⟩, ⟨489, true, (330329/1000000)⟩, ⟨149, true, (309489/1000000)⟩, ⟨139, true, (384791/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨245, true, (334429/1000000)⟩, ⟨237, true, (324543/1000000)⟩, ⟨48, true, (16901/50000)⟩, ⟨25, true, (50939/125000)⟩, ⟨167, true, (74779/500000)⟩, ⟨137, true, (14879/40000)⟩, ⟨378, true, (4653/31250)⟩, ⟨367, true, (52051/500000)⟩, ⟨279, true, (3867/25000)⟩, ⟨78, true, (38217/100000)⟩, ⟨27, true, (27689/125000)⟩, ⟨236, true, (127441/1000000)⟩, ⟨56, false, (54771/100000)⟩, ⟨36, true, (22323/200000)⟩, ⟨179, true, (123489/1000000)⟩, ⟨89, true, (50193/100000)⟩, ⟨56, true, (80671/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 41, 47, 49, 50, 55, 65, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 30, [70, 58, 23, 60, 14, 38, 44], ⟨379, true, (26301/200000)⟩⟩, ⟨.polynomial 31, [41, 59, 62, 40, 82, 1, 44], ⟨67, true, (27653/200000)⟩⟩, ⟨.polynomial 83, [26, 2, 76, 22, 78, 20, 51], ⟨456, true, (149151/1000000)⟩⟩, ⟨.polynomial 84, [40, 1, 34], ⟨37, true, (176991/500000)⟩⟩, ⟨.polynomial 33, [9, 85, 71], ⟨45, true, (63917/200000)⟩⟩, ⟨.polynomial 34, [86, 3, 66], ⟨56, true, (64853/200000)⟩⟩, ⟨.polynomial 89, [0, 60, 84], ⟨568, false, (45923/100000)⟩⟩, ⟨.polynomial 36, [17, 85, 66], ⟨18, true, (63793/200000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (63793/200000)⟩, ⟨568, false, (45923/100000)⟩, ⟨56, true, (64853/200000)⟩, ⟨45, true, (63917/200000)⟩, ⟨37, true, (176991/500000)⟩, ⟨456, true, (149151/1000000)⟩, ⟨67, true, (27653/200000)⟩, ⟨379, true, (26301/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 85, [86, 16, 8], ⟨89, true, (63269/125000)⟩⟩, ⟨.polynomial 38, [44, 83, 16], ⟨235, true, (373027/1000000)⟩⟩, ⟨.polynomial 86, [86, 84, 7], ⟨245, true, (335151/1000000)⟩⟩, ⟨.polynomial 87, [13, 20, 11], ⟨289, true, (233883/500000)⟩⟩, ⟨.polynomial 90, [79, 76, 24], ⟨145, true, (69927/250000)⟩⟩, ⟨.polynomial 91, [25, 74, 41], ⟨156, true, (168133/500000)⟩⟩, ⟨.polynomial 45, [25, 74, 72], ⟨589, true, (2751/8000)⟩⟩, ⟨.polynomial 46, [34, 51], ⟨59, true, (134749/1000000)⟩⟩]
def state44 : List Endpoint := [⟨59, true, (134749/1000000)⟩, ⟨589, true, (2751/8000)⟩, ⟨156, true, (168133/500000)⟩, ⟨145, true, (69927/250000)⟩, ⟨289, true, (233883/500000)⟩, ⟨245, true, (335151/1000000)⟩, ⟨235, true, (373027/1000000)⟩, ⟨89, true, (63269/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [3], ⟨134, false, (180073/250000)⟩⟩, ⟨.polynomial 50, [30], ⟨135, false, (54671/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [75, 91, 99, 52, 35, 72], ⟨78, false, (623833/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 92, 100, 53, 102, 9], ⟨357, true, (17977/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 27, 14, 57, 99, 42, 82], ⟨169, true, (4019/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [77, 1, 102, 17, 37, 91], ⟨157, true, (18743/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 2, 103, 18, 101, 44, 84], ⟨179, true, (3099/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [64, 54, 21, 60, 103, 37, 34], ⟨568, true, (29529/125000)⟩⟩]
def state45 : List Endpoint := [⟨568, true, (29529/125000)⟩, ⟨179, true, (3099/25000)⟩, ⟨157, true, (18743/200000)⟩, ⟨169, true, (4019/20000)⟩, ⟨357, true, (17977/125000)⟩, ⟨78, false, (623833/1000000)⟩, ⟨135, false, (54671/62500)⟩, ⟨134, false, (180073/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [79, 92, 32, 61, 50, 95, 44], ⟨468, true, (76159/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [80, 93, 33, 62, 58, 55, 83], ⟨678, true, (139481/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [62, 87, 24, 107, 52, 92, 1], ⟨478, true, (5787/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [63, 88, 25, 108, 107, 3], ⟨578, true, (157951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [82, 4, 106, 22, 82], ⟨56, false, (547263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [83, 5, 107, 23, 82, 14], ⟨689, false, (422743/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 4, 108, 28, 115, 55, 107], ⟨236, true, (63759/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [82, 34, 35, 107, 108, 102, 54], ⟨368, true, (115077/1000000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (115077/1000000)⟩, ⟨236, true, (63759/500000)⟩, ⟨689, false, (422743/1000000)⟩, ⟨56, false, (547263/1000000)⟩, ⟨578, true, (157951/1000000)⟩, ⟨478, true, (5787/40000)⟩, ⟨678, true, (139481/1000000)⟩, ⟨468, true, (76159/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [82, 91, 34, 36, 107, 53, 52], ⟨469, true, (88967/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [83, 92, 35, 37, 65, 10, 91], ⟨679, true, (104289/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 34, 43, 36, 23, 100, 99], ⟨456, true, (149217/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 21, 104, 42, 77, 82], ⟨456, false, (204747/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 14, 65, 16, 121, 63, 120], ⟨27, true, (226743/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [85, 16, 105, 106, 19, 99], ⟨156, false, (626403/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [85, 16, 102, 105, 64, 118, 30], ⟨78, true, (382939/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [84, 97, 102, 12, 114, 27], ⟨279, true, (2426/15625)⟩⟩]
def state47 : List Endpoint := [⟨279, true, (2426/15625)⟩, ⟨78, true, (382939/1000000)⟩, ⟨156, false, (626403/1000000)⟩, ⟨27, true, (226743/1000000)⟩, ⟨456, false, (204747/500000)⟩, ⟨456, true, (149217/1000000)⟩, ⟨679, true, (104289/1000000)⟩, ⟨469, true, (88967/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨279, true, (2426/15625)⟩, ⟨78, true, (382939/1000000)⟩, ⟨156, false, (626403/1000000)⟩, ⟨27, true, (226743/1000000)⟩, ⟨456, false, (204747/500000)⟩, ⟨456, true, (149217/1000000)⟩, ⟨679, true, (104289/1000000)⟩, ⟨469, true, (88967/250000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨236, true, (63759/500000)⟩, ⟨689, false, (422743/1000000)⟩, ⟨56, false, (547263/1000000)⟩, ⟨578, true, (157951/1000000)⟩, ⟨478, true, (5787/40000)⟩, ⟨468, true, (76159/500000)⟩, ⟨568, true, (29529/125000)⟩, ⟨179, true, (3099/25000)⟩, ⟨157, true, (18743/200000)⟩, ⟨169, true, (4019/20000)⟩, ⟨357, true, (17977/125000)⟩, ⟨78, false, (623833/1000000)⟩, ⟨135, false, (54671/62500)⟩, ⟨134, false, (180073/250000)⟩, ⟨59, true, (134749/1000000)⟩, ⟨156, true, (168133/500000)⟩, ⟨89, true, (63269/125000)⟩, ⟨18, true, (63793/200000)⟩, ⟨568, false, (45923/100000)⟩, ⟨56, true, (64853/200000)⟩, ⟨45, true, (63917/200000)⟩, ⟨379, true, (26301/200000)⟩, ⟨234, true, (141397/1000000)⟩, ⟨346, true, (30887/200000)⟩, ⟨356, true, (76293/500000)⟩, ⟨345, true, (7829/62500)⟩, ⟨358, true, (141787/1000000)⟩, ⟨38, true, (25797/250000)⟩, ⟨489, true, (330329/1000000)⟩, ⟨139, true, (384791/1000000)⟩, ⟨138, true, (12043/40000)⟩, ⟨167, true, (74779/500000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 31, 32, 33, 34, 35, 39, 41, 46, 47, 53, 54, 55, 60, 62, 63, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [45, 57, 62, 13, 32, 8, 66], ⟨367, true, (651/6250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 41, 61, 18, 36, 40, 9], ⟨378, true, (37267/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 59, 61, 14, 70, 41, 40], ⟨137, true, (373039/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [46, 60, 62, 15, 27, 61, 21], ⟨167, true, (150373/1000000)⟩⟩, ⟨.polynomial 73, [41, 50], ⟨148, true, (229303/1000000)⟩⟩, ⟨.polynomial 51, [8, 84, 76], ⟨25, true, (412743/1000000)⟩⟩, ⟨.polynomial 52, [86, 82, 20], ⟨48, true, (169159/500000)⟩⟩, ⟨.polynomial 55, [16, 79, 40], ⟨235, true, (23319/62500)⟩⟩]
def state48 : List Endpoint := [⟨235, true, (23319/62500)⟩, ⟨48, true, (169159/500000)⟩, ⟨25, true, (412743/1000000)⟩, ⟨148, true, (229303/1000000)⟩, ⟨167, true, (150373/1000000)⟩, ⟨137, true, (373039/1000000)⟩, ⟨378, true, (37267/250000)⟩, ⟨367, true, (651/6250)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 56, [17, 78, 7], ⟨237, true, (162339/500000)⟩⟩, ⟨.polynomial 74, [83, 81, 14], ⟨245, true, (335217/1000000)⟩⟩, ⟨.polynomial 58, [29, 40, 69], ⟨359, true, (368321/1000000)⟩⟩, ⟨.polynomial 59, [78, 19, 69], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 60, [79, 78, 30], ⟨139, true, (7739/20000)⟩⟩, ⟨.polynomial 61, [76, 75, 29], ⟨149, true, (7749/25000)⟩⟩, ⟨.polynomial 62, [27, 76, 71], ⟨489, true, (13227/40000)⟩⟩, ⟨.polynomial 63, [32, 75, 11], ⟨156, true, (5267/15625)⟩⟩]
def state49 : List Endpoint := [⟨156, true, (5267/15625)⟩, ⟨489, true, (13227/40000)⟩, ⟨149, true, (7749/25000)⟩, ⟨139, true, (7739/20000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨359, true, (368321/1000000)⟩, ⟨245, true, (335217/1000000)⟩, ⟨237, true, (162339/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [76, 75, 22], ⟨569, true, (290289/1000000)⟩⟩, ⟨.polynomial 75, [29, 76, 74], ⟨589, true, (343951/1000000)⟩⟩, ⟨.polynomial 2, [101, 96, 12, 54, 73], ⟨28, true, (30557/250000)⟩⟩, ⟨.polynomial 4, [97, 96, 42, 45, 71], ⟨15, true, (122673/1000000)⟩⟩, ⟨.polynomial 6, [103, 55, 101, 95, 71], ⟨38, true, (51613/500000)⟩⟩, ⟨.polynomial 7, [55, 9, 90, 89, 43], ⟨358, true, (35491/250000)⟩⟩, ⟨.polynomial 76, [53, 86, 12, 91, 64], ⟨248, true, (144853/1000000)⟩⟩, ⟨.polynomial 10, [104, 94, 102, 15, 79], ⟨357, true, (143827/1000000)⟩⟩]
def state50 : List Endpoint := [⟨357, true, (143827/1000000)⟩, ⟨248, true, (144853/1000000)⟩, ⟨358, true, (35491/250000)⟩, ⟨38, true, (51613/500000)⟩, ⟨15, true, (122673/1000000)⟩, ⟨28, true, (30557/250000)⟩, ⟨589, true, (343951/1000000)⟩, ⟨569, true, (290289/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 77, [105, 88, 53, 2, 77], ⟨345, true, (125399/1000000)⟩⟩, ⟨.polynomial 88, [5, 1, 104, 93, 80], ⟨157, true, (46883/500000)⟩⟩, ⟨.polynomial 92, [107, 86, 105, 59, 37], ⟨357, true, (28773/200000)⟩⟩, ⟨.polynomial 78, [106, 42, 105, 87, 38], ⟨578, true, (494/3125)⟩⟩, ⟨.polynomial 93, [56, 36, 104, 61, 55], ⟨36, true, (112157/1000000)⟩⟩, ⟨.polynomial 15, [57, 87, 105, 13, 56], ⟨16, true, (33483/250000)⟩⟩, ⟨.polynomial 79, [104, 13, 102, 37, 34], ⟨269, true, (36687/250000)⟩⟩, ⟨.polynomial 66, [92, 2, 18, 59, 20, 1, 52], ⟨69, true, (2647/12500)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (2647/12500)⟩, ⟨269, true, (36687/250000)⟩, ⟨16, true, (33483/250000)⟩, ⟨36, true, (112157/1000000)⟩, ⟨578, true, (494/3125)⟩, ⟨357, true, (28773/200000)⟩, ⟨157, true, (46883/500000)⟩, ⟨345, true, (125399/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 67, [92, 11, 31, 110, 5, 108, 52], ⟨356, true, (152711/1000000)⟩⟩, ⟨.polynomial 22, [10, 99, 18, 42, 106, 41, 82], ⟨346, true, (30919/200000)⟩⟩, ⟨.polynomial 24, [14, 47, 60, 99, 112, 97, 78], ⟨47, true, (133779/1000000)⟩⟩, ⟨.polynomial 69, [118, 19, 27, 5, 29, 102, 90], ⟨126, true, (34143/250000)⟩⟩, ⟨.polynomial 80, [119, 51, 28, 112, 30, 44, 91], ⟨268, true, (118843/1000000)⟩⟩, ⟨.polynomial 81, [106, 6, 14, 103, 112, 44, 47], ⟨234, true, (142437/1000000)⟩⟩, ⟨.polynomial 82, [33, 104, 26, 45, 107, 56, 60], ⟨689, true, (102151/500000)⟩⟩, ⟨.polynomial 30, [107, 96, 27, 98, 17, 55, 83], ⟨379, true, (32903/250000)⟩⟩]
def state52 : List Endpoint := [⟨379, true, (32903/250000)⟩, ⟨689, true, (102151/500000)⟩, ⟨234, true, (142437/1000000)⟩, ⟨268, true, (118843/1000000)⟩, ⟨126, true, (34143/250000)⟩, ⟨47, true, (133779/1000000)⟩, ⟨346, true, (30919/200000)⟩, ⟨356, true, (152711/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨379, true, (32903/250000)⟩, ⟨689, true, (102151/500000)⟩, ⟨234, true, (142437/1000000)⟩, ⟨268, true, (118843/1000000)⟩, ⟨126, true, (34143/250000)⟩, ⟨47, true, (133779/1000000)⟩, ⟨346, true, (30919/200000)⟩, ⟨356, true, (152711/1000000)⟩, ⟨69, true, (2647/12500)⟩, ⟨269, true, (36687/250000)⟩, ⟨16, true, (33483/250000)⟩, ⟨36, true, (112157/1000000)⟩, ⟨578, true, (494/3125)⟩, ⟨357, true, (28773/200000)⟩, ⟨157, true, (46883/500000)⟩, ⟨345, true, (125399/1000000)⟩, ⟨358, true, (35491/250000)⟩, ⟨38, true, (51613/500000)⟩, ⟨15, true, (122673/1000000)⟩, ⟨28, true, (30557/250000)⟩, ⟨589, true, (343951/1000000)⟩, ⟨569, true, (290289/1000000)⟩, ⟨489, true, (13227/40000)⟩, ⟨149, true, (7749/25000)⟩, ⟨139, true, (7739/20000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨245, true, (335217/1000000)⟩, ⟨237, true, (162339/500000)⟩, ⟨48, true, (169159/500000)⟩, ⟨25, true, (412743/1000000)⟩, ⟨167, true, (150373/1000000)⟩, ⟨137, true, (373039/1000000)⟩, ⟨378, true, (37267/250000)⟩, ⟨367, true, (651/6250)⟩, ⟨279, true, (2426/15625)⟩, ⟨78, true, (382939/1000000)⟩, ⟨27, true, (226743/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨56, false, (547263/1000000)⟩, ⟨89, true, (63269/125000)⟩, ⟨56, true, (64853/200000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 43, 48, 51, 65, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 31, [40, 57, 60, 39, 79, 1, 43], ⟨67, true, (34789/250000)⟩⟩, ⟨.polynomial 83, [27, 2, 73, 23, 75, 21, 50], ⟨456, true, (37429/250000)⟩⟩, ⟨.polynomial 84, [13, 1, 35], ⟨37, true, (355473/1000000)⟩⟩, ⟨.polynomial 33, [8, 82, 68], ⟨45, true, (319779/1000000)⟩⟩, ⟨.polynomial 34, [83, 3, 64], ⟨56, true, (81289/250000)⟩⟩, ⟨.polynomial 89, [0, 58, 81], ⟨568, false, (458339/1000000)⟩⟩, ⟨.polynomial 36, [16, 82, 64], ⟨18, true, (79983/250000)⟩⟩, ⟨.polynomial 85, [83, 15, 8], ⟨89, true, (254531/500000)⟩⟩]
def state53 : List Endpoint := [⟨89, true, (254531/500000)⟩, ⟨18, true, (79983/250000)⟩, ⟨568, false, (458339/1000000)⟩, ⟨56, true, (81289/250000)⟩, ⟨45, true, (319779/1000000)⟩, ⟨37, true, (355473/1000000)⟩, ⟨456, true, (37429/250000)⟩, ⟨67, true, (34789/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 86, [82, 80, 6], ⟨245, true, (83929/250000)⟩⟩, ⟨.polynomial 87, [12, 18, 10], ⟨289, true, (469893/1000000)⟩⟩, ⟨.polynomial 90, [75, 73, 24], ⟨145, true, (139883/500000)⟩⟩, ⟨.polynomial 91, [25, 71, 41], ⟨156, true, (337139/1000000)⟩⟩, ⟨.polynomial 45, [24, 71, 69], ⟨589, true, (4301/12500)⟩⟩, ⟨.polynomial 46, [34, 51], ⟨59, true, (33749/250000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (360117/500000)⟩⟩, ⟨.polynomial 50, [30], ⟨135, false, (874601/1000000)⟩⟩]
def state54 : List Endpoint := [⟨135, false, (874601/1000000)⟩, ⟨134, false, (360117/500000)⟩, ⟨59, true, (33749/250000)⟩, ⟨589, true, (4301/12500)⟩, ⟨156, true, (337139/1000000)⟩, ⟨145, true, (139883/500000)⟩, ⟨289, true, (469893/1000000)⟩, ⟨245, true, (83929/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [72, 87, 95, 52, 35, 69], ⟨78, false, (155937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 24, 12, 28, 94, 41, 78], ⟨169, true, (202047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [73, 31, 97, 15, 36, 86], ⟨157, true, (93771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 32, 98, 16, 96, 43, 80], ⟨179, true, (124189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [61, 53, 19, 31, 98, 36, 32], ⟨568, true, (236449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [75, 87, 29, 32, 49, 90, 43], ⟨468, true, (152553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [76, 88, 30, 33, 57, 54, 79], ⟨678, true, (17469/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [61, 83, 22, 102, 104, 30], ⟨357, true, (143887/1000000)⟩⟩]
def state55 : List Endpoint := [⟨357, true, (143887/1000000)⟩, ⟨678, true, (17469/125000)⟩, ⟨468, true, (152553/1000000)⟩, ⟨568, true, (236449/1000000)⟩, ⟨179, true, (124189/1000000)⟩, ⟨157, true, (93771/1000000)⟩, ⟨169, true, (202047/1000000)⟩, ⟨78, false, (155937/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [62, 84, 23, 103, 52, 88, 2], ⟨478, true, (18101/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [63, 85, 24, 104, 103, 4], ⟨578, true, (158117/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [79, 5, 102, 21, 79], ⟨56, false, (273523/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [80, 6, 103, 22, 79, 14], ⟨689, false, (42183/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 104, 27, 111, 55, 103], ⟨236, true, (63771/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [79, 87, 32, 33, 102, 52, 51], ⟨469, true, (178147/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [80, 88, 33, 34, 64, 10, 87], ⟨679, true, (3263/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 19, 98, 38, 73, 78], ⟨456, false, (204601/500000)⟩⟩]
def state56 : List Endpoint := [⟨456, false, (204601/500000)⟩, ⟨679, true, (3263/31250)⟩, ⟨469, true, (178147/500000)⟩, ⟨236, true, (63771/500000)⟩, ⟨689, false, (42183/100000)⟩, ⟨56, false, (273523/500000)⟩, ⟨578, true, (158117/1000000)⟩, ⟨478, true, (18101/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨456, false, (204601/500000)⟩, ⟨679, true, (3263/31250)⟩, ⟨469, true, (178147/500000)⟩, ⟨236, true, (63771/500000)⟩, ⟨689, false, (42183/100000)⟩, ⟨56, false, (273523/500000)⟩, ⟨578, true, (158117/1000000)⟩, ⟨478, true, (18101/125000)⟩, ⟨357, true, (143887/1000000)⟩, ⟨468, true, (152553/1000000)⟩, ⟨568, true, (236449/1000000)⟩, ⟨179, true, (124189/1000000)⟩, ⟨157, true, (93771/1000000)⟩, ⟨169, true, (202047/1000000)⟩, ⟨78, false, (155937/250000)⟩, ⟨135, false, (874601/1000000)⟩, ⟨134, false, (360117/500000)⟩, ⟨59, true, (33749/250000)⟩, ⟨156, true, (337139/1000000)⟩, ⟨289, true, (469893/1000000)⟩, ⟨245, true, (83929/250000)⟩, ⟨89, true, (254531/500000)⟩, ⟨18, true, (79983/250000)⟩, ⟨568, false, (458339/1000000)⟩, ⟨56, true, (81289/250000)⟩, ⟨45, true, (319779/1000000)⟩, ⟨379, true, (32903/250000)⟩, ⟨234, true, (142437/1000000)⟩, ⟨346, true, (30919/200000)⟩, ⟨356, true, (152711/1000000)⟩, ⟨345, true, (125399/1000000)⟩, ⟨358, true, (35491/250000)⟩, ⟨38, true, (51613/500000)⟩, ⟨489, true, (13227/40000)⟩, ⟨139, true, (7739/20000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨48, true, (169159/500000)⟩, ⟨25, true, (412743/1000000)⟩, ⟨167, true, (150373/1000000)⟩, ⟨137, true, (373039/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 32, 34, 38, 39, 47, 48, 49, 54, 56, 57, 60, 61, 62, 63, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 12, 39, 8, 83, 37, 82], ⟨27, true, (114689/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [49, 14, 67, 68, 16, 62], ⟨156, false, (125261/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [49, 14, 65, 67, 38, 80, 24], ⟨78, true, (383641/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [48, 60, 65, 10, 76, 22], ⟨279, true, (38887/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [49, 61, 66, 11, 32, 44, 70], ⟨367, true, (52091/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 43, 65, 17, 36, 40, 45], ⟨378, true, (149151/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 63, 65, 12, 74, 41, 40], ⟨137, true, (186777/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [50, 64, 66, 13, 25, 65, 20], ⟨167, true, (150767/1000000)⟩⟩]
def state57 : List Endpoint := [⟨167, true, (150767/1000000)⟩, ⟨137, true, (186777/500000)⟩, ⟨378, true, (149151/1000000)⟩, ⟨367, true, (52091/500000)⟩, ⟨279, true, (38887/250000)⟩, ⟨78, true, (383641/1000000)⟩, ⟨156, false, (125261/200000)⟩, ⟨27, true, (114689/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 73, [41, 54], ⟨148, true, (229543/1000000)⟩⟩, ⟨.polynomial 51, [8, 88, 80], ⟨25, true, (207689/500000)⟩⟩, ⟨.polynomial 52, [90, 86, 19], ⟨48, true, (338553/1000000)⟩⟩, ⟨.polynomial 55, [14, 83, 40], ⟨235, true, (373253/1000000)⟩⟩, ⟨.polynomial 56, [15, 82, 7], ⟨237, true, (81181/250000)⟩⟩, ⟨.polynomial 58, [21, 39, 72], ⟨359, true, (368499/1000000)⟩⟩, ⟨.polynomial 60, [81, 80, 27], ⟨139, true, (388047/1000000)⟩⟩, ⟨.polynomial 61, [78, 77, 26], ⟨149, true, (310189/1000000)⟩⟩]
def state58 : List Endpoint := [⟨149, true, (310189/1000000)⟩, ⟨139, true, (388047/1000000)⟩, ⟨359, true, (368499/1000000)⟩, ⟨237, true, (81181/250000)⟩, ⟨235, true, (373253/1000000)⟩, ⟨48, true, (338553/1000000)⟩, ⟨25, true, (207689/500000)⟩, ⟨148, true, (229543/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 62, [23, 78, 73], ⟨489, true, (41351/125000)⟩⟩, ⟨.polynomial 63, [29, 77, 9], ⟨156, true, (168769/500000)⟩⟩, ⟨.polynomial 64, [78, 77, 19], ⟨569, true, (18151/62500)⟩⟩, ⟨.polynomial 75, [25, 78, 76], ⟨589, true, (344117/1000000)⟩⟩, ⟨.polynomial 2, [103, 98, 10, 52, 75], ⟨28, true, (30639/250000)⟩⟩, ⟨.polynomial 4, [99, 98, 38, 43, 73], ⟨15, true, (122911/1000000)⟩⟩, ⟨.polynomial 6, [105, 53, 103, 97, 73], ⟨38, true, (6453/62500)⟩⟩, ⟨.polynomial 7, [53, 58, 92, 91, 39], ⟨358, true, (8877/62500)⟩⟩]
def state59 : List Endpoint := [⟨358, true, (8877/62500)⟩, ⟨38, true, (6453/62500)⟩, ⟨15, true, (122911/1000000)⟩, ⟨28, true, (30639/250000)⟩, ⟨589, true, (344117/1000000)⟩, ⟨569, true, (18151/62500)⟩, ⟨156, true, (168769/500000)⟩, ⟨489, true, (41351/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 76, [51, 88, 44, 93, 66], ⟨248, true, (145321/1000000)⟩⟩, ⟨.polynomial 77, [106, 89, 50, 1, 78], ⟨345, true, (25091/200000)⟩⟩, ⟨.polynomial 88, [4, 34, 105, 94, 81], ⟨157, true, (93813/1000000)⟩⟩, ⟨.polynomial 92, [108, 87, 106, 56, 32], ⟨357, true, (17993/125000)⟩⟩, ⟨.polynomial 78, [107, 38, 106, 88, 33], ⟨578, true, (7909/50000)⟩⟩, ⟨.polynomial 93, [53, 69, 105, 58, 52], ⟨36, true, (7039/62500)⟩⟩, ⟨.polynomial 15, [54, 88, 106, 12, 53], ⟨16, true, (2101/15625)⟩⟩, ⟨.polynomial 79, [105, 12, 103, 33, 31], ⟨269, true, (73489/500000)⟩⟩]
def state60 : List Endpoint := [⟨269, true, (73489/500000)⟩, ⟨16, true, (2101/15625)⟩, ⟨36, true, (7039/62500)⟩, ⟨578, true, (7909/50000)⟩, ⟨357, true, (17993/125000)⟩, ⟨157, true, (93813/1000000)⟩, ⟨345, true, (25091/200000)⟩, ⟨248, true, (145321/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [93, 2, 17, 56, 18, 1, 47], ⟨69, true, (6653/31250)⟩⟩, ⟨.polynomial 67, [93, 10, 28, 111, 5, 109, 47], ⟨356, true, (152771/1000000)⟩⟩, ⟨.polynomial 22, [9, 100, 17, 37, 107, 74, 83], ⟨346, true, (154673/1000000)⟩⟩, ⟨.polynomial 24, [13, 42, 57, 100, 113, 98, 79], ⟨47, true, (133947/1000000)⟩⟩, ⟨.polynomial 69, [119, 18, 24, 5, 26, 103, 91], ⟨126, true, (137149/1000000)⟩⟩, ⟨.polynomial 80, [120, 47, 25, 113, 27, 77, 92], ⟨268, true, (29807/250000)⟩⟩, ⟨.polynomial 81, [107, 6, 13, 104, 113, 40, 42], ⟨234, true, (142993/1000000)⟩⟩, ⟨.polynomial 82, [30, 105, 74, 41, 108, 52, 55], ⟨689, true, (204669/1000000)⟩⟩]
def state61 : List Endpoint := [⟨689, true, (204669/1000000)⟩, ⟨234, true, (142993/1000000)⟩, ⟨268, true, (29807/250000)⟩, ⟨126, true, (137149/1000000)⟩, ⟨47, true, (133947/1000000)⟩, ⟨346, true, (154673/1000000)⟩, ⟨356, true, (152771/1000000)⟩, ⟨69, true, (6653/31250)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨689, true, (204669/1000000)⟩, ⟨234, true, (142993/1000000)⟩, ⟨268, true, (29807/250000)⟩, ⟨126, true, (137149/1000000)⟩, ⟨47, true, (133947/1000000)⟩, ⟨346, true, (154673/1000000)⟩, ⟨356, true, (152771/1000000)⟩, ⟨69, true, (6653/31250)⟩, ⟨16, true, (2101/15625)⟩, ⟨36, true, (7039/62500)⟩, ⟨578, true, (7909/50000)⟩, ⟨357, true, (17993/125000)⟩, ⟨157, true, (93813/1000000)⟩, ⟨345, true, (25091/200000)⟩, ⟨358, true, (8877/62500)⟩, ⟨38, true, (6453/62500)⟩, ⟨15, true, (122911/1000000)⟩, ⟨28, true, (30639/250000)⟩, ⟨589, true, (344117/1000000)⟩, ⟨569, true, (18151/62500)⟩, ⟨489, true, (41351/125000)⟩, ⟨149, true, (310189/1000000)⟩, ⟨139, true, (388047/1000000)⟩, ⟨237, true, (81181/250000)⟩, ⟨48, true, (338553/1000000)⟩, ⟨25, true, (207689/500000)⟩, ⟨167, true, (150767/1000000)⟩, ⟨137, true, (186777/500000)⟩, ⟨378, true, (149151/1000000)⟩, ⟨367, true, (52091/500000)⟩, ⟨279, true, (38887/250000)⟩, ⟨78, true, (383641/1000000)⟩, ⟨27, true, (114689/500000)⟩, ⟨56, false, (273523/500000)⟩, ⟨179, true, (124189/1000000)⟩, ⟨245, true, (83929/250000)⟩, ⟨89, true, (254531/500000)⟩, ⟨56, true, (81289/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 45, 51, 60, 61, 64, 75, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 30, [67, 56, 38, 58, 14, 34, 43], ⟨379, true, (131661/1000000)⟩⟩, ⟨.polynomial 31, [38, 57, 60, 37, 79, 1, 43], ⟨67, true, (34929/250000)⟩⟩, ⟨.polynomial 83, [37, 2, 73, 22, 75, 20, 50], ⟨456, true, (30001/200000)⟩⟩, ⟨.polynomial 84, [12, 1, 32], ⟨37, true, (178261/500000)⟩⟩, ⟨.polynomial 33, [8, 82, 68], ⟨45, true, (319947/1000000)⟩⟩, ⟨.polynomial 34, [83, 3, 64], ⟨56, true, (81429/250000)⟩⟩, ⟨.polynomial 89, [0, 58, 81], ⟨568, false, (457779/1000000)⟩⟩, ⟨.polynomial 36, [15, 82, 64], ⟨18, true, (20029/62500)⟩⟩]
def state62 : List Endpoint := [⟨18, true, (20029/62500)⟩, ⟨568, false, (457779/1000000)⟩, ⟨56, true, (81429/250000)⟩, ⟨45, true, (319947/1000000)⟩, ⟨37, true, (178261/500000)⟩, ⟨456, true, (30001/200000)⟩, ⟨67, true, (34929/250000)⟩, ⟨379, true, (131661/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 85, [83, 15, 8], ⟨89, true, (102113/200000)⟩⟩, ⟨.polynomial 86, [82, 80, 6], ⟨245, true, (67201/200000)⟩⟩, ⟨.polynomial 90, [74, 72, 22], ⟨145, true, (279813/1000000)⟩⟩, ⟨.polynomial 91, [23, 70, 37], ⟨156, true, (16879/50000)⟩⟩, ⟨.polynomial 45, [22, 70, 68], ⟨589, true, (17209/50000)⟩⟩, ⟨.polynomial 46, [32, 46], ⟨59, true, (33779/250000)⟩⟩, ⟨.polynomial 49, [3], ⟨134, false, (720187/1000000)⟩⟩, ⟨.polynomial 50, [28], ⟨135, false, (174909/200000)⟩⟩]
def state63 : List Endpoint := [⟨135, false, (174909/200000)⟩, ⟨134, false, (720187/1000000)⟩, ⟨59, true, (33779/250000)⟩, ⟨589, true, (17209/50000)⟩, ⟨156, true, (16879/50000)⟩, ⟨145, true, (279813/1000000)⟩, ⟨245, true, (67201/200000)⟩, ⟨89, true, (102113/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [71, 86, 94, 48, 33, 68], ⟨78, false, (77963/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 23, 11, 26, 93, 39, 77], ⟨169, true, (202643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 29, 96, 14, 34, 85], ⟨157, true, (93821/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 30, 97, 15, 95, 41, 79], ⟨179, true, (24861/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [60, 49, 18, 29, 97, 34, 30], ⟨568, true, (236543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [74, 86, 28, 30, 45, 89, 41], ⟨468, true, (152731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [75, 87, 29, 31, 53, 50, 78], ⟨678, true, (17491/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [56, 82, 21, 101, 103, 29], ⟨357, true, (71977/500000)⟩⟩]
def state64 : List Endpoint := [⟨357, true, (71977/500000)⟩, ⟨678, true, (17491/125000)⟩, ⟨468, true, (152731/1000000)⟩, ⟨568, true, (236543/1000000)⟩, ⟨179, true, (24861/200000)⟩, ⟨157, true, (93821/1000000)⟩, ⟨169, true, (202643/1000000)⟩, ⟨78, false, (77963/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [57, 83, 22, 102, 48, 87, 2], ⟨478, true, (144899/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [58, 84, 23, 103, 102, 4], ⟨578, true, (39549/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [78, 5, 101, 20, 78], ⟨56, false, (68369/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [79, 6, 102, 21, 78, 14], ⟨689, false, (421259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 5, 103, 26, 110, 51, 102], ⟨236, true, (1993/15625)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [78, 86, 31, 32, 101, 50, 49], ⟨469, true, (22281/62500)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [79, 87, 32, 33, 60, 10, 86], ⟨679, true, (104479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 19, 97, 37, 72, 77], ⟨456, false, (409057/1000000)⟩⟩]
def state65 : List Endpoint := [⟨456, false, (409057/1000000)⟩, ⟨679, true, (104479/1000000)⟩, ⟨469, true, (22281/62500)⟩, ⟨236, true, (1993/15625)⟩, ⟨689, false, (421259/1000000)⟩, ⟨56, false, (68369/125000)⟩, ⟨578, true, (39549/250000)⟩, ⟨478, true, (144899/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨456, false, (409057/1000000)⟩, ⟨679, true, (104479/1000000)⟩, ⟨469, true, (22281/62500)⟩, ⟨236, true, (1993/15625)⟩, ⟨689, false, (421259/1000000)⟩, ⟨56, false, (68369/125000)⟩, ⟨578, true, (39549/250000)⟩, ⟨478, true, (144899/1000000)⟩, ⟨357, true, (71977/500000)⟩, ⟨468, true, (152731/1000000)⟩, ⟨568, true, (236543/1000000)⟩, ⟨179, true, (24861/200000)⟩, ⟨157, true, (93821/1000000)⟩, ⟨169, true, (202643/1000000)⟩, ⟨78, false, (77963/125000)⟩, ⟨135, false, (174909/200000)⟩, ⟨134, false, (720187/1000000)⟩, ⟨59, true, (33779/250000)⟩, ⟨156, true, (16879/50000)⟩, ⟨245, true, (67201/200000)⟩, ⟨89, true, (102113/200000)⟩, ⟨18, true, (20029/62500)⟩, ⟨568, false, (457779/1000000)⟩, ⟨56, true, (81429/250000)⟩, ⟨45, true, (319947/1000000)⟩, ⟨379, true, (131661/1000000)⟩, ⟨234, true, (142993/1000000)⟩, ⟨346, true, (154673/1000000)⟩, ⟨356, true, (152771/1000000)⟩, ⟨345, true, (25091/200000)⟩, ⟨358, true, (8877/62500)⟩, ⟨38, true, (6453/62500)⟩, ⟨489, true, (41351/125000)⟩, ⟨139, true, (388047/1000000)⟩, ⟨48, true, (338553/1000000)⟩, ⟨25, true, (207689/500000)⟩, ⟨167, true, (150767/1000000)⟩, ⟨137, true, (186777/500000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 31, 33, 37, 38, 45, 46, 47, 52, 54, 56, 57, 58, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 12, 37, 8, 82, 35, 81], ⟨27, true, (2307/10000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [48, 14, 66, 67, 16, 61], ⟨156, false, (78283/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 14, 64, 66, 36, 79, 23], ⟨78, true, (9601/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [47, 59, 64, 10, 30, 42, 68], ⟨367, true, (1628/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 40, 63, 16, 34, 42, 43], ⟨378, true, (149187/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [47, 61, 63, 11, 72, 43, 38], ⟨137, true, (74763/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 62, 64, 12, 24, 63, 19], ⟨167, true, (6039/40000)⟩⟩, ⟨.polynomial 73, [39, 52], ⟨148, true, (45927/200000)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (45927/200000)⟩, ⟨167, true, (6039/40000)⟩, ⟨137, true, (74763/200000)⟩, ⟨378, true, (149187/1000000)⟩, ⟨367, true, (1628/15625)⟩, ⟨78, true, (9601/25000)⟩, ⟨156, false, (78283/125000)⟩, ⟨27, true, (2307/10000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 51, [7, 86, 78], ⟨25, true, (4167/10000)⟩⟩, ⟨.polynomial 52, [88, 84, 18], ⟨48, true, (338731/1000000)⟩⟩, ⟨.polynomial 55, [13, 81, 38], ⟨235, true, (373323/1000000)⟩⟩, ⟨.polynomial 56, [14, 80, 7], ⟨237, true, (40593/125000)⟩⟩, ⟨.polynomial 58, [20, 37, 70], ⟨359, true, (73723/200000)⟩⟩, ⟨.polynomial 60, [79, 78, 26], ⟨139, true, (388643/1000000)⟩⟩, ⟨.polynomial 61, [76, 75, 25], ⟨149, true, (62061/200000)⟩⟩, ⟨.polynomial 62, [22, 76, 71], ⟨489, true, (330899/1000000)⟩⟩]
def state67 : List Endpoint := [⟨489, true, (330899/1000000)⟩, ⟨149, true, (62061/200000)⟩, ⟨139, true, (388643/1000000)⟩, ⟨359, true, (73723/200000)⟩, ⟨237, true, (40593/125000)⟩, ⟨235, true, (373323/1000000)⟩, ⟨48, true, (338731/1000000)⟩, ⟨25, true, (4167/10000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 63, [28, 75, 9], ⟨156, true, (84449/250000)⟩⟩, ⟨.polynomial 64, [76, 75, 18], ⟨569, true, (290479/1000000)⟩⟩, ⟨.polynomial 75, [24, 76, 74], ⟨589, true, (86049/250000)⟩⟩, ⟨.polynomial 2, [101, 96, 10, 50, 73], ⟨28, true, (61361/500000)⟩⟩, ⟨.polynomial 4, [97, 96, 37, 41, 71], ⟨15, true, (123037/1000000)⟩⟩, ⟨.polynomial 6, [103, 51, 101, 95, 71], ⟨38, true, (12907/125000)⟩⟩, ⟨.polynomial 7, [51, 60, 90, 89, 38], ⟨358, true, (28413/200000)⟩⟩, ⟨.polynomial 76, [49, 86, 42, 91, 64], ⟨248, true, (145577/1000000)⟩⟩]
def state68 : List Endpoint := [⟨248, true, (145577/1000000)⟩, ⟨358, true, (28413/200000)⟩, ⟨38, true, (12907/125000)⟩, ⟨15, true, (123037/1000000)⟩, ⟨28, true, (61361/500000)⟩, ⟨589, true, (86049/250000)⟩, ⟨569, true, (290479/1000000)⟩, ⟨156, true, (84449/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 77, [104, 87, 48, 1, 76], ⟨345, true, (62747/500000)⟩⟩, ⟨.polynomial 88, [4, 33, 103, 92, 79], ⟨157, true, (93843/1000000)⟩⟩, ⟨.polynomial 92, [106, 85, 104, 54, 31], ⟨357, true, (143979/1000000)⟩⟩, ⟨.polynomial 78, [105, 37, 104, 86, 32], ⟨578, true, (158223/1000000)⟩⟩, ⟨.polynomial 93, [51, 67, 103, 56, 50], ⟨36, true, (22583/200000)⟩⟩, ⟨.polynomial 15, [52, 86, 104, 12, 51], ⟨16, true, (26959/200000)⟩⟩, ⟨.polynomial 79, [103, 12, 101, 32, 30], ⟨269, true, (147091/1000000)⟩⟩, ⟨.polynomial 66, [91, 2, 17, 54, 18, 1, 46], ⟨69, true, (213569/1000000)⟩⟩]
def state69 : List Endpoint := [⟨69, true, (213569/1000000)⟩, ⟨269, true, (147091/1000000)⟩, ⟨16, true, (26959/200000)⟩, ⟨36, true, (22583/200000)⟩, ⟨578, true, (158223/1000000)⟩, ⟨357, true, (143979/1000000)⟩, ⟨157, true, (93843/1000000)⟩, ⟨345, true, (62747/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 67, [91, 10, 28, 109, 5, 107, 46], ⟨356, true, (191/1250)⟩⟩, ⟨.polynomial 22, [9, 98, 17, 36, 105, 72, 81], ⟨346, true, (154717/1000000)⟩⟩, ⟨.polynomial 24, [13, 41, 55, 98, 111, 96, 77], ⟨47, true, (134041/1000000)⟩⟩, ⟨.polynomial 69, [117, 18, 24, 5, 26, 101, 89], ⟨126, true, (34367/250000)⟩⟩, ⟨.polynomial 80, [118, 46, 25, 111, 27, 75, 90], ⟨268, true, (119419/1000000)⟩⟩, ⟨.polynomial 81, [105, 6, 13, 102, 111, 39, 41], ⟨234, true, (143313/1000000)⟩⟩, ⟨.polynomial 82, [30, 103, 76, 40, 106, 51, 54], ⟨689, true, (40971/200000)⟩⟩, ⟨.polynomial 30, [106, 95, 77, 97, 16, 50, 82], ⟨379, true, (26337/200000)⟩⟩]
def state70 : List Endpoint := [⟨379, true, (26337/200000)⟩, ⟨689, true, (40971/200000)⟩, ⟨234, true, (143313/1000000)⟩, ⟨268, true, (119419/1000000)⟩, ⟨126, true, (34367/250000)⟩, ⟨47, true, (134041/1000000)⟩, ⟨346, true, (154717/1000000)⟩, ⟨356, true, (191/1250)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨379, true, (26337/200000)⟩, ⟨689, true, (40971/200000)⟩, ⟨234, true, (143313/1000000)⟩, ⟨268, true, (119419/1000000)⟩, ⟨126, true, (34367/250000)⟩, ⟨47, true, (134041/1000000)⟩, ⟨346, true, (154717/1000000)⟩, ⟨356, true, (191/1250)⟩, ⟨69, true, (213569/1000000)⟩, ⟨269, true, (147091/1000000)⟩, ⟨16, true, (26959/200000)⟩, ⟨36, true, (22583/200000)⟩, ⟨578, true, (158223/1000000)⟩, ⟨357, true, (143979/1000000)⟩, ⟨157, true, (93843/1000000)⟩, ⟨345, true, (62747/500000)⟩, ⟨358, true, (28413/200000)⟩, ⟨38, true, (12907/125000)⟩, ⟨15, true, (123037/1000000)⟩, ⟨28, true, (61361/500000)⟩, ⟨589, true, (86049/250000)⟩, ⟨569, true, (290479/1000000)⟩, ⟨489, true, (330899/1000000)⟩, ⟨149, true, (62061/200000)⟩, ⟨139, true, (388643/1000000)⟩, ⟨237, true, (40593/125000)⟩, ⟨48, true, (338731/1000000)⟩, ⟨25, true, (4167/10000)⟩, ⟨167, true, (6039/40000)⟩, ⟨137, true, (74763/200000)⟩, ⟨378, true, (149187/1000000)⟩, ⟨367, true, (1628/15625)⟩, ⟨78, true, (9601/25000)⟩, ⟨27, true, (2307/10000)⟩, ⟨56, false, (68369/125000)⟩, ⟨245, true, (67201/200000)⟩, ⟨89, true, (102113/200000)⟩, ⟨56, true, (81429/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 31, 33, 34, 35, 36, 37, 39, 45, 59, 60, 63, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 31, [37, 56, 59, 36, 78, 1, 42], ⟨67, true, (140019/1000000)⟩⟩, ⟨.polynomial 83, [36, 2, 72, 23, 74, 21, 49], ⟨456, true, (75081/500000)⟩⟩, ⟨.polynomial 84, [13, 1, 33], ⟨37, true, (178563/500000)⟩⟩, ⟨.polynomial 33, [8, 81, 67], ⟨45, true, (320041/1000000)⟩⟩, ⟨.polynomial 34, [82, 3, 63], ⟨56, true, (326019/1000000)⟩⟩, ⟨.polynomial 89, [0, 57, 80], ⟨568, false, (114369/250000)⟩⟩, ⟨.polynomial 36, [16, 81, 63], ⟨18, true, (64159/200000)⟩⟩, ⟨.polynomial 85, [82, 15, 8], ⟨89, true, (7991/15625)⟩⟩]
def state71 : List Endpoint := [⟨89, true, (7991/15625)⟩, ⟨18, true, (64159/200000)⟩, ⟨568, false, (114369/250000)⟩, ⟨56, true, (326019/1000000)⟩, ⟨45, true, (320041/1000000)⟩, ⟨37, true, (178563/500000)⟩, ⟨456, true, (75081/500000)⟩, ⟨67, true, (140019/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 86, [81, 79, 6], ⟨245, true, (168081/500000)⟩⟩, ⟨.polynomial 87, [12, 18, 10], ⟨289, true, (94273/200000)⟩⟩, ⟨.polynomial 90, [74, 72, 24], ⟨145, true, (279843/1000000)⟩⟩, ⟨.polynomial 91, [25, 70, 39], ⟨156, true, (168909/500000)⟩⟩, ⟨.polynomial 46, [33, 46], ⟨59, true, (33793/250000)⟩⟩, ⟨.polynomial 49, [2], ⟨134, false, (720157/1000000)⟩⟩, ⟨.polynomial 50, [29], ⟨135, false, (437253/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [70, 85, 93, 48, 34, 67], ⟨78, false, (623681/1000000)⟩⟩]
def state72 : List Endpoint := [⟨78, false, (623681/1000000)⟩, ⟨135, false, (437253/500000)⟩, ⟨134, false, (720157/1000000)⟩, ⟨59, true, (33793/250000)⟩, ⟨156, true, (168909/500000)⟩, ⟨145, true, (279843/1000000)⟩, ⟨289, true, (94273/200000)⟩, ⟨245, true, (168081/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 23, 11, 27, 92, 40, 76], ⟨169, true, (101483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 30, 95, 14, 35, 84], ⟨157, true, (93847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 31, 96, 15, 94, 42, 78], ⟨179, true, (124369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [59, 50, 18, 30, 96, 35, 31], ⟨568, true, (236589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [73, 85, 28, 31, 46, 88, 42], ⟨468, true, (152847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [74, 86, 29, 32, 53, 51, 77], ⟨678, true, (35007/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [56, 81, 21, 100, 102, 29], ⟨357, true, (8999/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [57, 82, 22, 101, 49, 86, 2], ⟨478, true, (72479/500000)⟩⟩]
def state73 : List Endpoint := [⟨478, true, (72479/500000)⟩, ⟨357, true, (8999/62500)⟩, ⟨678, true, (35007/250000)⟩, ⟨468, true, (152847/1000000)⟩, ⟨568, true, (236589/1000000)⟩, ⟨179, true, (124369/1000000)⟩, ⟨157, true, (93847/1000000)⟩, ⟨169, true, (101483/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [58, 83, 23, 102, 101, 4], ⟨578, true, (158231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [77, 5, 100, 20, 77], ⟨56, false, (273453/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 101, 25, 108, 51, 100], ⟨236, true, (31889/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [76, 84, 30, 31, 99, 50, 49], ⟨469, true, (356603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 10, 57, 5, 110, 55, 109], ⟨27, true, (28921/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [76, 12, 94, 95, 14, 89], ⟨156, false, (125247/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [76, 12, 92, 94, 56, 107, 23], ⟨78, true, (384293/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [75, 87, 92, 7, 103, 21], ⟨279, true, (31149/200000)⟩⟩]
def state74 : List Endpoint := [⟨279, true, (31149/200000)⟩, ⟨78, true, (384293/1000000)⟩, ⟨156, false, (125247/200000)⟩, ⟨27, true, (28921/125000)⟩, ⟨469, true, (356603/1000000)⟩, ⟨236, true, (31889/250000)⟩, ⟨56, false, (273453/500000)⟩, ⟨578, true, (158231/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨279, true, (31149/200000)⟩, ⟨78, true, (384293/1000000)⟩, ⟨156, false, (125247/200000)⟩, ⟨27, true, (28921/125000)⟩, ⟨469, true, (356603/1000000)⟩, ⟨236, true, (31889/250000)⟩, ⟨56, false, (273453/500000)⟩, ⟨578, true, (158231/1000000)⟩, ⟨478, true, (72479/500000)⟩, ⟨357, true, (8999/62500)⟩, ⟨468, true, (152847/1000000)⟩, ⟨568, true, (236589/1000000)⟩, ⟨179, true, (124369/1000000)⟩, ⟨157, true, (93847/1000000)⟩, ⟨169, true, (101483/500000)⟩, ⟨78, false, (623681/1000000)⟩, ⟨135, false, (437253/500000)⟩, ⟨134, false, (720157/1000000)⟩, ⟨59, true, (33793/250000)⟩, ⟨156, true, (168909/500000)⟩, ⟨245, true, (168081/500000)⟩, ⟨89, true, (7991/15625)⟩, ⟨18, true, (64159/200000)⟩, ⟨568, false, (114369/250000)⟩, ⟨56, true, (326019/1000000)⟩, ⟨45, true, (320041/1000000)⟩, ⟨379, true, (26337/200000)⟩, ⟨234, true, (143313/1000000)⟩, ⟨346, true, (154717/1000000)⟩, ⟨356, true, (191/1250)⟩, ⟨345, true, (62747/500000)⟩, ⟨358, true, (28413/200000)⟩, ⟨38, true, (12907/125000)⟩, ⟨489, true, (330899/1000000)⟩, ⟨139, true, (388643/1000000)⟩, ⟨167, true, (6039/40000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨158, false, (5272257893/6300100000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 32, 34, 38, 39, 47, 48, 49, 54, 56, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [42, 53, 58, 8, 28, 37, 62], ⟨367, true, (52099/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 36, 57, 14, 32, 37, 38], ⟨378, true, (29841/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 55, 57, 9, 66, 38, 36], ⟨137, true, (93489/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [43, 56, 58, 10, 22, 57, 17], ⟨167, true, (75543/500000)⟩⟩, ⟨.polynomial 73, [37, 47], ⟨148, true, (114849/500000)⟩⟩, ⟨.polynomial 51, [8, 80, 72], ⟨25, true, (52171/125000)⟩⟩, ⟨.polynomial 52, [82, 78, 16], ⟨48, true, (338847/1000000)⟩⟩, ⟨.polynomial 55, [12, 75, 36], ⟨235, true, (93339/250000)⟩⟩]
def state75 : List Endpoint := [⟨235, true, (93339/250000)⟩, ⟨48, true, (338847/1000000)⟩, ⟨25, true, (52171/125000)⟩, ⟨148, true, (114849/500000)⟩, ⟨167, true, (75543/500000)⟩, ⟨137, true, (93489/250000)⟩, ⟨378, true, (29841/200000)⟩, ⟨367, true, (52099/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 56, [13, 74, 7], ⟨237, true, (162377/500000)⟩⟩, ⟨.polynomial 58, [18, 35, 64], ⟨359, true, (368669/1000000)⟩⟩, ⟨.polynomial 60, [73, 72, 24], ⟨139, true, (194483/500000)⟩⟩, ⟨.polynomial 61, [70, 69, 23], ⟨149, true, (310369/1000000)⟩⟩, ⟨.polynomial 62, [20, 70, 65], ⟨489, true, (165479/500000)⟩⟩, ⟨.polynomial 63, [26, 69, 9], ⟨156, true, (337933/1000000)⟩⟩, ⟨.polynomial 2, [93, 88, 8, 46, 65], ⟨28, true, (30701/250000)⟩⟩, ⟨.polynomial 4, [89, 88, 33, 37, 63], ⟨15, true, (123109/1000000)⟩⟩]
def state76 : List Endpoint := [⟨15, true, (123109/1000000)⟩, ⟨28, true, (30701/250000)⟩, ⟨156, true, (337933/1000000)⟩, ⟨489, true, (165479/500000)⟩, ⟨149, true, (310369/1000000)⟩, ⟨139, true, (194483/500000)⟩, ⟨359, true, (368669/1000000)⟩, ⟨237, true, (162377/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 6, [95, 47, 93, 87, 63], ⟨38, true, (5163/50000)⟩⟩, ⟨.polynomial 7, [47, 53, 82, 81, 34], ⟨358, true, (142087/1000000)⟩⟩, ⟨.polynomial 76, [45, 78, 38, 83, 57], ⟨248, true, (72861/500000)⟩⟩, ⟨.polynomial 77, [96, 79, 44, 1, 68], ⟨345, true, (125517/1000000)⟩⟩, ⟨.polynomial 88, [4, 29, 95, 84, 71], ⟨157, true, (93859/1000000)⟩⟩, ⟨.polynomial 92, [98, 77, 96, 50, 27], ⟨357, true, (35999/250000)⟩⟩, ⟨.polynomial 78, [97, 33, 96, 78, 28], ⟨578, true, (39561/250000)⟩⟩, ⟨.polynomial 93, [47, 60, 95, 52, 46], ⟨36, true, (113071/1000000)⟩⟩]
def state77 : List Endpoint := [⟨36, true, (113071/1000000)⟩, ⟨578, true, (39561/250000)⟩, ⟨357, true, (35999/250000)⟩, ⟨157, true, (93859/1000000)⟩, ⟨345, true, (125517/1000000)⟩, ⟨248, true, (72861/500000)⟩, ⟨358, true, (142087/1000000)⟩, ⟨38, true, (5163/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 15, [48, 78, 96, 10, 47], ⟨16, true, (67487/500000)⟩⟩, ⟨.polynomial 66, [82, 1, 14, 49, 15, 0, 41], ⟨69, true, (106967/500000)⟩⟩, ⟨.polynomial 67, [82, 9, 25, 100, 4, 98, 41], ⟨356, true, (30563/200000)⟩⟩, ⟨.polynomial 22, [8, 89, 14, 32, 96, 64, 72], ⟨346, true, (77371/500000)⟩⟩, ⟨.polynomial 69, [107, 14, 20, 3, 22, 91, 79], ⟨126, true, (27527/200000)⟩⟩, ⟨.polynomial 80, [108, 40, 21, 101, 23, 66, 80], ⟨268, true, (23903/200000)⟩⟩, ⟨.polynomial 82, [25, 92, 66, 34, 95, 44, 47], ⟨689, true, (204959/1000000)⟩⟩, ⟨.polynomial 30, [95, 84, 67, 86, 13, 43, 72], ⟨379, true, (131699/1000000)⟩⟩]
def state78 : List Endpoint := [⟨379, true, (131699/1000000)⟩, ⟨689, true, (204959/1000000)⟩, ⟨268, true, (23903/200000)⟩, ⟨126, true, (27527/200000)⟩, ⟨346, true, (77371/500000)⟩, ⟨356, true, (30563/200000)⟩, ⟨69, true, (106967/500000)⟩, ⟨16, true, (67487/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨379, true, (131699/1000000)⟩, ⟨689, true, (204959/1000000)⟩, ⟨268, true, (23903/200000)⟩, ⟨126, true, (27527/200000)⟩, ⟨346, true, (77371/500000)⟩, ⟨356, true, (30563/200000)⟩, ⟨69, true, (106967/500000)⟩, ⟨36, true, (113071/1000000)⟩, ⟨578, true, (39561/250000)⟩, ⟨357, true, (35999/250000)⟩, ⟨157, true, (93859/1000000)⟩, ⟨345, true, (125517/1000000)⟩, ⟨358, true, (142087/1000000)⟩, ⟨15, true, (123109/1000000)⟩, ⟨28, true, (30701/250000)⟩, ⟨489, true, (165479/500000)⟩, ⟨149, true, (310369/1000000)⟩, ⟨139, true, (194483/500000)⟩, ⟨237, true, (162377/500000)⟩, ⟨48, true, (338847/1000000)⟩, ⟨25, true, (52171/125000)⟩, ⟨167, true, (75543/500000)⟩, ⟨137, true, (93489/250000)⟩, ⟨378, true, (29841/200000)⟩, ⟨367, true, (52099/500000)⟩, ⟨279, true, (31149/200000)⟩, ⟨78, true, (384293/1000000)⟩, ⟨27, true, (28921/125000)⟩, ⟨56, false, (273453/500000)⟩, ⟨89, true, (7991/15625)⟩, ⟨56, true, (326019/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨145, false, (14384943/25100000)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 38, 53, 56, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 31, [30, 45, 48, 29, 66, 1, 35], ⟨67, true, (140189/1000000)⟩⟩, ⟨.polynomial 84, [8, 0, 25], ⟨37, true, (178729/500000)⟩⟩, ⟨.polynomial 34, [68, 1, 50], ⟨56, true, (326189/1000000)⟩⟩, ⟨.polynomial 89, [0, 44, 66], ⟨568, false, (228653/500000)⟩⟩, ⟨.polynomial 85, [67, 10, 5], ⟨89, true, (511893/1000000)⟩⟩, ⟨.polynomial 90, [58, 56, 15], ⟨145, true, (279859/1000000)⟩⟩, ⟨.polynomial 91, [16, 54, 27], ⟨156, true, (67589/200000)⟩⟩, ⟨.polynomial 49, [1], ⟨134, false, (720141/1000000)⟩⟩]
def state79 : List Endpoint := [⟨134, false, (720141/1000000)⟩, ⟨156, true, (67589/200000)⟩, ⟨145, true, (279859/1000000)⟩, ⟨89, true, (511893/1000000)⟩, ⟨568, false, (228653/500000)⟩, ⟨56, true, (326189/1000000)⟩, ⟨37, true, (178729/500000)⟩, ⟨67, true, (140189/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 50, [19], ⟨135, false, (874483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [53, 67, 75, 36, 23, 50], ⟨78, false, (62367/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 15, 7, 17, 74, 27, 59], ⟨169, true, (25393/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [54, 20, 77, 9, 24, 67], ⟨157, true, (93861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 21, 78, 10, 76, 29, 61], ⟨179, true, (124403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [46, 37, 12, 20, 78, 25, 21], ⟨568, true, (29577/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [56, 68, 20, 21, 33, 71, 29], ⟨468, true, (152913/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [57, 69, 21, 22, 41, 38, 60], ⟨678, true, (70043/500000)⟩⟩]
def state80 : List Endpoint := [⟨678, true, (70043/500000)⟩, ⟨468, true, (152913/1000000)⟩, ⟨568, true, (29577/125000)⟩, ⟨179, true, (124403/1000000)⟩, ⟨157, true, (93861/1000000)⟩, ⟨169, true, (25393/125000)⟩, ⟨78, false, (62367/100000)⟩, ⟨135, false, (874483/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [44, 64, 15, 82, 84, 21], ⟨357, true, (71999/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [45, 65, 16, 83, 36, 69, 2], ⟨478, true, (144993/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [46, 66, 17, 84, 83, 4], ⟨578, true, (19781/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [60, 5, 82, 16, 60], ⟨56, false, (546879/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 4, 83, 19, 90, 38, 82], ⟨236, true, (63779/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [60, 67, 23, 24, 81, 37, 36], ⟨469, true, (356663/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [61, 68, 24, 25, 47, 9, 67], ⟨679, true, (52263/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 16, 78, 28, 57, 61], ⟨456, false, (204467/500000)⟩⟩]
def state81 : List Endpoint := [⟨456, false, (204467/500000)⟩, ⟨679, true, (52263/500000)⟩, ⟨469, true, (356663/1000000)⟩, ⟨236, true, (63779/500000)⟩, ⟨56, false, (546879/1000000)⟩, ⟨578, true, (19781/125000)⟩, ⟨478, true, (144993/1000000)⟩, ⟨357, true, (71999/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨456, false, (204467/500000)⟩, ⟨679, true, (52263/500000)⟩, ⟨469, true, (356663/1000000)⟩, ⟨236, true, (63779/500000)⟩, ⟨56, false, (546879/1000000)⟩, ⟨578, true, (19781/125000)⟩, ⟨478, true, (144993/1000000)⟩, ⟨357, true, (71999/500000)⟩, ⟨468, true, (152913/1000000)⟩, ⟨568, true, (29577/125000)⟩, ⟨179, true, (124403/1000000)⟩, ⟨157, true, (93861/1000000)⟩, ⟨169, true, (25393/125000)⟩, ⟨78, false, (62367/100000)⟩, ⟨135, false, (874483/1000000)⟩, ⟨134, false, (720141/1000000)⟩, ⟨156, true, (67589/200000)⟩, ⟨89, true, (511893/1000000)⟩, ⟨568, false, (228653/500000)⟩, ⟨56, true, (326189/1000000)⟩, ⟨379, true, (131699/1000000)⟩, ⟨346, true, (77371/500000)⟩, ⟨356, true, (30563/200000)⟩, ⟨358, true, (142087/1000000)⟩, ⟨489, true, (165479/500000)⟩, ⟨25, true, (52171/125000)⟩, ⟨137, true, (93489/250000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨589, false, (21783159059/31500500000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨149, false, (622237643983/1100000000000)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 28, 29, 36, 39, 44, 46, 55, 56, 59, 60, 61, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 11, 26, 7, 59, 25, 58], ⟨27, true, (231709/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [31, 37, 42, 7, 22, 29, 45], ⟨367, true, (104201/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [31, 38, 40, 7, 18, 39, 14], ⟨167, true, (151147/1000000)⟩⟩, ⟨.polynomial 73, [27, 34], ⟨148, true, (229739/1000000)⟩⟩, ⟨.polynomial 51, [3, 59, 52], ⟨25, true, (417709/1000000)⟩⟩, ⟨.polynomial 52, [61, 58, 13], ⟨48, true, (338913/1000000)⟩⟩, ⟨.polynomial 55, [9, 55, 28], ⟨235, true, (373373/1000000)⟩⟩, ⟨.polynomial 58, [14, 27, 45], ⟨359, true, (368697/1000000)⟩⟩]
def state82 : List Endpoint := [⟨359, true, (368697/1000000)⟩, ⟨235, true, (373373/1000000)⟩, ⟨48, true, (338913/1000000)⟩, ⟨25, true, (417709/1000000)⟩, ⟨148, true, (229739/1000000)⟩, ⟨167, true, (151147/1000000)⟩, ⟨367, true, (104201/1000000)⟩, ⟨27, true, (231709/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 60, [53, 52, 20], ⟨139, true, (48643/125000)⟩⟩, ⟨.polynomial 61, [51, 50, 19], ⟨149, true, (310403/1000000)⟩⟩, ⟨.polynomial 62, [16, 51, 46], ⟨489, true, (330993/1000000)⟩⟩, ⟨.polynomial 63, [22, 50, 8], ⟨156, true, (42251/125000)⟩⟩, ⟨.polynomial 64, [51, 50, 13], ⟨569, true, (145263/500000)⟩⟩, ⟨.polynomial 6, [72, 36, 70, 65, 46], ⟨38, true, (103263/1000000)⟩⟩, ⟨.polynomial 92, [71, 53, 69, 36, 18], ⟨357, true, (28801/200000)⟩⟩, ⟨.polynomial 93, [34, 43, 68, 37, 33], ⟨36, true, (113159/1000000)⟩⟩]
def state83 : List Endpoint := [⟨36, true, (113159/1000000)⟩, ⟨357, true, (28801/200000)⟩, ⟨38, true, (103263/1000000)⟩, ⟨569, true, (145263/500000)⟩, ⟨156, true, (42251/125000)⟩, ⟨489, true, (330993/1000000)⟩, ⟨149, true, (310403/1000000)⟩, ⟨139, true, (48643/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 15, [35, 53, 69, 4, 34], ⟨16, true, (67537/500000)⟩⟩, ⟨.polynomial 79, [68, 4, 66, 19, 17], ⟨269, true, (9199/62500)⟩⟩, ⟨.polynomial 66, [58, 2, 9, 37, 10, 1, 32], ⟨69, true, (214137/1000000)⟩⟩, ⟨.polynomial 67, [58, 5, 17, 73, 4, 72, 32], ⟨356, true, (152823/1000000)⟩⟩, ⟨.polynomial 69, [79, 8, 13, 3, 15, 65, 55], ⟨126, true, (34431/250000)⟩⟩, ⟨.polynomial 80, [80, 30, 14, 74, 16, 49, 56], ⟨268, true, (29891/250000)⟩⟩, ⟨.polynomial 82, [18, 66, 49, 24, 69, 34, 37], ⟨689, true, (25627/125000)⟩⟩, ⟨.polynomial 31, [42, 59, 62, 40, 78, 0, 52], ⟨67, true, (70141/500000)⟩⟩]
def state84 : List Endpoint := [⟨67, true, (70141/500000)⟩, ⟨689, true, (25627/125000)⟩, ⟨268, true, (29891/250000)⟩, ⟨126, true, (34431/250000)⟩, ⟨356, true, (152823/1000000)⟩, ⟨69, true, (214137/1000000)⟩, ⟨269, true, (9199/62500)⟩, ⟨16, true, (67537/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨67, true, (70141/500000)⟩, ⟨689, true, (25627/125000)⟩, ⟨268, true, (29891/250000)⟩, ⟨126, true, (34431/250000)⟩, ⟨356, true, (152823/1000000)⟩, ⟨69, true, (214137/1000000)⟩, ⟨269, true, (9199/62500)⟩, ⟨16, true, (67537/500000)⟩, ⟨36, true, (113159/1000000)⟩, ⟨569, true, (145263/500000)⟩, ⟨489, true, (330993/1000000)⟩, ⟨149, true, (310403/1000000)⟩, ⟨48, true, (338913/1000000)⟩, ⟨236, true, (63779/500000)⟩, ⟨56, false, (546879/1000000)⟩, ⟨489, false, (43840699521/63001000000)⟩, ⟨128, false, (13102200581/15750250000)⟩, ⟨39, false, (52334999539/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 18, 27, 28, 54, 56, 58, 60, 61, 63, 65, 66, 67, 68, 70, 71, 73, 74, 77, 78, 79] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 36, [7, 29, 19], ⟨18, true, (160537/500000)⟩⟩, ⟨.polynomial 38, [14, 28, 5], ⟨235, true, (373381/1000000)⟩⟩, ⟨.polynomial 87, [4, 8, 3], ⟨289, true, (117941/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [20, 27, 8, 11, 15, 29, 13], ⟨468, true, (3059/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [18, 24, 4, 35, 16, 27, 0], ⟨478, true, (145013/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [21, 24, 7, 8, 33, 16, 15], ⟨469, true, (44587/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [21, 24, 27, 1, 34, 3], ⟨279, true, (77899/500000)⟩⟩]
def state85 : List Endpoint := [⟨279, true, (77899/500000)⟩, ⟨469, true, (44587/125000)⟩, ⟨478, true, (145013/1000000)⟩, ⟨468, true, (3059/20000)⟩, ⟨289, true, (117941/250000)⟩, ⟨235, true, (373381/1000000)⟩, ⟨18, true, (160537/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-160537/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[1]), ((-373381/1000000),[])]
def factor2 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-310403/1000000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-145263/500000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-77899/500000),[])]
def factor6 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-44587/125000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (160537/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((160537/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (373381/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((373381/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨149, true, (310403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((310403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (145263/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((145263/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (77899/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((77899/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (44587/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((44587/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(555421/1000000)), ((31/251),(251557/500000)), ((248443/500000),(220/251)), ((23343/55000),(220/251)), ((233003/500000),(220/251)), ((444579/1000000),(220/251)), ((145329/500000),(35161/50000)), ((43301/200000),(56949/100000)), ((6639/25000),(365241/500000)), ((522851/1000000),(220/251)), ((1419/2000),1), ((31/251),(6439/12500)), ((31/251),(505687/1000000)), ((372393/500000),1)]

def box0 : Box := [((31/251),(555421/1000000)), ((31/251),(251557/500000)), ((248443/500000),(220/251)), ((23343/55000),(220/251)), ((233003/500000),(220/251)), ((444579/1000000),(220/251)), ((290637/1000000),(35161/50000)), ((43301/200000),(14239/25000)), ((6639/25000),(365241/500000)), ((261411/500000),(220/251)), ((709459/1000000),1), ((31/251),(128801/250000)), ((31/251),(505687/1000000)), ((372393/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(555421/1000000)⟩, ⟨0,5,true,(444579/1000000)⟩, ⟨1,1,false,(251557/500000)⟩, ⟨1,2,true,(248443/500000)⟩, ⟨2,4,true,(233003/500000)⟩, ⟨3,13,true,(372393/500000)⟩, ⟨4,12,false,(505687/1000000)⟩, ⟨5,8,true,(6639/25000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,9,true,(522851/1000000)⟩, ⟨7,6,true,(145329/500000)⟩, ⟨8,7,false,(56949/100000)⟩, ⟨9,10,true,(1419/2000)⟩, ⟨9,11,false,(6439/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  exact coordinate_bounds p hbox hs hstate85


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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmmpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmmpmmmpm
