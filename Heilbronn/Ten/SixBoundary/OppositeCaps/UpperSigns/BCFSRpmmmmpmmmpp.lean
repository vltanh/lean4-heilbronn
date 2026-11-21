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

/-! The scalar contradiction of the BC/FS route Rpmmmmpmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (52778314233/63001000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52778314233/63001000000)⟩, ⟨28, false, (139941631/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106928517/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4737129188943/11000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (52778314233/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52778314233/63001000000))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (4737129188943/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmmpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-4737129188943/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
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
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 8 3 4 1 7
def clause : Clause := [[(-1,[134, 578]), (-1,[147, 358]), (-1,[137, 458]), (1,[347, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 0 5 6 8
def clause : Clause := [[(-1,[56, 789]), (1,[568, 79]), (-1,[68, 579]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨8,0,4,6,9⟩
def clause : Clause := [[(-1,[48, 689]), (-1,[68, 489]), (1,[89, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 4 6 0 1 8 9
def clause : Clause := [[(-1,[18, 469]), (-1,[189, 46]), (1,[89, 146]), (-1,[19, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,5)
def clause : Clause := [[(-1,[34]), (-1,[45]), (1,[35]), (1,[345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (1,[179, 689]), (-1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.2
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 75, 68], ⟨568, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [14, 69, 22], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [87, 78, 84, 83, 21], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [88, 76, 86, 83, 19], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [85, 72, 84, 79, 18], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [84, 75, 82, 81, 19], ⟨14, true, (29603/250000)⟩⟩, ⟨.polynomial 6, [79, 75, 78, 76, 19], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [82, 74, 79, 75, 21], ⟨69, true, (230777/1000000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (230777/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨14, true, (29603/250000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨69, false, (100899/200000)⟩, ⟨568, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 64, 90, 67, 19], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [62, 55, 60, 59, 16], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [4, 48, 87, 50, 25], ⟨148, true, (32193/250000)⟩⟩, ⟨.polynomial 11, [92, 40, 4, 60, 17], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 12, [85, 49, 0, 50, 27], ⟨589, true, (107893/1000000)⟩⟩, ⟨.polynomial 13, [10, 42, 82, 63, 18], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 14, [84, 49, 83, 3, 14], ⟨14, true, (130169/1000000)⟩⟩, ⟨.polynomial 15, [93, 36, 83, 49, 13], ⟨468, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨468, true, (102863/1000000)⟩, ⟨14, true, (130169/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨589, true, (107893/1000000)⟩, ⟨59, true, (53249/500000)⟩, ⟨148, true, (32193/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨29, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [91, 41, 84, 47, 15], ⟨16, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [13, 58, 84, 81, 25], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 18, [95, 5, 85, 56, 32], ⟨489, true, (5399/50000)⟩⟩, ⟨.polynomial 19, [92, 40, 87, 6, 32], ⟨568, true, (232357/1000000)⟩⟩, ⟨.polynomial 20, [84, 1, 74, 71, 24], ⟨248, true, (27023/250000)⟩⟩, ⟨.polynomial 21, [84, 41, 75, 63, 25], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 22, [84, 96, 58, 105, 82, 8, 37], ⟨127, true, (139251/1000000)⟩⟩, ⟨.polynomial 23, [50, 5, 66, 96, 72, 91, 36], ⟨356, true, (137139/1000000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (137139/1000000)⟩, ⟨127, true, (139251/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨248, true, (27023/250000)⟩, ⟨568, true, (232357/1000000)⟩, ⟨489, true, (5399/50000)⟩, ⟨38, true, (53249/500000)⟩, ⟨16, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [3, 67, 5, 90, 83, 68, 32], ⟨346, true, (48281/500000)⟩⟩, ⟨.polynomial 25, [108, 61, 82, 10, 99, 87, 28], ⟨27, true, (13607/100000)⟩⟩, ⟨.polynomial 26, [46, 78, 67, 62, 68, 15, 28], ⟨378, true, (136181/1000000)⟩⟩, ⟨.polynomial 27, [97, 59, 94, 63, 96, 60, 27], ⟨47, true, (71839/500000)⟩⟩, ⟨.polynomial 28, [96, 54, 49, 102, 95, 56, 26], ⟨578, true, (196509/1000000)⟩⟩, ⟨.polynomial 29, [81, 0, 65, 19, 76, 67, 30], ⟨347, true, (143441/1000000)⟩⟩, ⟨.polynomial 30, [68, 101, 103, 66, 107, 60, 45], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 31, [27, 53, 98, 86, 22, 54, 39], ⟨67, true, (11943/125000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (11943/125000)⟩, ⟨178, true, (71839/500000)⟩, ⟨347, true, (143441/1000000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨47, true, (71839/500000)⟩, ⟨378, true, (136181/1000000)⟩, ⟨27, true, (13607/100000)⟩, ⟨346, true, (48281/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (11943/125000)⟩, ⟨178, true, (71839/500000)⟩, ⟨347, true, (143441/1000000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨47, true, (71839/500000)⟩, ⟨378, true, (136181/1000000)⟩, ⟨27, true, (13607/100000)⟩, ⟨346, true, (48281/500000)⟩, ⟨356, true, (137139/1000000)⟩, ⟨127, true, (139251/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨248, true, (27023/250000)⟩, ⟨568, true, (232357/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨16, true, (102863/1000000)⟩, ⟨468, true, (102863/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨358, true, (2259/20000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨568, false, (100899/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52778314233/63001000000)⟩, ⟨28, false, (139941631/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106928517/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4737129188943/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 22, 24, 27, 28, 31, 32, 34, 35, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 74, 75, 77, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 110, 113, 114, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 0, 78, 56, 13, 43, 33], ⟨678, true, (3039/31250)⟩⟩, ⟨.polynomial 33, [81, 38, 76, 42, 79, 39, 22], ⟨79, true, (196509/1000000)⟩⟩, ⟨.polynomial 34, [8, 81, 67], ⟨25, true, (32207/100000)⟩⟩, ⟨.polynomial 35, [22, 3, 59], ⟨37, true, (291783/1000000)⟩⟩, ⟨.polynomial 36, [8, 83, 56], ⟨45, true, (164839/500000)⟩⟩, ⟨.polynomial 37, [86, 80, 20], ⟨48, true, (288863/1000000)⟩⟩, ⟨.polynomial 38, [85, 6, 49], ⟨56, true, (35193/125000)⟩⟩, ⟨.polynomial 39, [39, 82, 19], ⟨56, false, (275569/500000)⟩⟩]
def state4 : List Endpoint := [⟨56, false, (275569/500000)⟩, ⟨56, true, (35193/125000)⟩, ⟨48, true, (288863/1000000)⟩, ⟨45, true, (164839/500000)⟩, ⟨37, true, (291783/1000000)⟩, ⟨25, true, (32207/100000)⟩, ⟨79, true, (196509/1000000)⟩, ⟨678, true, (3039/31250)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [87, 40, 11], ⟨78, false, (293493/500000)⟩⟩, ⟨.polynomial 41, [23, 84, 49], ⟨18, true, (288863/1000000)⟩⟩, ⟨.polynomial 42, [10, 85, 9], ⟨78, true, (8931/31250)⟩⟩, ⟨.polynomial 43, [86, 29, 42], ⟨689, false, (276359/500000)⟩⟩, ⟨.polynomial 44, [85, 78, 20], ⟨235, true, (323139/1000000)⟩⟩, ⟨.polynomial 45, [78, 22, 58], ⟨125, true, (325251/1000000)⟩⟩, ⟨.polynomial 46, [79, 24, 55], ⟨259, true, (317143/1000000)⟩⟩, ⟨.polynomial 47, [17, 69, 62], ⟨349, true, (329441/1000000)⟩⟩]
def state5 : List Endpoint := [⟨349, true, (329441/1000000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨125, true, (325251/1000000)⟩, ⟨235, true, (323139/1000000)⟩, ⟨689, false, (276359/500000)⟩, ⟨78, true, (8931/31250)⟩, ⟨18, true, (288863/1000000)⟩, ⟨78, false, (293493/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [21, 70, 53], ⟨389, true, (322181/1000000)⟩⟩, ⟨.polynomial 49, [18, 56, 54], ⟨189, true, (164839/500000)⟩⟩, ⟨.polynomial 50, [17, 56, 55], ⟨689, true, (17703/62500)⟩⟩, ⟨.polynomial 51, [61, 11], ⟨59, true, (128689/1000000)⟩⟩, ⟨.polynomial 52, [62, 8], ⟨589, true, (64129/500000)⟩⟩, ⟨.polynomial 53, [74], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 54, [81], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [59, 88, 102, 29, 107, 56], ⟨37, false, (627687/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, true, (64129/500000)⟩, ⟨59, true, (128689/1000000)⟩, ⟨689, true, (17703/62500)⟩, ⟨189, true, (164839/500000)⟩, ⟨389, true, (322181/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 89, 103, 30, 106, 11], ⟨357, true, (34273/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [59, 32, 106, 44, 102, 82, 74], ⟨167, true, (7103/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 1, 105, 22, 20, 86, 77], ⟨478, true, (61817/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 83, 27, 46, 21, 87, 0], ⟨468, true, (63529/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [20, 71, 28, 107, 110, 36], ⟨357, true, (140247/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [21, 72, 29, 108, 23, 80, 1], ⟨478, true, (131797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [62, 42, 105, 23, 10, 104], ⟨69, true, (118289/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 43, 106, 24, 107, 75, 13], ⟨169, true, (2641/15625)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (2641/15625)⟩, ⟨69, true, (118289/500000)⟩, ⟨478, true, (131797/1000000)⟩, ⟨357, true, (140247/1000000)⟩, ⟨468, true, (63529/500000)⟩, ⟨478, true, (61817/500000)⟩, ⟨167, true, (7103/62500)⟩, ⟨357, true, (34273/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [64, 44, 107, 25, 63, 11], ⟨689, false, (244171/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 36, 22, 112, 109, 77, 15], ⟨179, true, (3691/31250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [25, 33, 109, 34, 118, 106, 105], ⟨236, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 16, 4, 110, 67, 15], ⟨56, false, (7603/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [67, 17, 5, 111, 67], ⟨69, false, (500247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [68, 18, 6, 112, 57, 100], ⟨268, true, (106999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [69, 19, 7, 113, 33, 89, 88], ⟨456, true, (42371/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [70, 76, 37, 28, 34, 90, 89], ⟨457, true, (3691/31250)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (3691/31250)⟩, ⟨456, true, (42371/250000)⟩, ⟨268, true, (106999/1000000)⟩, ⟨69, false, (500247/1000000)⟩, ⟨56, false, (7603/15625)⟩, ⟨236, true, (122469/1000000)⟩, ⟨179, true, (3691/31250)⟩, ⟨689, false, (244171/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨457, true, (3691/31250)⟩, ⟨456, true, (42371/250000)⟩, ⟨268, true, (106999/1000000)⟩, ⟨69, false, (500247/1000000)⟩, ⟨56, false, (7603/15625)⟩, ⟨236, true, (122469/1000000)⟩, ⟨179, true, (3691/31250)⟩, ⟨689, false, (244171/500000)⟩, ⟨169, true, (2641/15625)⟩, ⟨478, true, (131797/1000000)⟩, ⟨357, true, (140247/1000000)⟩, ⟨468, true, (63529/500000)⟩, ⟨167, true, (7103/62500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (128689/1000000)⟩, ⟨689, true, (17703/62500)⟩, ⟨389, true, (322181/1000000)⟩, ⟨349, true, (329441/1000000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨125, true, (325251/1000000)⟩, ⟨18, true, (288863/1000000)⟩, ⟨78, false, (293493/500000)⟩, ⟨56, true, (35193/125000)⟩, ⟨48, true, (288863/1000000)⟩, ⟨25, true, (32207/100000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (71839/500000)⟩, ⟨356, true, (137139/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨248, true, (27023/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (139941631/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (106928517/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (4737129188943/11000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 17, 18, 20, 21, 23, 24, 25, 26, 30, 31, 33, 34, 37, 41, 44, 48, 50, 51, 53, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 118, 119, 121, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [41, 1, 73, 76, 77, 20], ⟨126, true, (50941/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [42, 2, 74, 77, 75, 20], ⟨269, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [42, 59, 0, 78, 80, 69, 19], ⟨368, true, (117317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [43, 59, 32, 78, 81, 70, 20], ⟨378, true, (165951/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [43, 53, 6, 3, 79, 62, 13], ⟨467, true, (118523/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [43, 21, 3, 7, 91, 26, 86], ⟨16, true, (61727/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [43, 61, 71, 34, 93, 31, 92], ⟨26, true, (23461/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [44, 61, 71, 17, 94, 32, 93], ⟨27, true, (41479/250000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (41479/250000)⟩, ⟨26, true, (23461/200000)⟩, ⟨16, true, (61727/500000)⟩, ⟨467, true, (118523/1000000)⟩, ⟨378, true, (165951/1000000)⟩, ⟨368, true, (117317/1000000)⟩, ⟨269, true, (34071/250000)⟩, ⟨126, true, (50941/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [44, 16, 70, 73, 76, 26], ⟨346, true, (101821/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [45, 17, 71, 74, 46, 62], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 64, 68, 10, 94, 33, 4], ⟨67, true, (25963/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [45, 17, 67, 69, 35, 32, 90], ⟨78, true, (355033/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 18, 68, 70, 23, 61, 28], ⟨678, true, (131137/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 25, 65, 67, 82, 81, 4], ⟨347, true, (7689/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [21, 61, 62, 1, 8, 35, 95], ⟨17, true, (136099/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [22, 62, 63, 2, 13, 85], ⟨279, true, (158119/1000000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (158119/1000000)⟩, ⟨17, true, (136099/1000000)⟩, ⟨347, true, (7689/50000)⟩, ⟨678, true, (131137/1000000)⟩, ⟨78, true, (355033/1000000)⟩, ⟨67, true, (25963/200000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨346, true, (101821/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [9, 100, 92], ⟨24, true, (60661/200000)⟩⟩, ⟨.polynomial 56, [9, 100, 89], ⟨25, true, (87979/250000)⟩⟩, ⟨.polynomial 57, [45, 101, 18], ⟨45, true, (35479/100000)⟩⟩, ⟨.polynomial 58, [103, 99, 30], ⟨48, true, (156529/500000)⟩⟩, ⟨.polynomial 59, [103, 9, 72], ⟨56, true, (63163/200000)⟩⟩, ⟨.polynomial 0, [64, 0, 101], ⟨568, false, (2923/6250)⟩⟩, ⟨.polynomial 60, [16, 102, 71], ⟨18, true, (154727/500000)⟩⟩, ⟨.polynomial 61, [28, 94, 86], ⟨237, true, (308469/1000000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (308469/1000000)⟩, ⟨18, true, (154727/500000)⟩, ⟨568, false, (2923/6250)⟩, ⟨56, true, (63163/200000)⟩, ⟨48, true, (156529/500000)⟩, ⟨45, true, (35479/100000)⟩, ⟨25, true, (87979/250000)⟩, ⟨24, true, (60661/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [29, 22, 86], ⟨239, true, (351753/1000000)⟩⟩, ⟨.polynomial 63, [101, 98, 26], ⟨245, true, (88871/250000)⟩⟩, ⟨.polynomial 64, [102, 97, 21], ⟨247, true, (304523/1000000)⟩⟩, ⟨.polynomial 65, [99, 11, 77], ⟨259, true, (344119/1000000)⟩⟩, ⟨.polynomial 66, [14, 89, 84], ⟨349, true, (16989/50000)⟩⟩, ⟨.polynomial 67, [39, 90, 79], ⟨359, true, (326247/1000000)⟩⟩, ⟨.polynomial 68, [95, 93, 42], ⟨137, true, (4682/15625)⟩⟩, ⟨.polynomial 69, [96, 28, 80], ⟨138, true, (303317/1000000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (303317/1000000)⟩, ⟨137, true, (4682/15625)⟩, ⟨359, true, (326247/1000000)⟩, ⟨349, true, (16989/50000)⟩, ⟨259, true, (344119/1000000)⟩, ⟨247, true, (304523/1000000)⟩, ⟨245, true, (88871/250000)⟩, ⟨239, true, (351753/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨138, true, (303317/1000000)⟩, ⟨137, true, (4682/15625)⟩, ⟨359, true, (326247/1000000)⟩, ⟨349, true, (16989/50000)⟩, ⟨259, true, (344119/1000000)⟩, ⟨247, true, (304523/1000000)⟩, ⟨245, true, (88871/250000)⟩, ⟨239, true, (351753/1000000)⟩, ⟨237, true, (308469/1000000)⟩, ⟨18, true, (154727/500000)⟩, ⟨568, false, (2923/6250)⟩, ⟨56, true, (63163/200000)⟩, ⟨48, true, (156529/500000)⟩, ⟨45, true, (35479/100000)⟩, ⟨25, true, (87979/250000)⟩, ⟨24, true, (60661/200000)⟩, ⟨279, true, (158119/1000000)⟩, ⟨17, true, (136099/1000000)⟩, ⟨678, true, (131137/1000000)⟩, ⟨78, true, (355033/1000000)⟩, ⟨67, true, (25963/200000)⟩, ⟨26, true, (23461/200000)⟩, ⟨467, true, (118523/1000000)⟩, ⟨378, true, (165951/1000000)⟩, ⟨368, true, (117317/1000000)⟩, ⟨457, true, (3691/31250)⟩, ⟨69, false, (500247/1000000)⟩, ⟨56, false, (7603/15625)⟩, ⟨236, true, (122469/1000000)⟩, ⟨179, true, (3691/31250)⟩, ⟨689, false, (244171/500000)⟩, ⟨478, true, (131797/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨59, true, (128689/1000000)⟩, ⟨78, false, (293493/500000)⟩, ⟨178, true, (71839/500000)⟩, ⟨248, true, (27023/250000)⟩, ⟨38, true, (53249/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (139941631/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 27, 28, 29, 32, 35, 36, 37, 38, 39, 41, 45, 46, 47, 54, 58, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [23, 65, 53], ⟨389, true, (351951/1000000)⟩⟩, ⟨.polynomial 71, [26, 63, 61], ⟨145, true, (19007/62500)⟩⟩, ⟨.polynomial 72, [24, 63, 56], ⟨469, true, (304523/1000000)⟩⟩, ⟨.polynomial 73, [39, 32, 56], ⟨189, true, (35479/100000)⟩⟩, ⟨.polynomial 74, [22, 58, 57], ⟨689, true, (317137/1000000)⟩⟩, ⟨.polynomial 2, [92, 44, 91, 90, 57], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [93, 88, 20, 44, 56], ⟨28, true, (23279/200000)⟩⟩, ⟨.polynomial 6, [89, 88, 41, 16, 55], ⟨15, true, (119071/1000000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (119071/1000000)⟩, ⟨28, true, (23279/200000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (317137/1000000)⟩, ⟨189, true, (35479/100000)⟩, ⟨469, true, (304523/1000000)⟩, ⟨145, true, (19007/62500)⟩, ⟨389, true, (351951/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [86, 84, 15, 45, 52], ⟨234, true, (23403/200000)⟩⟩, ⟨.polynomial 76, [86, 13, 85, 84, 56], ⟨269, true, (1749/12500)⟩⟩, ⟨.polynomial 9, [81, 10, 80, 79, 43], ⟨358, true, (70737/500000)⟩⟩, ⟨.polynomial 77, [80, 77, 13, 79, 54], ⟨356, true, (137511/1000000)⟩⟩, ⟨.polynomial 78, [3, 76, 18, 82, 44], ⟨248, true, (71801/500000)⟩⟩, ⟨.polynomial 79, [83, 76, 16, 77, 45], ⟨489, true, (131531/1000000)⟩⟩, ⟨.polynomial 80, [99, 78, 27, 3, 63], ⟨345, true, (65451/500000)⟩⟩, ⟨.polynomial 81, [100, 73, 98, 3, 42], ⟨357, true, (79461/500000)⟩⟩]
def state14 : List Endpoint := [⟨357, true, (79461/500000)⟩, ⟨345, true, (65451/500000)⟩, ⟨489, true, (131531/1000000)⟩, ⟨248, true, (71801/500000)⟩, ⟨356, true, (137511/1000000)⟩, ⟨358, true, (70737/500000)⟩, ⟨269, true, (1749/12500)⟩, ⟨234, true, (23403/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [5, 79, 18, 80, 48], ⟨589, true, (2843/20000)⟩⟩, ⟨.polynomial 83, [28, 12, 97, 74, 27], ⟨69, true, (67409/250000)⟩⟩, ⟨.polynomial 17, [11, 17, 97, 96, 62], ⟨38, true, (60187/500000)⟩⟩, ⟨.polynomial 84, [12, 14, 99, 91, 67], ⟨268, true, (115751/1000000)⟩⟩, ⟨.polynomial 85, [32, 15, 100, 6, 68], ⟨468, true, (31807/250000)⟩⟩, ⟨.polynomial 19, [103, 16, 101, 4, 69], ⟨568, true, (66547/250000)⟩⟩, ⟨.polynomial 86, [98, 75, 38, 8, 66], ⟨479, true, (24341/250000)⟩⟩, ⟨.polynomial 87, [13, 76, 95, 77, 53], ⟨279, true, (158811/1000000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (158811/1000000)⟩, ⟨479, true, (24341/250000)⟩, ⟨568, true, (66547/250000)⟩, ⟨468, true, (31807/250000)⟩, ⟨268, true, (115751/1000000)⟩, ⟨38, true, (60187/500000)⟩, ⟨69, true, (67409/250000)⟩, ⟨589, true, (2843/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 88, [102, 6, 23, 45, 31, 104, 68], ⟨36, true, (22607/200000)⟩⟩, ⟨.polynomial 89, [98, 104, 79, 18, 1, 105, 60], ⟨269, true, (153557/1000000)⟩⟩, ⟨.polynomial 90, [84, 7, 93, 108, 10, 106, 61], ⟨356, true, (30841/200000)⟩⟩, ⟨.polynomial 91, [96, 48, 19, 55, 21, 102, 77], ⟨126, true, (24197/200000)⟩⟩, ⟨.polynomial 24, [15, 94, 14, 56, 104, 52, 72], ⟨346, true, (25301/200000)⟩⟩, ⟨.polynomial 92, [38, 26, 25, 113, 110, 8, 77], ⟨146, true, (79329/500000)⟩⟩, ⟨.polynomial 27, [39, 7, 109, 92, 111, 61, 70], ⟨47, true, (154969/1000000)⟩⟩, ⟨.polynomial 93, [109, 8, 30, 36, 38, 62, 75], ⟨347, true, (92751/500000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (92751/500000)⟩, ⟨47, true, (154969/1000000)⟩, ⟨146, true, (79329/500000)⟩, ⟨346, true, (25301/200000)⟩, ⟨126, true, (24197/200000)⟩, ⟨356, true, (30841/200000)⟩, ⟨269, true, (153557/1000000)⟩, ⟨36, true, (22607/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨347, true, (92751/500000)⟩, ⟨47, true, (154969/1000000)⟩, ⟨146, true, (79329/500000)⟩, ⟨346, true, (25301/200000)⟩, ⟨126, true, (24197/200000)⟩, ⟨356, true, (30841/200000)⟩, ⟨269, true, (153557/1000000)⟩, ⟨36, true, (22607/200000)⟩, ⟨279, true, (158811/1000000)⟩, ⟨479, true, (24341/250000)⟩, ⟨568, true, (66547/250000)⟩, ⟨468, true, (31807/250000)⟩, ⟨268, true, (115751/1000000)⟩, ⟨38, true, (60187/500000)⟩, ⟨69, true, (67409/250000)⟩, ⟨357, true, (79461/500000)⟩, ⟨345, true, (65451/500000)⟩, ⟨489, true, (131531/1000000)⟩, ⟨248, true, (71801/500000)⟩, ⟨358, true, (70737/500000)⟩, ⟨15, true, (119071/1000000)⟩, ⟨689, true, (317137/1000000)⟩, ⟨145, true, (19007/62500)⟩, ⟨389, true, (351951/1000000)⟩, ⟨137, true, (4682/15625)⟩, ⟨247, true, (304523/1000000)⟩, ⟨237, true, (308469/1000000)⟩, ⟨18, true, (154727/500000)⟩, ⟨568, false, (2923/6250)⟩, ⟨56, true, (63163/200000)⟩, ⟨45, true, (35479/100000)⟩, ⟨25, true, (87979/250000)⟩, ⟨24, true, (60661/200000)⟩, ⟨17, true, (136099/1000000)⟩, ⟨678, true, (131137/1000000)⟩, ⟨78, true, (355033/1000000)⟩, ⟨67, true, (25963/200000)⟩, ⟨467, true, (118523/1000000)⟩, ⟨457, true, (3691/31250)⟩, ⟨69, false, (500247/1000000)⟩, ⟨56, false, (7603/15625)⟩, ⟨179, true, (3691/31250)⟩, ⟨689, false, (244171/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (139941631/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 24, 27, 30, 31, 33, 37, 40, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 54, 57, 58, 59, 61, 62, 64, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [79, 57, 21, 82, 78, 59, 39], ⟨578, true, (51317/250000)⟩⟩, ⟨.polynomial 94, [65, 25, 20, 63, 71, 62, 44], ⟨178, true, (162331/1000000)⟩⟩, ⟨.polynomial 33, [31, 56, 81, 59, 83, 57, 30], ⟨79, true, (219299/1000000)⟩⟩, ⟨.polynomial 95, [55, 33, 46], ⟨34, false, (165541/200000)⟩⟩, ⟨.polynomial 96, [56, 86, 19], ⟨37, false, (624573/1000000)⟩⟩, ⟨.polynomial 35, [12, 41, 72], ⟨37, true, (6717/20000)⟩⟩, ⟨.polynomial 36, [7, 88, 44], ⟨45, true, (366081/1000000)⟩⟩, ⟨.polynomial 37, [90, 86, 18], ⟨48, true, (78307/250000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (78307/250000)⟩, ⟨45, true, (366081/1000000)⟩, ⟨37, true, (6717/20000)⟩, ⟨37, false, (624573/1000000)⟩, ⟨34, false, (165541/200000)⟩, ⟨79, true, (219299/1000000)⟩, ⟨178, true, (162331/1000000)⟩, ⟨578, true, (51317/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [87, 58, 29], ⟨69, false, (233179/500000)⟩⟩, ⟨.polynomial 97, [6, 59, 63], ⟨78, false, (141049/250000)⟩⟩, ⟨.polynomial 98, [82, 22, 44], ⟨278, true, (21243/62500)⟩⟩, ⟨.polynomial 99, [48, 20, 66], ⟨469, true, (308887/1000000)⟩⟩, ⟨.polynomial 49, [10, 53, 66], ⟨189, true, (373443/1000000)⟩⟩, ⟨.polynomial 51, [71, 53], ⟨59, true, (146293/1000000)⟩⟩, ⟨.polynomial 52, [72, 56], ⟨589, true, (29163/200000)⟩⟩, ⟨.polynomial 53, [37], ⟨134, false, (43493/62500)⟩⟩]
def state18 : List Endpoint := [⟨134, false, (43493/62500)⟩, ⟨589, true, (29163/200000)⟩, ⟨59, true, (146293/1000000)⟩, ⟨189, true, (373443/1000000)⟩, ⟨469, true, (308887/1000000)⟩, ⟨278, true, (21243/62500)⟩, ⟨78, false, (141049/250000)⟩, ⟨69, false, (233179/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 54, [32], ⟨135, false, (434549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [13, 20, 100, 24, 50, 41, 79], ⟨167, true, (24561/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 33, 100, 12, 10, 88, 82], ⟨478, true, (13293/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 34, 101, 13, 39, 88], ⟨157, true, (3809/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 87, 56, 27, 12, 90, 1], ⟨468, true, (66509/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [61, 80, 57, 103, 105, 26], ⟨357, true, (162113/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [62, 81, 58, 104, 14, 86, 1], ⟨478, true, (142739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [74, 33, 102, 52, 73, 8], ⟨689, false, (28263/62500)⟩⟩]
def state19 : List Endpoint := [⟨689, false, (28263/62500)⟩, ⟨478, true, (142739/1000000)⟩, ⟨357, true, (162113/1000000)⟩, ⟨468, true, (66509/500000)⟩, ⟨157, true, (3809/40000)⟩, ⟨478, true, (13293/100000)⟩, ⟨167, true, (24561/200000)⟩, ⟨135, false, (434549/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 23, 59, 106, 104, 84, 11], ⟨179, true, (30689/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 59, 104, 61, 111, 51, 102], ⟨236, true, (128517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [76, 47, 40, 105, 77, 12], ⟨56, false, (90167/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [77, 48, 41, 106, 20, 91, 90], ⟨456, true, (191807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,8, true⟩, [78, 82, 25, 63, 81, 75], ⟨278, false, (623353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [79, 83, 26, 64, 22, 93, 92], ⟨457, true, (4879/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [79, 18, 36, 106, 107, 100, 53], ⟨368, true, (4819/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [80, 40, 39, 56, 108, 101, 54], ⟨378, true, (22871/125000)⟩⟩]
def state20 : List Endpoint := [⟨378, true, (22871/125000)⟩, ⟨368, true, (4819/40000)⟩, ⟨457, true, (4879/40000)⟩, ⟨278, false, (623353/1000000)⟩, ⟨456, true, (191807/1000000)⟩, ⟨56, false, (90167/200000)⟩, ⟨236, true, (128517/1000000)⟩, ⟨179, true, (30689/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨378, true, (22871/125000)⟩, ⟨368, true, (4819/40000)⟩, ⟨457, true, (4879/40000)⟩, ⟨278, false, (623353/1000000)⟩, ⟨456, true, (191807/1000000)⟩, ⟨56, false, (90167/200000)⟩, ⟨236, true, (128517/1000000)⟩, ⟨179, true, (30689/250000)⟩, ⟨689, false, (28263/62500)⟩, ⟨478, true, (142739/1000000)⟩, ⟨357, true, (162113/1000000)⟩, ⟨468, true, (66509/500000)⟩, ⟨157, true, (3809/40000)⟩, ⟨167, true, (24561/200000)⟩, ⟨135, false, (434549/500000)⟩, ⟨134, false, (43493/62500)⟩, ⟨278, true, (21243/62500)⟩, ⟨78, false, (141049/250000)⟩, ⟨69, false, (233179/500000)⟩, ⟨48, true, (78307/250000)⟩, ⟨79, true, (219299/1000000)⟩, ⟨178, true, (162331/1000000)⟩, ⟨578, true, (51317/250000)⟩, ⟨347, true, (92751/500000)⟩, ⟨47, true, (154969/1000000)⟩, ⟨146, true, (79329/500000)⟩, ⟨346, true, (25301/200000)⟩, ⟨126, true, (24197/200000)⟩, ⟨356, true, (30841/200000)⟩, ⟨269, true, (153557/1000000)⟩, ⟨279, true, (158811/1000000)⟩, ⟨268, true, (115751/1000000)⟩, ⟨38, true, (60187/500000)⟩, ⟨345, true, (65451/500000)⟩, ⟨489, true, (131531/1000000)⟩, ⟨248, true, (71801/500000)⟩, ⟨689, true, (317137/1000000)⟩, ⟨137, true, (4682/15625)⟩, ⟨247, true, (304523/1000000)⟩, ⟨18, true, (154727/500000)⟩, ⟨56, true, (63163/200000)⟩, ⟨25, true, (87979/250000)⟩, ⟨24, true, (60661/200000)⟩, ⟨17, true, (136099/1000000)⟩, ⟨678, true, (131137/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 44, 45, 48, 49, 50, 53, 56, 57, 59, 61, 63, 64, 65, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [50, 57, 31, 27, 38, 61, 9], ⟨467, true, (24771/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [4, 45, 32, 72, 85, 44, 40], ⟨16, true, (8331/62500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [5, 46, 33, 73, 5], ⟨268, false, (24951/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [52, 58, 33, 19, 77, 37], ⟨479, true, (24367/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 29, 71, 30, 89, 46, 88], ⟨26, true, (24221/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [19, 17, 42, 15, 90, 46, 89], ⟨27, true, (182269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 18, 67, 8, 88, 46, 4], ⟨67, true, (2151/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 14, 3, 68, 26, 46, 84], ⟨78, true, (14923/40000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (14923/40000)⟩, ⟨67, true, (2151/15625)⟩, ⟨27, true, (182269/1000000)⟩, ⟨26, true, (24221/200000)⟩, ⟨479, true, (24367/250000)⟩, ⟨268, false, (24951/62500)⟩, ⟨16, true, (8331/62500)⟩, ⟨467, true, (24771/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 15, 4, 69, 19, 65, 44], ⟨678, true, (27647/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [17, 64, 65, 0, 7, 48, 88], ⟨17, true, (72901/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [18, 65, 66, 1, 88, 28], ⟨67, false, (63853/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [19, 66, 67, 2, 8, 60], ⟨278, false, (598081/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [20, 67, 68, 3, 41, 82], ⟨279, true, (87153/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [21, 68, 69, 4, 21], ⟨678, false, (8319/31250)⟩⟩, ⟨.polynomial 56, [8, 95, 86], ⟨25, true, (368269/1000000)⟩⟩, ⟨.polynomial 57, [39, 96, 17], ⟨45, true, (46243/125000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (46243/125000)⟩, ⟨25, true, (368269/1000000)⟩, ⟨678, false, (8319/31250)⟩, ⟨279, true, (87153/500000)⟩, ⟨278, false, (598081/1000000)⟩, ⟨67, false, (63853/250000)⟩, ⟨17, true, (72901/500000)⟩, ⟨678, true, (27647/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 58, [98, 94, 27], ⟨48, true, (159509/500000)⟩⟩, ⟨.polynomial 59, [98, 10, 76], ⟨56, true, (20229/62500)⟩⟩, ⟨.polynomial 0, [71, 0, 96], ⟨568, false, (459831/1000000)⟩⟩, ⟨.polynomial 60, [17, 97, 76], ⟨18, true, (4989/15625)⟩⟩, ⟨.polynomial 100, [26, 93, 48], ⟨235, true, (187861/500000)⟩⟩, ⟨.polynomial 61, [27, 92, 87], ⟨237, true, (314517/1000000)⟩⟩, ⟨.polynomial 62, [28, 51, 87], ⟨239, true, (187537/500000)⟩⟩, ⟨.polynomial 63, [98, 96, 27], ⟨245, true, (377807/1000000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (377807/1000000)⟩, ⟨239, true, (187537/500000)⟩, ⟨237, true, (314517/1000000)⟩, ⟨235, true, (187861/500000)⟩, ⟨18, true, (4989/15625)⟩, ⟨568, false, (459831/1000000)⟩, ⟨56, true, (20229/62500)⟩, ⟨48, true, (159509/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 64, [99, 95, 23], ⟨247, true, (61971/200000)⟩⟩, ⟨.polynomial 101, [13, 96, 16], ⟨268, false, (183423/500000)⟩⟩, ⟨.polynomial 66, [49, 90, 22], ⟨349, true, (37597/100000)⟩⟩, ⟨.polynomial 68, [94, 93, 40], ⟨137, true, (61761/200000)⟩⟩, ⟨.polynomial 69, [95, 29, 85], ⟨138, true, (12259/40000)⟩⟩, ⟨.polynomial 70, [29, 93, 84], ⟨389, true, (46121/125000)⟩⟩, ⟨.polynomial 102, [42, 89, 43], ⟨156, true, (31103/100000)⟩⟩, ⟨.polynomial 73, [52, 38, 86], ⟨189, true, (378087/1000000)⟩⟩]
def state24 : List Endpoint := [⟨189, true, (378087/1000000)⟩, ⟨156, true, (31103/100000)⟩, ⟨389, true, (46121/125000)⟩, ⟨138, true, (12259/40000)⟩, ⟨137, true, (61761/200000)⟩, ⟨349, true, (37597/100000)⟩, ⟨268, false, (183423/500000)⟩, ⟨247, true, (61971/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 74, [23, 88, 87], ⟨689, true, (64847/200000)⟩⟩, ⟨.polynomial 3, [118, 113, 18, 65, 87], ⟨28, true, (124213/1000000)⟩⟩, ⟨.polynomial 75, [110, 108, 11, 69, 83], ⟨234, true, (135087/1000000)⟩⟩, ⟨.polynomial 9, [68, 6, 104, 103, 50], ⟨358, true, (75199/500000)⟩⟩, ⟨.polynomial 78, [1, 99, 12, 105, 81], ⟨248, true, (155879/1000000)⟩⟩, ⟨.polynomial 79, [106, 99, 10, 100, 82], ⟨489, true, (14253/100000)⟩⟩, ⟨.polynomial 80, [121, 101, 22, 2, 91], ⟨345, true, (27423/200000)⟩⟩, ⟨.polynomial 81, [122, 98, 120, 67, 44], ⟨357, true, (174971/1000000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (174971/1000000)⟩, ⟨345, true, (27423/200000)⟩, ⟨489, true, (14253/100000)⟩, ⟨248, true, (155879/1000000)⟩, ⟨358, true, (75199/500000)⟩, ⟨234, true, (135087/1000000)⟩, ⟨28, true, (124213/1000000)⟩, ⟨689, true, (64847/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨357, true, (174971/1000000)⟩, ⟨345, true, (27423/200000)⟩, ⟨489, true, (14253/100000)⟩, ⟨248, true, (155879/1000000)⟩, ⟨358, true, (75199/500000)⟩, ⟨28, true, (124213/1000000)⟩, ⟨689, true, (64847/200000)⟩, ⟨189, true, (378087/1000000)⟩, ⟨156, true, (31103/100000)⟩, ⟨389, true, (46121/125000)⟩, ⟨137, true, (61761/200000)⟩, ⟨268, false, (183423/500000)⟩, ⟨247, true, (61971/200000)⟩, ⟨245, true, (377807/1000000)⟩, ⟨239, true, (187537/500000)⟩, ⟨237, true, (314517/1000000)⟩, ⟨235, true, (187861/500000)⟩, ⟨18, true, (4989/15625)⟩, ⟨568, false, (459831/1000000)⟩, ⟨56, true, (20229/62500)⟩, ⟨48, true, (159509/500000)⟩, ⟨45, true, (46243/125000)⟩, ⟨25, true, (368269/1000000)⟩, ⟨678, false, (8319/31250)⟩, ⟨279, true, (87153/500000)⟩, ⟨278, false, (598081/1000000)⟩, ⟨67, false, (63853/250000)⟩, ⟨17, true, (72901/500000)⟩, ⟨678, true, (27647/200000)⟩, ⟨78, true, (14923/40000)⟩, ⟨67, true, (2151/15625)⟩, ⟨26, true, (24221/200000)⟩, ⟨16, true, (8331/62500)⟩, ⟨467, true, (24771/200000)⟩, ⟨368, true, (4819/40000)⟩, ⟨457, true, (4879/40000)⟩, ⟨56, false, (90167/200000)⟩, ⟨236, true, (128517/1000000)⟩, ⟨179, true, (30689/250000)⟩, ⟨689, false, (28263/62500)⟩, ⟨478, true, (142739/1000000)⟩, ⟨167, true, (24561/200000)⟩, ⟨78, false, (141049/250000)⟩, ⟨69, false, (233179/500000)⟩, ⟨79, true, (219299/1000000)⟩, ⟨578, true, (51317/250000)⟩, ⟨268, true, (115751/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 41, 42, 45, 46, 47, 48, 49, 53, 57, 58, 60, 62, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 83, [19, 6, 80, 60, 18], ⟨69, true, (35581/125000)⟩⟩, ⟨.polynomial 83, [20, 7, 81, 61, 44], ⟨568, true, (35083/125000)⟩⟩, ⟨.polynomial 103, [75, 8, 48, 60, 25], ⟨269, true, (153709/1000000)⟩⟩, ⟨.polynomial 104, [86, 61, 47, 64, 29], ⟨579, true, (113713/1000000)⟩⟩, ⟨.polynomial 17, [9, 13, 83, 82, 55], ⟨38, true, (5037/40000)⟩⟩, ⟨.polynomial 85, [25, 11, 85, 7, 59], ⟨468, true, (26627/200000)⟩⟩, ⟨.polynomial 86, [82, 63, 30, 8, 57], ⟨479, true, (101981/1000000)⟩⟩, ⟨.polynomial 87, [4, 64, 79, 65, 46], ⟨279, true, (174337/1000000)⟩⟩]
def state26 : List Endpoint := [⟨279, true, (174337/1000000)⟩, ⟨479, true, (101981/1000000)⟩, ⟨468, true, (26627/200000)⟩, ⟨38, true, (5037/40000)⟩, ⟨579, true, (113713/1000000)⟩, ⟨269, true, (153709/1000000)⟩, ⟨568, true, (35083/125000)⟩, ⟨69, true, (35581/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 88, [86, 7, 17, 39, 22, 88, 59], ⟨36, true, (120979/1000000)⟩⟩, ⟨.polynomial 89, [82, 88, 67, 14, 1, 89, 51], ⟨269, true, (20451/125000)⟩⟩, ⟨.polynomial 90, [71, 5, 78, 92, 10, 90, 52], ⟨356, true, (32799/200000)⟩⟩, ⟨.polynomial 24, [14, 78, 13, 48, 87, 45, 62], ⟨346, true, (132829/1000000)⟩⟩, ⟨.polynomial 27, [29, 5, 91, 75, 93, 52, 60], ⟨47, true, (159969/1000000)⟩⟩, ⟨.polynomial 93, [91, 6, 22, 25, 27, 53, 64], ⟨347, true, (101169/500000)⟩⟩, ⟨.polynomial 105, [31, 10, 21, 97, 95, 59, 68], ⟨157, true, (2583/25000)⟩⟩, ⟨.polynomial 28, [95, 11, 21, 98, 94, 76, 58], ⟨578, true, (22573/100000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (22573/100000)⟩, ⟨157, true, (2583/25000)⟩, ⟨347, true, (101169/500000)⟩, ⟨47, true, (159969/1000000)⟩, ⟨346, true, (132829/1000000)⟩, ⟨356, true, (32799/200000)⟩, ⟨269, true, (20451/125000)⟩, ⟨36, true, (120979/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 106, [103, 24, 32, 48, 38, 85, 72], ⟨126, true, (25843/200000)⟩⟩, ⟨.polynomial 94, [82, 27, 21, 80, 88, 2, 64], ⟨178, true, (85481/500000)⟩⟩, ⟨.polynomial 107, [105, 16, 34, 98, 40, 52, 74], ⟨268, true, (15033/125000)⟩⟩, ⟨.polynomial 108, [40, 76, 84, 63, 39, 15, 74], ⟨479, true, (103909/1000000)⟩⟩, ⟨.polynomial 33, [39, 77, 100, 16, 102, 78, 38], ⟨79, true, (114409/500000)⟩⟩, ⟨.polynomial 95, [77, 42, 68], ⟨34, false, (812551/1000000)⟩⟩, ⟨.polynomial 96, [78, 105, 22], ⟨37, false, (152131/250000)⟩⟩, ⟨.polynomial 35, [0, 53, 91], ⟨36, false, (18893/50000)⟩⟩]
def state28 : List Endpoint := [⟨36, false, (18893/50000)⟩, ⟨37, false, (152131/250000)⟩, ⟨34, false, (812551/1000000)⟩, ⟨79, true, (114409/500000)⟩, ⟨479, true, (103909/1000000)⟩, ⟨268, true, (15033/125000)⟩, ⟨178, true, (85481/500000)⟩, ⟨126, true, (25843/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [108, 104, 18], ⟨48, true, (63827/200000)⟩⟩, ⟨.polynomial 43, [105, 24, 31], ⟨89, true, (701883/1000000)⟩⟩, ⟨.polynomial 43, [106, 80, 32], ⟨69, false, (22963/50000)⟩⟩, ⟨.polynomial 97, [6, 81, 84], ⟨78, false, (554677/1000000)⟩⟩, ⟨.polynomial 98, [101, 9, 56], ⟨278, true, (351499/1000000)⟩⟩, ⟨.polynomial 47, [15, 95, 9], ⟨349, true, (399247/1000000)⟩⟩, ⟨.polynomial 109, [65, 93, 15], ⟨145, true, (63659/200000)⟩⟩, ⟨.polynomial 99, [64, 11, 89], ⟨469, true, (80191/250000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (80191/250000)⟩, ⟨145, true, (63659/200000)⟩, ⟨349, true, (399247/1000000)⟩, ⟨278, true, (351499/1000000)⟩, ⟨78, false, (554677/1000000)⟩, ⟨69, false, (22963/50000)⟩, ⟨89, true, (701883/1000000)⟩, ⟨48, true, (63827/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 110, [17, 93, 73], ⟨156, true, (2553/8000)⟩⟩, ⟨.polynomial 111, [94, 29, 91], ⟨569, true, (299713/1000000)⟩⟩, ⟨.polynomial 49, [16, 72, 91], ⟨189, true, (193359/500000)⟩⟩, ⟨.polynomial 51, [1, 71], ⟨59, true, (167629/1000000)⟩⟩, ⟨.polynomial 52, [2, 75], ⟨589, true, (167227/1000000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (136341/200000)⟩⟩, ⟨.polynomial 54, [39], ⟨135, false, (172577/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [17, 27, 123, 30, 66, 49, 102], ⟨167, true, (126331/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (126331/1000000)⟩, ⟨135, false, (172577/200000)⟩, ⟨134, false, (136341/200000)⟩, ⟨589, true, (167227/1000000)⟩, ⟨59, true, (167629/1000000)⟩, ⟨189, true, (193359/500000)⟩, ⟨569, true, (299713/1000000)⟩, ⟨156, true, (2553/8000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨167, true, (126331/1000000)⟩, ⟨135, false, (172577/200000)⟩, ⟨134, false, (136341/200000)⟩, ⟨589, true, (167227/1000000)⟩, ⟨59, true, (167629/1000000)⟩, ⟨189, true, (193359/500000)⟩, ⟨569, true, (299713/1000000)⟩, ⟨156, true, (2553/8000)⟩, ⟨469, true, (80191/250000)⟩, ⟨145, true, (63659/200000)⟩, ⟨349, true, (399247/1000000)⟩, ⟨278, true, (351499/1000000)⟩, ⟨78, false, (554677/1000000)⟩, ⟨69, false, (22963/50000)⟩, ⟨89, true, (701883/1000000)⟩, ⟨48, true, (63827/200000)⟩, ⟨36, false, (18893/50000)⟩, ⟨37, false, (152131/250000)⟩, ⟨79, true, (114409/500000)⟩, ⟨479, true, (103909/1000000)⟩, ⟨268, true, (15033/125000)⟩, ⟨178, true, (85481/500000)⟩, ⟨126, true, (25843/200000)⟩, ⟨578, true, (22573/100000)⟩, ⟨157, true, (2583/25000)⟩, ⟨47, true, (159969/1000000)⟩, ⟨356, true, (32799/200000)⟩, ⟨269, true, (20451/125000)⟩, ⟨36, true, (120979/1000000)⟩, ⟨279, true, (174337/1000000)⟩, ⟨38, true, (5037/40000)⟩, ⟨568, true, (35083/125000)⟩, ⟨69, true, (35581/125000)⟩, ⟨345, true, (27423/200000)⟩, ⟨248, true, (155879/1000000)⟩, ⟨689, true, (64847/200000)⟩, ⟨389, true, (46121/125000)⟩, ⟨137, true, (61761/200000)⟩, ⟨268, false, (183423/500000)⟩, ⟨247, true, (61971/200000)⟩, ⟨245, true, (377807/1000000)⟩, ⟨237, true, (314517/1000000)⟩, ⟨18, true, (4989/15625)⟩, ⟨568, false, (459831/1000000)⟩, ⟨56, true, (20229/62500)⟩, ⟨25, true, (368269/1000000)⟩, ⟨278, false, (598081/1000000)⟩, ⟨17, true, (72901/500000)⟩, ⟨678, true, (27647/200000)⟩, ⟨78, true, (14923/40000)⟩, ⟨67, true, (2151/15625)⟩, ⟨56, false, (90167/200000)⟩, ⟨478, true, (142739/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 35, 38, 39, 41, 43, 46, 49, 50, 51, 52, 53, 55, 57, 58, 59, 62, 65, 67, 68, 69, 70, 76, 80, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 123, 124, 125, 126, 127] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [17, 73, 50, 28, 15, 76, 52], ⟨468, true, (17181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [52, 67, 51, 87, 63, 17], ⟨37, false, (148207/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [53, 68, 52, 88, 90, 28], ⟨357, true, (17699/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 69, 53, 89, 18, 73, 2], ⟨478, true, (9301/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [55, 70, 54, 90, 88, 47], ⟨678, false, (31367/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [66, 36, 89, 49, 65, 8], ⟨689, false, (442087/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 29, 55, 92, 91, 73, 11], ⟨179, true, (31041/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 55, 91, 57, 97, 48, 90], ⟨236, true, (6507/50000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (6507/50000)⟩, ⟨179, true, (31041/250000)⟩, ⟨689, false, (442087/1000000)⟩, ⟨678, false, (31367/125000)⟩, ⟨478, true, (9301/62500)⟩, ⟨357, true, (17699/100000)⟩, ⟨37, false, (148207/250000)⟩, ⟨468, true, (17181/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [68, 43, 40, 92, 69, 12], ⟨56, false, (441473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 17, 36, 91, 92, 85, 45], ⟨368, true, (122281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 29, 39, 49, 93, 86, 46], ⟨378, true, (190559/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [69, 76, 31, 33, 50, 79, 7], ⟨467, true, (25177/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [58, 60, 32, 90, 101, 59, 54], ⟨16, true, (69403/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 48, 40, 33, 53, 83, 82], ⟨456, true, (49589/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 77, 43, 25, 54, 84, 83], ⟨457, true, (123219/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 22, 89, 41, 105, 60, 104], ⟨26, true, (122667/1000000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (122667/1000000)⟩, ⟨457, true, (123219/1000000)⟩, ⟨456, true, (49589/250000)⟩, ⟨16, true, (69403/500000)⟩, ⟨467, true, (25177/200000)⟩, ⟨378, true, (190559/1000000)⟩, ⟨368, true, (122281/1000000)⟩, ⟨56, false, (441473/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 40, 53, 13, 106, 61, 105], ⟨27, true, (191511/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 41, 85, 2, 104, 61, 4], ⟨67, true, (70103/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 11, 37, 86, 33, 60, 32], ⟨78, true, (190839/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 12, 38, 87, 18, 84, 54], ⟨678, true, (140459/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [74, 83, 13, 41, 29, 90, 89], ⟨457, true, (24673/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [15, 84, 85, 1, 8, 63, 106], ⟨17, true, (939/6250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [16, 85, 86, 2, 106, 35], ⟨67, false, (246471/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [17, 86, 87, 3, 61, 80], ⟨278, false, (292449/500000)⟩⟩]
def state33 : List Endpoint := [⟨278, false, (292449/500000)⟩, ⟨67, false, (246471/1000000)⟩, ⟨17, true, (939/6250)⟩, ⟨457, true, (24673/200000)⟩, ⟨678, true, (140459/1000000)⟩, ⟨78, true, (190839/500000)⟩, ⟨67, true, (70103/500000)⟩, ⟨27, true, (191511/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨278, false, (292449/500000)⟩, ⟨67, false, (246471/1000000)⟩, ⟨17, true, (939/6250)⟩, ⟨457, true, (24673/200000)⟩, ⟨678, true, (140459/1000000)⟩, ⟨78, true, (190839/500000)⟩, ⟨67, true, (70103/500000)⟩, ⟨27, true, (191511/1000000)⟩, ⟨26, true, (122667/1000000)⟩, ⟨456, true, (49589/250000)⟩, ⟨16, true, (69403/500000)⟩, ⟨467, true, (25177/200000)⟩, ⟨378, true, (190559/1000000)⟩, ⟨368, true, (122281/1000000)⟩, ⟨56, false, (441473/1000000)⟩, ⟨236, true, (6507/50000)⟩, ⟨179, true, (31041/250000)⟩, ⟨689, false, (442087/1000000)⟩, ⟨678, false, (31367/125000)⟩, ⟨478, true, (9301/62500)⟩, ⟨37, false, (148207/250000)⟩, ⟨468, true, (17181/125000)⟩, ⟨167, true, (126331/1000000)⟩, ⟨134, false, (136341/200000)⟩, ⟨569, true, (299713/1000000)⟩, ⟨349, true, (399247/1000000)⟩, ⟨78, false, (554677/1000000)⟩, ⟨69, false, (22963/50000)⟩, ⟨79, true, (114409/500000)⟩, ⟨178, true, (85481/500000)⟩, ⟨578, true, (22573/100000)⟩, ⟨157, true, (2583/25000)⟩, ⟨47, true, (159969/1000000)⟩, ⟨356, true, (32799/200000)⟩, ⟨269, true, (20451/125000)⟩, ⟨38, true, (5037/40000)⟩, ⟨345, true, (27423/200000)⟩, ⟨248, true, (155879/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 30, 34, 36, 37, 42, 45, 47, 48, 49, 50, 51, 54, 57, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [17, 48, 49, 4, 34, 62], ⟨279, true, (180411/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [18, 49, 50, 5, 51, 40], ⟨178, false, (95033/250000)⟩⟩, ⟨.polynomial 56, [9, 73, 66], ⟨25, true, (377511/1000000)⟩⟩, ⟨.polynomial 112, [23, 9, 61], ⟨36, false, (179811/500000)⟩⟩, ⟨.polynomial 57, [36, 75, 7], ⟨45, true, (188167/500000)⟩⟩, ⟨.polynomial 58, [77, 74, 26], ⟨48, true, (40431/125000)⟩⟩, ⟨.polynomial 59, [77, 12, 57], ⟨56, true, (163103/500000)⟩⟩, ⟨.polynomial 0, [53, 0, 76], ⟨568, false, (457289/1000000)⟩⟩]
def state34 : List Endpoint := [⟨568, false, (457289/1000000)⟩, ⟨56, true, (163103/500000)⟩, ⟨48, true, (40431/125000)⟩, ⟨45, true, (188167/500000)⟩, ⟨36, false, (179811/500000)⟩, ⟨25, true, (377511/1000000)⟩, ⟨178, false, (95033/250000)⟩, ⟨279, true, (180411/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 113, [79, 13, 38], ⟨58, true, (87551/125000)⟩⟩, ⟨.polynomial 60, [19, 78, 59], ⟨18, true, (162403/500000)⟩⟩, ⟨.polynomial 114, [15, 38, 58], ⟨89, true, (87937/125000)⟩⟩, ⟨.polynomial 100, [26, 76, 44], ⟨235, true, (77427/200000)⟩⟩, ⟨.polynomial 61, [27, 75, 70], ⟨237, true, (15807/50000)⟩⟩, ⟨.polynomial 62, [28, 47, 70], ⟨239, true, (96687/250000)⟩⟩, ⟨.polynomial 63, [81, 79, 23], ⟨245, true, (96089/250000)⟩⟩, ⟨.polynomial 64, [82, 78, 26], ⟨247, true, (62377/200000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (62377/200000)⟩, ⟨245, true, (96089/250000)⟩, ⟨239, true, (96687/250000)⟩, ⟨237, true, (15807/50000)⟩, ⟨235, true, (77427/200000)⟩, ⟨89, true, (87937/125000)⟩, ⟨18, true, (162403/500000)⟩, ⟨58, true, (87551/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 101, [16, 79, 20], ⟨268, false, (351439/1000000)⟩⟩, ⟨.polynomial 68, [76, 75, 39], ⟨137, true, (312331/1000000)⟩⟩, ⟨.polynomial 69, [77, 31, 68], ⟨138, true, (308281/1000000)⟩⟩, ⟨.polynomial 70, [31, 75, 67], ⟨389, true, (376559/1000000)⟩⟩, ⟨.polynomial 102, [51, 71, 42], ⟨156, true, (322651/1000000)⟩⟩, ⟨.polynomial 73, [50, 37, 69], ⟨189, true, (194063/500000)⟩⟩, ⟨.polynomial 74, [26, 71, 70], ⟨689, true, (326459/1000000)⟩⟩, ⟨.polynomial 3, [98, 14, 20, 58, 70], ⟨28, true, (128553/1000000)⟩⟩]
def state36 : List Endpoint := [⟨28, true, (128553/1000000)⟩, ⟨689, true, (326459/1000000)⟩, ⟨189, true, (194063/500000)⟩, ⟨156, true, (322651/1000000)⟩, ⟨389, true, (376559/1000000)⟩, ⟨138, true, (308281/1000000)⟩, ⟨137, true, (312331/1000000)⟩, ⟨268, false, (351439/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 75, [92, 90, 10, 61, 66], ⟨234, true, (142417/1000000)⟩⟩, ⟨.polynomial 9, [61, 6, 86, 85, 48], ⟨358, true, (156683/1000000)⟩⟩, ⟨.polynomial 78, [1, 81, 11, 87, 64], ⟨248, true, (160097/1000000)⟩⟩, ⟨.polynomial 79, [88, 81, 52, 82, 65], ⟨489, true, (37401/250000)⟩⟩, ⟨.polynomial 81, [101, 79, 99, 61, 42], ⟨357, true, (180743/1000000)⟩⟩, ⟨.polynomial 115, [37, 6, 98, 63, 56], ⟨268, true, (60163/500000)⟩⟩, ⟨.polynomial 83, [23, 7, 99, 54, 22], ⟨69, true, (36729/125000)⟩⟩, ⟨.polynomial 83, [24, 8, 100, 55, 58], ⟨568, true, (292571/1000000)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (292571/1000000)⟩, ⟨69, true, (36729/125000)⟩, ⟨268, true, (60163/500000)⟩, ⟨357, true, (180743/1000000)⟩, ⟨489, true, (37401/250000)⟩, ⟨248, true, (160097/1000000)⟩, ⟨358, true, (156683/1000000)⟩, ⟨234, true, (142417/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 103, [95, 9, 2, 81, 50], ⟨269, true, (10349/62500)⟩⟩, ⟨.polynomial 104, [104, 82, 61, 84, 34], ⟨579, true, (12143/100000)⟩⟩, ⟨.polynomial 17, [10, 14, 23, 102, 76], ⟨38, true, (129873/1000000)⟩⟩, ⟨.polynomial 86, [101, 83, 34, 7, 77], ⟨479, true, (104429/1000000)⟩⟩, ⟨.polynomial 87, [3, 84, 98, 85, 53], ⟨279, true, (180827/1000000)⟩⟩, ⟨.polynomial 88, [105, 6, 17, 45, 23, 106, 79], ⟨36, true, (7807/62500)⟩⟩, ⟨.polynomial 89, [101, 27, 87, 14, 1, 107, 64], ⟨269, true, (5307/31250)⟩⟩, ⟨.polynomial 90, [90, 4, 97, 30, 10, 108, 65], ⟨356, true, (169513/1000000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (169513/1000000)⟩, ⟨269, true, (5307/31250)⟩, ⟨36, true, (7807/62500)⟩, ⟨279, true, (180827/1000000)⟩, ⟨479, true, (104429/1000000)⟩, ⟨38, true, (129873/1000000)⟩, ⟨579, true, (12143/100000)⟩, ⟨269, true, (10349/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [13, 97, 12, 55, 106, 53, 82], ⟨346, true, (6801/50000)⟩⟩, ⟨.polynomial 27, [31, 5, 30, 94, 111, 60, 80], ⟨47, true, (32807/200000)⟩⟩, ⟨.polynomial 105, [32, 8, 20, 113, 112, 72, 87], ⟨157, true, (110131/1000000)⟩⟩, ⟨.polynomial 28, [112, 9, 20, 114, 32, 94, 70], ⟨578, true, (46631/200000)⟩⟩, ⟨.polynomial 106, [119, 23, 32, 54, 41, 103, 91], ⟨126, true, (135599/1000000)⟩⟩, ⟨.polynomial 94, [100, 27, 19, 98, 106, 2, 43], ⟨345, true, (17711/125000)⟩⟩, ⟨.polynomial 94, [101, 28, 20, 99, 107, 3, 84], ⟨178, true, (88007/500000)⟩⟩, ⟨.polynomial 107, [122, 15, 35, 116, 44, 60, 94], ⟨268, true, (124787/1000000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (124787/1000000)⟩, ⟨178, true, (88007/500000)⟩, ⟨345, true, (17711/125000)⟩, ⟨126, true, (135599/1000000)⟩, ⟨578, true, (46631/200000)⟩, ⟨157, true, (110131/1000000)⟩, ⟨47, true, (32807/200000)⟩, ⟨346, true, (6801/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨268, true, (124787/1000000)⟩, ⟨178, true, (88007/500000)⟩, ⟨345, true, (17711/125000)⟩, ⟨126, true, (135599/1000000)⟩, ⟨578, true, (46631/200000)⟩, ⟨157, true, (110131/1000000)⟩, ⟨47, true, (32807/200000)⟩, ⟨346, true, (6801/50000)⟩, ⟨356, true, (169513/1000000)⟩, ⟨269, true, (5307/31250)⟩, ⟨36, true, (7807/62500)⟩, ⟨279, true, (180827/1000000)⟩, ⟨38, true, (129873/1000000)⟩, ⟨579, true, (12143/100000)⟩, ⟨568, true, (292571/1000000)⟩, ⟨69, true, (36729/125000)⟩, ⟨689, true, (326459/1000000)⟩, ⟨389, true, (376559/1000000)⟩, ⟨137, true, (312331/1000000)⟩, ⟨268, false, (351439/1000000)⟩, ⟨247, true, (62377/200000)⟩, ⟨245, true, (96089/250000)⟩, ⟨237, true, (15807/50000)⟩, ⟨18, true, (162403/500000)⟩, ⟨58, true, (87551/125000)⟩, ⟨568, false, (457289/1000000)⟩, ⟨56, true, (163103/500000)⟩, ⟨48, true, (40431/125000)⟩, ⟨45, true, (188167/500000)⟩, ⟨36, false, (179811/500000)⟩, ⟨25, true, (377511/1000000)⟩, ⟨278, false, (292449/500000)⟩, ⟨17, true, (939/6250)⟩, ⟨457, true, (24673/200000)⟩, ⟨678, true, (140459/1000000)⟩, ⟨78, true, (190839/500000)⟩, ⟨67, true, (70103/500000)⟩, ⟨467, true, (25177/200000)⟩, ⟨56, false, (441473/1000000)⟩, ⟨179, true, (31041/250000)⟩, ⟨689, false, (442087/1000000)⟩, ⟨478, true, (9301/62500)⟩, ⟨37, false, (148207/250000)⟩, ⟨167, true, (126331/1000000)⟩, ⟨79, true, (114409/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 25, 28, 30, 31, 32, 33, 35, 38, 39, 40, 41, 42, 43, 44, 45, 48, 50, 51, 52, 53, 54, 59, 62, 64, 65, 67, 68, 70, 76, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 108, [28, 55, 62, 44, 27, 13, 53], ⟨479, true, (5451/50000)⟩⟩, ⟨.polynomial 33, [27, 56, 76, 14, 25, 57, 26], ⟨79, true, (5837/25000)⟩⟩, ⟨.polynomial 95, [56, 30, 47], ⟨34, false, (806161/1000000)⟩⟩, ⟨.polynomial 43, [78, 18, 19], ⟨89, true, (713291/1000000)⟩⟩, ⟨.polynomial 43, [79, 56, 20], ⟨69, false, (114259/250000)⟩⟩, ⟨.polynomial 97, [3, 57, 60], ⟨78, false, (110003/200000)⟩⟩, ⟨.polynomial 98, [76, 6, 40], ⟨278, true, (179123/500000)⟩⟩, ⟨.polynomial 109, [40, 67, 12], ⟨145, true, (10203/31250)⟩⟩]
def state40 : List Endpoint := [⟨145, true, (10203/31250)⟩, ⟨278, true, (179123/500000)⟩, ⟨78, false, (110003/200000)⟩, ⟨69, false, (114259/250000)⟩, ⟨89, true, (713291/1000000)⟩, ⟨34, false, (806161/1000000)⟩, ⟨79, true, (5837/25000)⟩, ⟨479, true, (5451/50000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 99, [45, 7, 64], ⟨469, true, (65581/200000)⟩⟩, ⟨.polynomial 110, [14, 67, 52], ⟨156, true, (164731/500000)⟩⟩, ⟨.polynomial 111, [68, 23, 66], ⟨569, true, (30743/100000)⟩⟩, ⟨.polynomial 49, [12, 50, 66], ⟨189, true, (196589/500000)⟩⟩, ⟨.polynomial 51, [1, 50], ⟨59, true, (174759/1000000)⟩⟩, ⟨.polynomial 52, [2, 53], ⟨589, true, (87287/500000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (21047/31250)⟩⟩, ⟨.polynomial 54, [17], ⟨135, false, (107289/125000)⟩⟩]
def state41 : List Endpoint := [⟨135, false, (107289/125000)⟩, ⟨134, false, (21047/31250)⟩, ⟨589, true, (87287/500000)⟩, ⟨59, true, (174759/1000000)⟩, ⟨189, true, (196589/500000)⟩, ⟨569, true, (30743/100000)⟩, ⟨156, true, (164731/500000)⟩, ⟨469, true, (65581/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [13, 23, 94, 26, 48, 34, 76], ⟨167, true, (3199/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 82, 53, 27, 44, 85, 58], ⟨468, true, (8807/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [56, 76, 54, 95, 72, 47], ⟨37, false, (58297/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [57, 77, 55, 96, 98, 27], ⟨357, true, (90953/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [58, 78, 56, 97, 47, 82, 2], ⟨478, true, (75819/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [59, 79, 57, 98, 96, 46], ⟨678, false, (49007/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 36, 97, 48, 98, 81, 10], ⟨169, true, (204717/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [76, 37, 98, 49, 75, 9], ⟨689, false, (87753/200000)⟩⟩]
def state42 : List Endpoint := [⟨689, false, (87753/200000)⟩, ⟨169, true, (204717/1000000)⟩, ⟨678, false, (49007/200000)⟩, ⟨478, true, (75819/500000)⟩, ⟨357, true, (90953/500000)⟩, ⟨37, false, (58297/100000)⟩, ⟨468, true, (8807/62500)⟩, ⟨167, true, (3199/25000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [77, 28, 59, 101, 100, 83, 12], ⟨179, true, (2497/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 59, 100, 61, 106, 47, 99], ⟨236, true, (130729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [78, 42, 41, 101, 79, 13], ⟨56, false, (438493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 18, 36, 100, 101, 95, 44], ⟨368, true, (61543/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 27, 39, 48, 102, 96, 45], ⟨378, true, (193899/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [79, 86, 29, 32, 49, 89, 8], ⟨467, true, (126999/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [61, 64, 30, 100, 110, 62, 53], ⟨16, true, (142069/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [80, 47, 40, 31, 52, 93, 92], ⟨456, true, (100759/500000)⟩⟩]
def state43 : List Endpoint := [⟨456, true, (100759/500000)⟩, ⟨16, true, (142069/1000000)⟩, ⟨467, true, (126999/1000000)⟩, ⟨378, true, (193899/1000000)⟩, ⟨368, true, (61543/500000)⟩, ⟨56, false, (438493/1000000)⟩, ⟨236, true, (130729/1000000)⟩, ⟨179, true, (2497/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [81, 87, 43, 25, 53, 94, 93], ⟨457, true, (61957/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 23, 99, 41, 114, 63, 113], ⟨26, true, (123827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 39, 52, 14, 115, 64, 114], ⟨27, true, (19653/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [83, 40, 95, 2, 113, 61, 4], ⟨67, true, (70689/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [83, 11, 35, 96, 63, 59, 32], ⟨78, true, (19369/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [84, 12, 36, 97, 19, 94, 53], ⟨678, true, (35409/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [84, 93, 13, 39, 30, 100, 99], ⟨457, true, (124471/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [15, 94, 95, 1, 8, 62, 115], ⟨17, true, (152533/1000000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (152533/1000000)⟩, ⟨457, true, (124471/1000000)⟩, ⟨678, true, (35409/250000)⟩, ⟨78, true, (19369/50000)⟩, ⟨67, true, (70689/500000)⟩, ⟨27, true, (19653/100000)⟩, ⟨26, true, (123827/1000000)⟩, ⟨457, true, (61957/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨17, true, (152533/1000000)⟩, ⟨457, true, (124471/1000000)⟩, ⟨678, true, (35409/250000)⟩, ⟨78, true, (19369/50000)⟩, ⟨67, true, (70689/500000)⟩, ⟨27, true, (19653/100000)⟩, ⟨26, true, (123827/1000000)⟩, ⟨456, true, (100759/500000)⟩, ⟨16, true, (142069/1000000)⟩, ⟨467, true, (126999/1000000)⟩, ⟨378, true, (193899/1000000)⟩, ⟨368, true, (61543/500000)⟩, ⟨56, false, (438493/1000000)⟩, ⟨236, true, (130729/1000000)⟩, ⟨689, false, (87753/200000)⟩, ⟨169, true, (204717/1000000)⟩, ⟨678, false, (49007/200000)⟩, ⟨478, true, (75819/500000)⟩, ⟨37, false, (58297/100000)⟩, ⟨468, true, (8807/62500)⟩, ⟨167, true, (3199/25000)⟩, ⟨134, false, (21047/31250)⟩, ⟨189, true, (196589/500000)⟩, ⟨569, true, (30743/100000)⟩, ⟨78, false, (110003/200000)⟩, ⟨69, false, (114259/250000)⟩, ⟨79, true, (5837/25000)⟩, ⟨479, true, (5451/50000)⟩, ⟨268, true, (124787/1000000)⟩, ⟨178, true, (88007/500000)⟩, ⟨345, true, (17711/125000)⟩, ⟨578, true, (46631/200000)⟩, ⟨157, true, (110131/1000000)⟩, ⟨47, true, (32807/200000)⟩, ⟨356, true, (169513/1000000)⟩, ⟨269, true, (5307/31250)⟩, ⟨38, true, (129873/1000000)⟩, ⟨268, false, (351439/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25, 28, 29, 34, 35, 38, 39, 40, 41, 42, 44, 45, 46, 48, 49, 52, 59, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [14, 48, 49, 2, 68, 25], ⟨67, false, (243579/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [15, 49, 50, 3, 38, 43], ⟨278, false, (18107/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 50, 51, 4, 52, 41], ⟨178, false, (188893/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 51, 52, 5, 18, 25], ⟨179, true, (15841/125000)⟩⟩, ⟨.polynomial 56, [9, 74, 68], ⟨25, true, (38253/100000)⟩⟩, ⟨.polynomial 112, [23, 9, 63], ⟨36, false, (21787/62500)⟩⟩, ⟨.polynomial 57, [39, 76, 7], ⟨45, true, (190753/500000)⟩⟩, ⟨.polynomial 58, [78, 75, 26], ⟨48, true, (5108/15625)⟩⟩]
def state45 : List Endpoint := [⟨48, true, (5108/15625)⟩, ⟨45, true, (190753/500000)⟩, ⟨36, false, (21787/62500)⟩, ⟨25, true, (38253/100000)⟩, ⟨179, true, (15841/125000)⟩, ⟨178, false, (188893/500000)⟩, ⟨278, false, (18107/31250)⟩, ⟨67, false, (243579/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 59, [78, 12, 59], ⟨56, true, (163689/500000)⟩⟩, ⟨.polynomial 0, [55, 0, 77], ⟨568, false, (456117/1000000)⟩⟩, ⟨.polynomial 113, [80, 13, 41], ⟨58, true, (142707/200000)⟩⟩, ⟨.polynomial 60, [19, 79, 61], ⟨18, true, (328069/1000000)⟩⟩, ⟨.polynomial 114, [15, 38, 60], ⟨89, true, (35693/50000)⟩⟩, ⟨.polynomial 100, [26, 78, 47], ⟨235, true, (196621/500000)⟩⟩, ⟨.polynomial 61, [27, 77, 72], ⟨237, true, (316729/1000000)⟩⟩, ⟨.polynomial 62, [28, 50, 72], ⟨239, true, (393553/1000000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (393553/1000000)⟩, ⟨237, true, (316729/1000000)⟩, ⟨235, true, (196621/500000)⟩, ⟨89, true, (35693/50000)⟩, ⟨18, true, (328069/1000000)⟩, ⟨58, true, (142707/200000)⟩, ⟨568, false, (456117/1000000)⟩, ⟨56, true, (163689/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 63, [82, 81, 23], ⟨245, true, (193759/500000)⟩⟩, ⟨.polynomial 64, [83, 80, 26], ⟨247, true, (312999/1000000)⟩⟩, ⟨.polynomial 101, [16, 81, 20], ⟨268, false, (86197/250000)⟩⟩, ⟨.polynomial 68, [78, 77, 39], ⟨137, true, (7849/25000)⟩⟩, ⟨.polynomial 69, [79, 31, 70], ⟨138, true, (154543/500000)⟩⟩, ⟨.polynomial 70, [31, 77, 69], ⟨389, true, (379899/1000000)⟩⟩, ⟨.polynomial 72, [31, 49, 71], ⟨469, true, (329019/1000000)⟩⟩, ⟨.polynomial 102, [55, 74, 43], ⟨156, true, (331091/1000000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (331091/1000000)⟩, ⟨469, true, (329019/1000000)⟩, ⟨389, true, (379899/1000000)⟩, ⟨138, true, (154543/500000)⟩, ⟨137, true, (7849/25000)⟩, ⟨268, false, (86197/250000)⟩, ⟨247, true, (312999/1000000)⟩, ⟨245, true, (193759/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 73, [53, 20, 72], ⟨189, true, (197871/500000)⟩⟩, ⟨.polynomial 74, [27, 74, 73], ⟨689, true, (81909/250000)⟩⟩, ⟨.polynomial 3, [100, 15, 21, 62, 73], ⟨28, true, (13239/100000)⟩⟩, ⟨.polynomial 9, [57, 6, 88, 87, 48], ⟨358, true, (160853/1000000)⟩⟩, ⟨.polynomial 81, [100, 79, 98, 62, 40], ⟨357, true, (91571/500000)⟩⟩, ⟨.polynomial 83, [20, 3, 97, 52, 19], ⟨69, true, (74461/250000)⟩⟩, ⟨.polynomial 83, [21, 4, 98, 53, 55], ⟨568, true, (59449/200000)⟩⟩, ⟨.polynomial 103, [94, 5, 59, 80, 47], ⟨269, true, (171711/1000000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (171711/1000000)⟩, ⟨568, true, (59449/200000)⟩, ⟨69, true, (74461/250000)⟩, ⟨357, true, (91571/500000)⟩, ⟨358, true, (160853/1000000)⟩, ⟨28, true, (13239/100000)⟩, ⟨689, true, (81909/250000)⟩, ⟨189, true, (197871/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 104, [102, 81, 58, 83, 31], ⟨579, true, (31163/250000)⟩⟩, ⟨.polynomial 17, [6, 11, 20, 100, 75], ⟨38, true, (213/1600)⟩⟩, ⟨.polynomial 87, [2, 82, 96, 83, 48], ⟨279, true, (91747/500000)⟩⟩, ⟨.polynomial 116, [50, 83, 10, 84, 49], ⟨179, true, (15909/125000)⟩⟩, ⟨.polynomial 88, [103, 6, 14, 42, 20, 104, 78], ⟨36, true, (12703/100000)⟩⟩, ⟨.polynomial 89, [100, 24, 86, 10, 2, 105, 61], ⟨269, true, (34823/200000)⟩⟩, ⟨.polynomial 90, [89, 4, 96, 27, 9, 106, 62], ⟨356, true, (1393/8000)⟩⟩, ⟨.polynomial 117, [106, 16, 17, 105, 23, 58, 81], ⟨346, true, (13849/100000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (13849/100000)⟩, ⟨356, true, (1393/8000)⟩, ⟨269, true, (34823/200000)⟩, ⟨36, true, (12703/100000)⟩, ⟨179, true, (15909/125000)⟩, ⟨279, true, (91747/500000)⟩, ⟨38, true, (213/1600)⟩, ⟨579, true, (31163/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [28, 67, 27, 93, 109, 57, 79], ⟨47, true, (21061/125000)⟩⟩, ⟨.polynomial 105, [29, 8, 16, 111, 110, 72, 86], ⟨157, true, (22677/200000)⟩⟩, ⟨.polynomial 28, [110, 9, 16, 112, 29, 93, 67], ⟨578, true, (237293/1000000)⟩⟩, ⟨.polynomial 106, [117, 19, 29, 51, 38, 102, 90], ⟨126, true, (69729/500000)⟩⟩, ⟨.polynomial 94, [99, 24, 16, 97, 105, 2, 41], ⟨345, true, (144797/1000000)⟩⟩, ⟨.polynomial 94, [100, 25, 17, 98, 106, 3, 83], ⟨178, true, (89383/500000)⟩⟩, ⟨.polynomial 107, [120, 15, 32, 114, 41, 57, 93], ⟨268, true, (63491/500000)⟩⟩, ⟨.polynomial 108, [40, 95, 102, 73, 39, 14, 93], ⟨479, true, (22349/200000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (22349/200000)⟩, ⟨268, true, (63491/500000)⟩, ⟨178, true, (89383/500000)⟩, ⟨345, true, (144797/1000000)⟩, ⟨126, true, (69729/500000)⟩, ⟨578, true, (237293/1000000)⟩, ⟨157, true, (22677/200000)⟩, ⟨47, true, (21061/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨479, true, (22349/200000)⟩, ⟨268, true, (63491/500000)⟩, ⟨178, true, (89383/500000)⟩, ⟨345, true, (144797/1000000)⟩, ⟨126, true, (69729/500000)⟩, ⟨578, true, (237293/1000000)⟩, ⟨157, true, (22677/200000)⟩, ⟨47, true, (21061/125000)⟩, ⟨346, true, (13849/100000)⟩, ⟨356, true, (1393/8000)⟩, ⟨269, true, (34823/200000)⟩, ⟨36, true, (12703/100000)⟩, ⟨179, true, (15909/125000)⟩, ⟨279, true, (91747/500000)⟩, ⟨38, true, (213/1600)⟩, ⟨579, true, (31163/250000)⟩, ⟨568, true, (59449/200000)⟩, ⟨69, true, (74461/250000)⟩, ⟨689, true, (81909/250000)⟩, ⟨389, true, (379899/1000000)⟩, ⟨137, true, (7849/25000)⟩, ⟨268, false, (86197/250000)⟩, ⟨247, true, (312999/1000000)⟩, ⟨245, true, (193759/500000)⟩, ⟨237, true, (316729/1000000)⟩, ⟨18, true, (328069/1000000)⟩, ⟨58, true, (142707/200000)⟩, ⟨568, false, (456117/1000000)⟩, ⟨56, true, (163689/500000)⟩, ⟨48, true, (5108/15625)⟩, ⟨45, true, (190753/500000)⟩, ⟨36, false, (21787/62500)⟩, ⟨25, true, (38253/100000)⟩, ⟨278, false, (18107/31250)⟩, ⟨17, true, (152533/1000000)⟩, ⟨457, true, (124471/1000000)⟩, ⟨678, true, (35409/250000)⟩, ⟨67, true, (70689/500000)⟩, ⟨456, true, (100759/500000)⟩, ⟨467, true, (126999/1000000)⟩, ⟨56, false, (438493/1000000)⟩, ⟨689, false, (87753/200000)⟩, ⟨478, true, (75819/500000)⟩, ⟨37, false, (58297/100000)⟩, ⟨167, true, (3199/25000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 22, 26, 28, 29, 30, 31, 33, 36, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 50, 52, 55, 57, 60, 62, 65, 66, 68, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 33, [28, 55, 75, 15, 26, 56, 27], ⟨79, true, (59413/250000)⟩⟩, ⟨.polynomial 95, [55, 31, 46], ⟨34, false, (800989/1000000)⟩⟩, ⟨.polynomial 36, [9, 79, 37], ⟨45, true, (385959/1000000)⟩⟩, ⟨.polynomial 43, [78, 20, 21], ⟨89, true, (8981/12500)⟩⟩, ⟨.polynomial 43, [79, 56, 22], ⟨69, false, (455859/1000000)⟩⟩, ⟨.polynomial 97, [4, 57, 60], ⟨78, false, (545843/1000000)⟩⟩, ⟨.polynomial 109, [41, 66, 12], ⟨145, true, (41357/125000)⟩⟩, ⟨.polynomial 99, [46, 7, 63], ⟨469, true, (10367/31250)⟩⟩]
def state51 : List Endpoint := [⟨469, true, (10367/31250)⟩, ⟨145, true, (41357/125000)⟩, ⟨78, false, (545843/1000000)⟩, ⟨69, false, (455859/1000000)⟩, ⟨89, true, (8981/12500)⟩, ⟨45, true, (385959/1000000)⟩, ⟨34, false, (800989/1000000)⟩, ⟨79, true, (59413/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 110, [14, 66, 52], ⟨156, true, (66869/200000)⟩⟩, ⟨.polynomial 111, [67, 24, 65], ⟨569, true, (77663/250000)⟩⟩, ⟨.polynomial 49, [12, 22, 65], ⟨189, true, (199519/500000)⟩⟩, ⟨.polynomial 51, [1, 51], ⟨59, true, (35499/200000)⟩⟩, ⟨.polynomial 52, [2, 53], ⟨589, true, (177413/1000000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (83643/125000)⟩⟩, ⟨.polynomial 54, [17], ⟨135, false, (855203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [13, 23, 93, 26, 49, 35, 75], ⟨167, true, (32237/250000)⟩⟩]
def state52 : List Endpoint := [⟨167, true, (32237/250000)⟩, ⟨135, false, (855203/1000000)⟩, ⟨134, false, (83643/125000)⟩, ⟨589, true, (177413/1000000)⟩, ⟨59, true, (35499/200000)⟩, ⟨189, true, (199519/500000)⟩, ⟨569, true, (77663/250000)⟩, ⟨156, true, (66869/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 81, 53, 27, 45, 84, 58], ⟨468, true, (35773/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [57, 75, 54, 94, 71, 48], ⟨37, false, (144659/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [58, 76, 55, 95, 97, 27], ⟨357, true, (4603/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [59, 77, 56, 96, 16, 57], ⟨457, true, (62299/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [60, 78, 57, 97, 49, 82, 3], ⟨478, true, (76617/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [61, 79, 58, 98, 96, 48], ⟨678, false, (242917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 38, 97, 50, 98, 81, 11], ⟨169, true, (207307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [76, 39, 98, 51, 75, 10], ⟨689, false, (109323/250000)⟩⟩]
def state53 : List Endpoint := [⟨689, false, (109323/250000)⟩, ⟨169, true, (207307/1000000)⟩, ⟨678, false, (242917/1000000)⟩, ⟨478, true, (76617/500000)⟩, ⟨457, true, (62299/500000)⟩, ⟨357, true, (4603/25000)⟩, ⟨37, false, (144659/250000)⟩, ⟨468, true, (35773/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 60, 99, 61, 105, 48, 98], ⟨236, true, (65559/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [77, 43, 42, 100, 78, 13], ⟨56, false, (17481/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [77, 18, 36, 99, 100, 94, 45], ⟨368, true, (123441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 27, 40, 49, 101, 95, 46], ⟨378, true, (48863/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [78, 85, 29, 32, 50, 88, 7], ⟨467, true, (127663/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [62, 65, 30, 99, 109, 63, 54], ⟨16, true, (4493/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [79, 48, 40, 31, 53, 92, 91], ⟨456, true, (203091/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 22, 97, 40, 112, 63, 111], ⟨26, true, (24897/200000)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (24897/200000)⟩, ⟨456, true, (203091/1000000)⟩, ⟨16, true, (4493/31250)⟩, ⟨467, true, (127663/1000000)⟩, ⟨378, true, (48863/250000)⟩, ⟨368, true, (123441/1000000)⟩, ⟨56, false, (17481/40000)⟩, ⟨236, true, (65559/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨26, true, (24897/200000)⟩, ⟨456, true, (203091/1000000)⟩, ⟨16, true, (4493/31250)⟩, ⟨467, true, (127663/1000000)⟩, ⟨378, true, (48863/250000)⟩, ⟨368, true, (123441/1000000)⟩, ⟨56, false, (17481/40000)⟩, ⟨236, true, (65559/500000)⟩, ⟨689, false, (109323/250000)⟩, ⟨169, true, (207307/1000000)⟩, ⟨678, false, (242917/1000000)⟩, ⟨478, true, (76617/500000)⟩, ⟨457, true, (62299/500000)⟩, ⟨357, true, (4603/25000)⟩, ⟨37, false, (144659/250000)⟩, ⟨468, true, (35773/250000)⟩, ⟨167, true, (32237/250000)⟩, ⟨135, false, (855203/1000000)⟩, ⟨134, false, (83643/125000)⟩, ⟨189, true, (199519/500000)⟩, ⟨569, true, (77663/250000)⟩, ⟨145, true, (41357/125000)⟩, ⟨78, false, (545843/1000000)⟩, ⟨69, false, (455859/1000000)⟩, ⟨89, true, (8981/12500)⟩, ⟨79, true, (59413/250000)⟩, ⟨479, true, (22349/200000)⟩, ⟨268, true, (63491/500000)⟩, ⟨178, true, (89383/500000)⟩, ⟨345, true, (144797/1000000)⟩, ⟨578, true, (237293/1000000)⟩, ⟨157, true, (22677/200000)⟩, ⟨47, true, (21061/125000)⟩, ⟨356, true, (1393/8000)⟩, ⟨269, true, (34823/200000)⟩, ⟨179, true, (15909/125000)⟩, ⟨38, true, (213/1600)⟩, ⟨689, true, (81909/250000)⟩, ⟨137, true, (7849/25000)⟩, ⟨268, false, (86197/250000)⟩, ⟨18, true, (328069/1000000)⟩, ⟨56, true, (163689/500000)⟩, ⟨48, true, (5108/15625)⟩, ⟨25, true, (38253/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 26, 27, 28, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 44, 46, 50, 52, 53, 57, 60, 61, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 31, 38, 13, 80, 43, 79], ⟨27, true, (199291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 32, 60, 13, 78, 42, 3], ⟨67, true, (35499/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [48, 37, 28, 61, 44, 42, 26], ⟨78, true, (391093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 38, 29, 62, 18, 59, 40], ⟨678, true, (142519/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [49, 58, 39, 32, 25, 65, 64], ⟨457, true, (62529/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [13, 59, 60, 1, 7, 45, 80], ⟨17, true, (153791/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [14, 60, 61, 2, 80, 29], ⟨67, false, (30273/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [15, 61, 62, 3, 46, 55], ⟨278, false, (577009/1000000)⟩⟩]
def state55 : List Endpoint := [⟨278, false, (577009/1000000)⟩, ⟨67, false, (30273/125000)⟩, ⟨17, true, (153791/1000000)⟩, ⟨457, true, (62529/500000)⟩, ⟨678, true, (142519/1000000)⟩, ⟨78, true, (391093/1000000)⟩, ⟨67, true, (35499/250000)⟩, ⟨27, true, (199291/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 62, 63, 4, 64, 53], ⟨178, false, (188367/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 63, 64, 5, 18, 28], ⟨179, true, (16119/125000)⟩⟩, ⟨.polynomial 56, [9, 86, 80], ⟨25, true, (385291/1000000)⟩⟩, ⟨.polynomial 112, [25, 9, 75], ⟨36, false, (8591/25000)⟩⟩, ⟨.polynomial 57, [44, 88, 7], ⟨45, true, (193273/500000)⟩⟩, ⟨.polynomial 58, [90, 87, 28], ⟨48, true, (82273/250000)⟩⟩, ⟨.polynomial 59, [90, 12, 71], ⟨56, true, (81999/250000)⟩⟩, ⟨.polynomial 0, [67, 0, 89], ⟨568, false, (455499/1000000)⟩⟩]
def state56 : List Endpoint := [⟨568, false, (455499/1000000)⟩, ⟨56, true, (81999/250000)⟩, ⟨48, true, (82273/250000)⟩, ⟨45, true, (193273/500000)⟩, ⟨36, false, (8591/25000)⟩, ⟨25, true, (385291/1000000)⟩, ⟨179, true, (16119/125000)⟩, ⟨178, false, (188367/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 113, [92, 13, 46], ⟨58, true, (360693/500000)⟩⟩, ⟨.polynomial 60, [19, 91, 73], ⟨18, true, (20611/62500)⟩⟩, ⟨.polynomial 114, [15, 43, 72], ⟨89, true, (144349/200000)⟩⟩, ⟨.polynomial 100, [26, 90, 52], ⟨235, true, (398243/1000000)⟩⟩, ⟨.polynomial 61, [27, 89, 84], ⟨237, true, (158559/500000)⟩⟩, ⟨.polynomial 62, [28, 55, 84], ⟨239, true, (398233/1000000)⟩⟩, ⟨.polynomial 64, [94, 91, 25], ⟨247, true, (313663/1000000)⟩⟩, ⟨.polynomial 101, [15, 92, 19], ⟨268, false, (34149/100000)⟩⟩]
def state57 : List Endpoint := [⟨268, false, (34149/100000)⟩, ⟨247, true, (313663/1000000)⟩, ⟨239, true, (398233/1000000)⟩, ⟨237, true, (158559/500000)⟩, ⟨235, true, (398243/1000000)⟩, ⟨89, true, (144349/200000)⟩, ⟨18, true, (20611/62500)⟩, ⟨58, true, (360693/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 68, [89, 88, 40], ⟨137, true, (78737/250000)⟩⟩, ⟨.polynomial 69, [90, 30, 81], ⟨138, true, (309441/1000000)⟩⟩, ⟨.polynomial 70, [30, 88, 80], ⟨389, true, (95363/250000)⟩⟩, ⟨.polynomial 72, [30, 53, 82], ⟨469, true, (41551/125000)⟩⟩, ⟨.polynomial 102, [59, 85, 44], ⟨156, true, (335333/1000000)⟩⟩, ⟨.polynomial 73, [57, 19, 83], ⟨189, true, (200359/500000)⟩⟩, ⟨.polynomial 74, [26, 85, 84], ⟨689, true, (328519/1000000)⟩⟩, ⟨.polynomial 3, [111, 14, 20, 67, 84], ⟨28, true, (135061/1000000)⟩⟩]
def state58 : List Endpoint := [⟨28, true, (135061/1000000)⟩, ⟨689, true, (328519/1000000)⟩, ⟨189, true, (200359/500000)⟩, ⟨156, true, (335333/1000000)⟩, ⟨469, true, (41551/125000)⟩, ⟨389, true, (95363/250000)⟩, ⟨138, true, (309441/1000000)⟩, ⟨137, true, (78737/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 9, [61, 6, 99, 98, 50], ⟨358, true, (81707/500000)⟩⟩, ⟨.polynomial 81, [111, 90, 109, 66, 39], ⟨357, true, (184739/1000000)⟩⟩, ⟨.polynomial 118, [21, 91, 110, 35, 40], ⟨457, true, (31369/250000)⟩⟩, ⟨.polynomial 83, [20, 4, 109, 55, 19], ⟨69, true, (149993/500000)⟩⟩, ⟨.polynomial 83, [21, 5, 110, 56, 59], ⟨568, true, (299749/1000000)⟩⟩, ⟨.polynomial 103, [106, 6, 64, 92, 47], ⟨269, true, (174387/1000000)⟩⟩, ⟨.polynomial 104, [114, 93, 63, 95, 31], ⟨579, true, (31743/250000)⟩⟩, ⟨.polynomial 17, [7, 12, 20, 112, 87], ⟨38, true, (135359/1000000)⟩⟩]
def state59 : List Endpoint := [⟨38, true, (135359/1000000)⟩, ⟨579, true, (31743/250000)⟩, ⟨269, true, (174387/1000000)⟩, ⟨568, true, (299749/1000000)⟩, ⟨69, true, (149993/500000)⟩, ⟨457, true, (31369/250000)⟩, ⟨357, true, (184739/1000000)⟩, ⟨358, true, (81707/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨38, true, (135359/1000000)⟩, ⟨579, true, (31743/250000)⟩, ⟨269, true, (174387/1000000)⟩, ⟨568, true, (299749/1000000)⟩, ⟨69, true, (149993/500000)⟩, ⟨457, true, (31369/250000)⟩, ⟨357, true, (184739/1000000)⟩, ⟨358, true, (81707/500000)⟩, ⟨28, true, (135061/1000000)⟩, ⟨689, true, (328519/1000000)⟩, ⟨189, true, (200359/500000)⟩, ⟨156, true, (335333/1000000)⟩, ⟨469, true, (41551/125000)⟩, ⟨389, true, (95363/250000)⟩, ⟨137, true, (78737/250000)⟩, ⟨268, false, (34149/100000)⟩, ⟨247, true, (313663/1000000)⟩, ⟨239, true, (398233/1000000)⟩, ⟨237, true, (158559/500000)⟩, ⟨235, true, (398243/1000000)⟩, ⟨89, true, (144349/200000)⟩, ⟨18, true, (20611/62500)⟩, ⟨58, true, (360693/500000)⟩, ⟨568, false, (455499/1000000)⟩, ⟨56, true, (81999/250000)⟩, ⟨48, true, (82273/250000)⟩, ⟨45, true, (193273/500000)⟩, ⟨36, false, (8591/25000)⟩, ⟨25, true, (385291/1000000)⟩, ⟨178, false, (188367/500000)⟩, ⟨278, false, (577009/1000000)⟩, ⟨17, true, (153791/1000000)⟩, ⟨678, true, (142519/1000000)⟩, ⟨78, true, (391093/1000000)⟩, ⟨67, true, (35499/250000)⟩, ⟨26, true, (24897/200000)⟩, ⟨456, true, (203091/1000000)⟩, ⟨16, true, (4493/31250)⟩, ⟨467, true, (127663/1000000)⟩, ⟨368, true, (123441/1000000)⟩, ⟨56, false, (17481/40000)⟩, ⟨689, false, (109323/250000)⟩, ⟨169, true, (207307/1000000)⟩, ⟨478, true, (76617/500000)⟩, ⟨37, false, (144659/250000)⟩, ⟨468, true, (35773/250000)⟩, ⟨167, true, (32237/250000)⟩, ⟨78, false, (545843/1000000)⟩, ⟨69, false, (455859/1000000)⟩, ⟨79, true, (59413/250000)⟩, ⟨479, true, (22349/200000)⟩, ⟨578, true, (237293/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 48, 49, 51, 54, 55, 56, 62, 63, 65, 66, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 87, [2, 62, 76, 63, 41], ⟨279, true, (92341/500000)⟩⟩, ⟨.polynomial 116, [43, 63, 11, 64, 42], ⟨179, true, (12931/100000)⟩⟩, ⟨.polynomial 88, [83, 6, 15, 37, 19, 84, 58], ⟨36, true, (6413/50000)⟩⟩, ⟨.polynomial 89, [80, 23, 66, 11, 2, 85, 50], ⟨269, true, (177447/1000000)⟩⟩, ⟨.polynomial 90, [69, 4, 76, 26, 10, 86, 51], ⟨356, true, (88723/500000)⟩⟩, ⟨.polynomial 117, [86, 17, 18, 85, 22, 50, 61], ⟨346, true, (140757/1000000)⟩⟩, ⟨.polynomial 27, [27, 56, 26, 73, 89, 49, 59], ⟨47, true, (85669/500000)⟩⟩, ⟨.polynomial 105, [28, 8, 17, 91, 90, 58, 66], ⟨157, true, (28867/250000)⟩⟩]
def state60 : List Endpoint := [⟨157, true, (28867/250000)⟩, ⟨47, true, (85669/500000)⟩, ⟨346, true, (140757/1000000)⟩, ⟨356, true, (88723/500000)⟩, ⟨269, true, (177447/1000000)⟩, ⟨36, true, (6413/50000)⟩, ⟨179, true, (12931/100000)⟩, ⟨279, true, (92341/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 28, [90, 9, 17, 92, 28, 73, 56], ⟨578, true, (30021/125000)⟩⟩, ⟨.polynomial 106, [97, 20, 28, 46, 37, 82, 70], ⟨126, true, (141787/1000000)⟩⟩, ⟨.polynomial 94, [79, 24, 17, 77, 85, 2, 39], ⟨345, true, (146591/1000000)⟩⟩, ⟨.polynomial 94, [80, 25, 18, 78, 86, 3, 63], ⟨178, true, (180477/1000000)⟩⟩, ⟨.polynomial 107, [100, 15, 31, 94, 40, 51, 73], ⟨268, true, (64161/500000)⟩⟩, ⟨.polynomial 108, [39, 75, 82, 62, 38, 14, 73], ⟨479, true, (113903/1000000)⟩⟩, ⟨.polynomial 33, [38, 76, 96, 15, 36, 77, 37], ⟨79, true, (120089/500000)⟩⟩, ⟨.polynomial 95, [76, 41, 67], ⟨34, false, (795949/1000000)⟩⟩]
def state61 : List Endpoint := [⟨34, false, (795949/1000000)⟩, ⟨79, true, (120089/500000)⟩, ⟨479, true, (113903/1000000)⟩, ⟨268, true, (64161/500000)⟩, ⟨178, true, (180477/1000000)⟩, ⟨345, true, (146591/1000000)⟩, ⟨126, true, (141787/1000000)⟩, ⟨578, true, (30021/125000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 36, [9, 100, 21], ⟨45, true, (194907/500000)⟩⟩, ⟨.polynomial 43, [99, 76, 26], ⟨69, false, (7109/15625)⟩⟩, ⟨.polynomial 97, [3, 77, 80], ⟨78, false, (543317/1000000)⟩⟩, ⟨.polynomial 97, [52, 4, 81], ⟨89, true, (724271/1000000)⟩⟩, ⟨.polynomial 109, [25, 87, 12], ⟨145, true, (41743/125000)⟩⟩, ⟨.polynomial 99, [59, 7, 84], ⟨469, true, (167283/500000)⟩⟩, ⟨.polynomial 110, [14, 87, 68], ⟨156, true, (42177/125000)⟩⟩, ⟨.polynomial 111, [88, 24, 86], ⟨569, true, (78243/250000)⟩⟩]
def state62 : List Endpoint := [⟨569, true, (78243/250000)⟩, ⟨156, true, (42177/125000)⟩, ⟨469, true, (167283/500000)⟩, ⟨145, true, (41743/125000)⟩, ⟨89, true, (724271/1000000)⟩, ⟨78, false, (543317/1000000)⟩, ⟨69, false, (7109/15625)⟩, ⟨45, true, (194907/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 49, [12, 22, 86], ⟨189, true, (402787/1000000)⟩⟩, ⟨.polynomial 51, [1, 65], ⟨59, true, (17927/100000)⟩⟩, ⟨.polynomial 52, [2, 67], ⟨589, true, (44797/250000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (83257/125000)⟩⟩, ⟨.polynomial 54, [17], ⟨135, false, (853409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [13, 23, 114, 26, 60, 43, 96], ⟨167, true, (129683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [74, 102, 64, 27, 55, 105, 73], ⟨468, true, (18037/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [71, 96, 65, 115, 92, 58], ⟨37, false, (288291/500000)⟩⟩]
def state63 : List Endpoint := [⟨37, false, (288291/500000)⟩, ⟨468, true, (18037/125000)⟩, ⟨167, true, (129683/1000000)⟩, ⟨135, false, (853409/1000000)⟩, ⟨134, false, (83257/125000)⟩, ⟨589, true, (44797/250000)⟩, ⟨59, true, (17927/100000)⟩, ⟨189, true, (402787/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨37, false, (288291/500000)⟩, ⟨468, true, (18037/125000)⟩, ⟨167, true, (129683/1000000)⟩, ⟨135, false, (853409/1000000)⟩, ⟨134, false, (83257/125000)⟩, ⟨589, true, (44797/250000)⟩, ⟨59, true, (17927/100000)⟩, ⟨189, true, (402787/1000000)⟩, ⟨569, true, (78243/250000)⟩, ⟨156, true, (42177/125000)⟩, ⟨469, true, (167283/500000)⟩, ⟨89, true, (724271/1000000)⟩, ⟨78, false, (543317/1000000)⟩, ⟨69, false, (7109/15625)⟩, ⟨45, true, (194907/500000)⟩, ⟨79, true, (120089/500000)⟩, ⟨479, true, (113903/1000000)⟩, ⟨268, true, (64161/500000)⟩, ⟨178, true, (180477/1000000)⟩, ⟨345, true, (146591/1000000)⟩, ⟨126, true, (141787/1000000)⟩, ⟨578, true, (30021/125000)⟩, ⟨157, true, (28867/250000)⟩, ⟨47, true, (85669/500000)⟩, ⟨356, true, (88723/500000)⟩, ⟨269, true, (177447/1000000)⟩, ⟨179, true, (12931/100000)⟩, ⟨279, true, (92341/500000)⟩, ⟨38, true, (135359/1000000)⟩, ⟨568, true, (299749/1000000)⟩, ⟨69, true, (149993/500000)⟩, ⟨689, true, (328519/1000000)⟩, ⟨389, true, (95363/250000)⟩, ⟨137, true, (78737/250000)⟩, ⟨268, false, (34149/100000)⟩, ⟨247, true, (313663/1000000)⟩, ⟨237, true, (158559/500000)⟩, ⟨18, true, (20611/62500)⟩, ⟨56, true, (81999/250000)⟩, ⟨48, true, (82273/250000)⟩, ⟨25, true, (385291/1000000)⟩, ⟨278, false, (577009/1000000)⟩, ⟨17, true, (153791/1000000)⟩, ⟨678, true, (142519/1000000)⟩, ⟨67, true, (35499/250000)⟩, ⟨456, true, (203091/1000000)⟩, ⟨56, false, (17481/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 35, 36, 41, 45, 46, 47, 48, 50, 53, 56, 57, 60, 62, 63, 64, 66, 68, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [46, 60, 44, 79, 81, 24], ⟨357, true, (37089/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [47, 61, 45, 80, 15, 46], ⟨457, true, (126171/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 62, 46, 81, 41, 66, 3], ⟨478, true, (38539/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [58, 32, 80, 41, 81, 64, 10], ⟨169, true, (104463/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [59, 33, 81, 42, 58, 9], ⟨689, false, (218243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 48, 82, 49, 88, 41, 81], ⟨236, true, (65681/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [60, 37, 36, 83, 61, 12], ⟨56, false, (217977/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [61, 38, 37, 84, 21, 71, 70], ⟨456, true, (25531/125000)⟩⟩]
def state64 : List Endpoint := [⟨456, true, (25531/125000)⟩, ⟨56, false, (217977/500000)⟩, ⟨236, true, (65681/500000)⟩, ⟨689, false, (218243/500000)⟩, ⟨169, true, (104463/500000)⟩, ⟨478, true, (38539/250000)⟩, ⟨457, true, (126171/1000000)⟩, ⟨357, true, (37089/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [61, 18, 33, 83, 84, 78, 40], ⟨368, true, (61803/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [62, 25, 36, 44, 85, 79, 41], ⟨378, true, (7849/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [62, 69, 27, 30, 45, 72, 7], ⟨467, true, (64031/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [52, 54, 28, 83, 93, 53, 48], ⟨16, true, (72341/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 21, 80, 36, 95, 52, 94], ⟨26, true, (31213/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 35, 46, 12, 96, 53, 95], ⟨27, true, (200869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 36, 76, 12, 94, 52, 2], ⟨67, true, (28487/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 41, 31, 77, 54, 52, 26], ⟨78, true, (393773/1000000)⟩⟩]
def state65 : List Endpoint := [⟨78, true, (393773/1000000)⟩, ⟨67, true, (28487/200000)⟩, ⟨27, true, (200869/1000000)⟩, ⟨26, true, (31213/250000)⟩, ⟨16, true, (72341/500000)⟩, ⟨467, true, (64031/500000)⟩, ⟨378, true, (7849/40000)⟩, ⟨368, true, (61803/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 42, 32, 78, 17, 75, 47], ⟨678, true, (35779/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 74, 75, 0, 5, 54, 95], ⟨17, true, (7723/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 75, 76, 1, 95, 31], ⟨67, false, (120641/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 76, 77, 2, 53, 70], ⟨278, false, (575753/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 77, 78, 3, 45, 91], ⟨279, true, (7427/40000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 78, 79, 4, 80, 69], ⟨178, false, (75231/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 79, 80, 5, 18, 29], ⟨179, true, (65167/500000)⟩⟩, ⟨.polynomial 56, [9, 102, 96], ⟨25, true, (386869/1000000)⟩⟩]
def state66 : List Endpoint := [⟨25, true, (386869/1000000)⟩, ⟨179, true, (65167/500000)⟩, ⟨178, false, (75231/200000)⟩, ⟨279, true, (7427/40000)⟩, ⟨278, false, (575753/1000000)⟩, ⟨67, false, (120641/500000)⟩, ⟨17, true, (7723/50000)⟩, ⟨678, true, (35779/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨25, true, (386869/1000000)⟩, ⟨179, true, (65167/500000)⟩, ⟨178, false, (75231/200000)⟩, ⟨279, true, (7427/40000)⟩, ⟨278, false, (575753/1000000)⟩, ⟨67, false, (120641/500000)⟩, ⟨17, true, (7723/50000)⟩, ⟨678, true, (35779/250000)⟩, ⟨78, true, (393773/1000000)⟩, ⟨67, true, (28487/200000)⟩, ⟨26, true, (31213/250000)⟩, ⟨16, true, (72341/500000)⟩, ⟨467, true, (64031/500000)⟩, ⟨378, true, (7849/40000)⟩, ⟨368, true, (61803/500000)⟩, ⟨456, true, (25531/125000)⟩, ⟨56, false, (217977/500000)⟩, ⟨236, true, (65681/500000)⟩, ⟨689, false, (218243/500000)⟩, ⟨169, true, (104463/500000)⟩, ⟨478, true, (38539/250000)⟩, ⟨457, true, (126171/1000000)⟩, ⟨37, false, (288291/500000)⟩, ⟨468, true, (18037/125000)⟩, ⟨167, true, (129683/1000000)⟩, ⟨134, false, (83257/125000)⟩, ⟨569, true, (78243/250000)⟩, ⟨78, false, (543317/1000000)⟩, ⟨69, false, (7109/15625)⟩, ⟨79, true, (120089/500000)⟩, ⟨479, true, (113903/1000000)⟩, ⟨178, true, (180477/1000000)⟩, ⟨345, true, (146591/1000000)⟩, ⟨578, true, (30021/125000)⟩, ⟨157, true, (28867/250000)⟩, ⟨47, true, (85669/500000)⟩, ⟨356, true, (88723/500000)⟩, ⟨269, true, (177447/1000000)⟩, ⟨38, true, (135359/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 32, 36, 37, 39, 40, 42, 43, 45, 46, 47, 48, 49, 52, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 112, [22, 9, 59], ⟨36, false, (341147/1000000)⟩⟩, ⟨.polynomial 57, [36, 72, 22], ⟨45, true, (390509/1000000)⟩⟩, ⟨.polynomial 58, [74, 71, 25], ⟨48, true, (41287/125000)⟩⟩, ⟨.polynomial 59, [74, 12, 55], ⟨56, true, (65687/200000)⟩⟩, ⟨.polynomial 0, [51, 0, 73], ⟨568, false, (22753/50000)⟩⟩, ⟨.polynomial 113, [76, 13, 38], ⟨58, true, (726941/1000000)⟩⟩, ⟨.polynomial 60, [17, 75, 57], ⟨18, true, (165341/500000)⟩⟩, ⟨.polynomial 114, [15, 36, 56], ⟨89, true, (726951/1000000)⟩⟩]
def state67 : List Endpoint := [⟨89, true, (726951/1000000)⟩, ⟨18, true, (165341/500000)⟩, ⟨58, true, (726941/1000000)⟩, ⟨568, false, (22753/50000)⟩, ⟨56, true, (65687/200000)⟩, ⟨48, true, (41287/125000)⟩, ⟨45, true, (390509/1000000)⟩, ⟨36, false, (341147/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 100, [25, 74, 44], ⟨235, true, (25113/62500)⟩⟩, ⟨.polynomial 61, [26, 73, 68], ⟨237, true, (158681/500000)⟩⟩, ⟨.polynomial 62, [27, 47, 68], ⟨239, true, (401809/1000000)⟩⟩, ⟨.polynomial 64, [78, 75, 23], ⟨247, true, (157031/500000)⟩⟩, ⟨.polynomial 101, [16, 76, 19], ⟨268, false, (339637/1000000)⟩⟩, ⟨.polynomial 68, [73, 72, 37], ⟨137, true, (315683/1000000)⟩⟩, ⟨.polynomial 69, [74, 28, 65], ⟨138, true, (154803/500000)⟩⟩, ⟨.polynomial 70, [28, 72, 64], ⟨389, true, (15289/40000)⟩⟩]
def state68 : List Endpoint := [⟨389, true, (15289/40000)⟩, ⟨138, true, (154803/500000)⟩, ⟨137, true, (315683/1000000)⟩, ⟨268, false, (339637/1000000)⟩, ⟨247, true, (157031/500000)⟩, ⟨239, true, (401809/1000000)⟩, ⟨237, true, (158681/500000)⟩, ⟨235, true, (25113/62500)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 72, [28, 46, 66], ⟨469, true, (66993/200000)⟩⟩, ⟨.polynomial 102, [51, 69, 41], ⟨156, true, (338151/1000000)⟩⟩, ⟨.polynomial 73, [49, 19, 67], ⟨189, true, (403811/1000000)⟩⟩, ⟨.polynomial 74, [26, 69, 68], ⟨689, true, (82279/250000)⟩⟩, ⟨.polynomial 3, [95, 14, 20, 58, 68], ⟨28, true, (34219/250000)⟩⟩, ⟨.polynomial 9, [53, 6, 83, 82, 46], ⟨358, true, (82521/500000)⟩⟩, ⟨.polynomial 81, [95, 74, 93, 58, 38], ⟨357, true, (185901/1000000)⟩⟩, ⟨.polynomial 118, [21, 75, 94, 38, 39], ⟨457, true, (31719/250000)⟩⟩]
def state69 : List Endpoint := [⟨457, true, (31719/250000)⟩, ⟨357, true, (185901/1000000)⟩, ⟨358, true, (82521/500000)⟩, ⟨28, true, (34219/250000)⟩, ⟨689, true, (82279/250000)⟩, ⟨189, true, (403811/1000000)⟩, ⟨156, true, (338151/1000000)⟩, ⟨469, true, (66993/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 83, [20, 4, 93, 50, 19], ⟨69, true, (301497/1000000)⟩⟩, ⟨.polynomial 83, [21, 5, 94, 51, 53], ⟨568, true, (301553/1000000)⟩⟩, ⟨.polynomial 104, [97, 76, 55, 78, 31], ⟨579, true, (6421/50000)⟩⟩, ⟨.polynomial 17, [6, 11, 19, 95, 70], ⟨38, true, (68411/500000)⟩⟩, ⟨.polynomial 116, [47, 77, 9, 78, 46], ⟨179, true, (16319/125000)⟩⟩, ⟨.polynomial 88, [97, 4, 13, 39, 18, 98, 72], ⟨36, true, (129069/1000000)⟩⟩, ⟨.polynomial 89, [94, 22, 80, 9, 33, 99, 57], ⟨269, true, (44911/250000)⟩⟩, ⟨.polynomial 90, [83, 3, 90, 25, 8, 100, 58], ⟨356, true, (179671/1000000)⟩⟩]
def state70 : List Endpoint := [⟨356, true, (179671/1000000)⟩, ⟨269, true, (44911/250000)⟩, ⟨36, true, (129069/1000000)⟩, ⟨179, true, (16319/125000)⟩, ⟨38, true, (68411/500000)⟩, ⟨579, true, (6421/50000)⟩, ⟨568, true, (301553/1000000)⟩, ⟨69, true, (301497/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 117, [100, 15, 16, 99, 21, 55, 75], ⟨346, true, (71123/500000)⟩⟩, ⟨.polynomial 27, [26, 63, 25, 87, 103, 53, 73], ⟨47, true, (34669/200000)⟩⟩, ⟨.polynomial 105, [27, 7, 15, 105, 104, 67, 80], ⟨157, true, (116779/1000000)⟩⟩, ⟨.polynomial 28, [104, 8, 15, 106, 27, 87, 63], ⟨578, true, (60529/250000)⟩⟩, ⟨.polynomial 106, [111, 18, 27, 47, 36, 96, 84], ⟨126, true, (143253/1000000)⟩⟩, ⟨.polynomial 94, [93, 23, 15, 91, 99, 2, 39], ⟨345, true, (5909/40000)⟩⟩, ⟨.polynomial 94, [94, 24, 16, 92, 100, 3, 77], ⟨178, true, (90797/500000)⟩⟩, ⟨.polynomial 107, [114, 13, 30, 108, 39, 53, 87], ⟨268, true, (129187/1000000)⟩⟩]
def state71 : List Endpoint := [⟨268, true, (129187/1000000)⟩, ⟨178, true, (90797/500000)⟩, ⟨345, true, (5909/40000)⟩, ⟨126, true, (143253/1000000)⟩, ⟨578, true, (60529/250000)⟩, ⟨157, true, (116779/1000000)⟩, ⟨47, true, (34669/200000)⟩, ⟨346, true, (71123/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨268, true, (129187/1000000)⟩, ⟨178, true, (90797/500000)⟩, ⟨345, true, (5909/40000)⟩, ⟨126, true, (143253/1000000)⟩, ⟨578, true, (60529/250000)⟩, ⟨157, true, (116779/1000000)⟩, ⟨47, true, (34669/200000)⟩, ⟨346, true, (71123/500000)⟩, ⟨356, true, (179671/1000000)⟩, ⟨269, true, (44911/250000)⟩, ⟨36, true, (129069/1000000)⟩, ⟨179, true, (16319/125000)⟩, ⟨38, true, (68411/500000)⟩, ⟨579, true, (6421/50000)⟩, ⟨568, true, (301553/1000000)⟩, ⟨69, true, (301497/1000000)⟩, ⟨457, true, (31719/250000)⟩, ⟨689, true, (82279/250000)⟩, ⟨389, true, (15289/40000)⟩, ⟨137, true, (315683/1000000)⟩, ⟨268, false, (339637/1000000)⟩, ⟨247, true, (157031/500000)⟩, ⟨237, true, (158681/500000)⟩, ⟨18, true, (165341/500000)⟩, ⟨58, true, (726941/1000000)⟩, ⟨568, false, (22753/50000)⟩, ⟨56, true, (65687/200000)⟩, ⟨48, true, (41287/125000)⟩, ⟨45, true, (390509/1000000)⟩, ⟨36, false, (341147/1000000)⟩, ⟨25, true, (386869/1000000)⟩, ⟨279, true, (7427/40000)⟩, ⟨278, false, (575753/1000000)⟩, ⟨17, true, (7723/50000)⟩, ⟨678, true, (35779/250000)⟩, ⟨78, true, (393773/1000000)⟩, ⟨67, true, (28487/200000)⟩, ⟨467, true, (64031/500000)⟩, ⟨456, true, (25531/125000)⟩, ⟨56, false, (217977/500000)⟩, ⟨689, false, (218243/500000)⟩, ⟨478, true, (38539/250000)⟩, ⟨37, false, (288291/500000)⟩, ⟨167, true, (129683/1000000)⟩, ⟨79, true, (120089/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 26, 27, 28, 30, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 46, 47, 48, 49, 52, 55, 56, 58, 60, 62, 64, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 108, [28, 55, 62, 44, 27, 13, 53], ⟨479, true, (7207/62500)⟩⟩, ⟨.polynomial 33, [27, 56, 76, 14, 25, 57, 26], ⟨79, true, (24193/100000)⟩⟩, ⟨.polynomial 95, [56, 30, 47], ⟨34, false, (395993/500000)⟩⟩, ⟨.polynomial 36, [9, 80, 19], ⟨45, true, (393221/1000000)⟩⟩, ⟨.polynomial 40, [81, 57, 8], ⟨78, false, (541379/1000000)⟩⟩, ⟨.polynomial 43, [80, 57, 22], ⟨69, false, (454379/1000000)⟩⟩, ⟨.polynomial 97, [41, 4, 61], ⟨89, true, (728703/1000000)⟩⟩, ⟨.polynomial 109, [23, 67, 12], ⟨145, true, (67331/200000)⟩⟩]
def state72 : List Endpoint := [⟨145, true, (67331/200000)⟩, ⟨89, true, (728703/1000000)⟩, ⟨69, false, (454379/1000000)⟩, ⟨78, false, (541379/1000000)⟩, ⟨45, true, (393221/1000000)⟩, ⟨34, false, (395993/500000)⟩, ⟨79, true, (24193/100000)⟩, ⟨479, true, (7207/62500)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 99, [45, 7, 64], ⟨469, true, (168187/500000)⟩⟩, ⟨.polynomial 110, [14, 67, 52], ⟨156, true, (169731/500000)⟩⟩, ⟨.polynomial 111, [68, 23, 66], ⟨569, true, (15721/50000)⟩⟩, ⟨.polynomial 49, [12, 22, 66], ⟨189, true, (202573/500000)⟩⟩, ⟨.polynomial 51, [1, 51], ⟨59, true, (180429/1000000)⟩⟩, ⟨.polynomial 52, [2, 53], ⟨589, true, (36053/200000)⟩⟩, ⟨.polynomial 53, [6], ⟨134, false, (132669/200000)⟩⟩, ⟨.polynomial 54, [17], ⟨135, false, (34091/40000)⟩⟩]
def state73 : List Endpoint := [⟨135, false, (34091/40000)⟩, ⟨134, false, (132669/200000)⟩, ⟨589, true, (36053/200000)⟩, ⟨59, true, (180429/1000000)⟩, ⟨189, true, (202573/500000)⟩, ⟨569, true, (15721/50000)⟩, ⟨156, true, (169731/500000)⟩, ⟨469, true, (168187/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [13, 23, 94, 26, 49, 35, 76], ⟨167, true, (130187/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 82, 53, 27, 44, 85, 58], ⟨468, true, (36241/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [57, 76, 54, 95, 72, 47], ⟨37, false, (575313/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [58, 77, 55, 96, 98, 27], ⟨357, true, (23297/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [59, 78, 56, 97, 16, 58], ⟨457, true, (25491/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [60, 79, 57, 98, 48, 83, 3], ⟨478, true, (77353/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 36, 97, 48, 98, 81, 10], ⟨169, true, (41993/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [76, 37, 98, 49, 75, 9], ⟨689, false, (435933/1000000)⟩⟩]
def state74 : List Endpoint := [⟨689, false, (435933/1000000)⟩, ⟨169, true, (41993/200000)⟩, ⟨478, true, (77353/500000)⟩, ⟨457, true, (25491/200000)⟩, ⟨357, true, (23297/125000)⟩, ⟨37, false, (575313/1000000)⟩, ⟨468, true, (36241/250000)⟩, ⟨167, true, (130187/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 58, 99, 60, 105, 46, 98], ⟨236, true, (131541/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [77, 42, 40, 100, 78, 12], ⟨56, false, (217617/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [78, 43, 41, 101, 22, 88, 87], ⟨456, true, (20573/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 18, 36, 100, 101, 95, 45], ⟨368, true, (15461/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 27, 59, 49, 102, 96, 46], ⟨378, true, (98317/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [79, 86, 29, 32, 50, 89, 7], ⟨467, true, (128309/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [62, 64, 30, 100, 110, 63, 53], ⟨16, true, (72591/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 21, 97, 39, 112, 61, 111], ⟨26, true, (62533/500000)⟩⟩]
def state75 : List Endpoint := [⟨26, true, (62533/500000)⟩, ⟨16, true, (72591/500000)⟩, ⟨467, true, (128309/1000000)⟩, ⟨378, true, (98317/500000)⟩, ⟨368, true, (15461/125000)⟩, ⟨456, true, (20573/100000)⟩, ⟨56, false, (217617/500000)⟩, ⟨236, true, (131541/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨26, true, (62533/500000)⟩, ⟨16, true, (72591/500000)⟩, ⟨467, true, (128309/1000000)⟩, ⟨378, true, (98317/500000)⟩, ⟨368, true, (15461/125000)⟩, ⟨456, true, (20573/100000)⟩, ⟨56, false, (217617/500000)⟩, ⟨236, true, (131541/1000000)⟩, ⟨689, false, (435933/1000000)⟩, ⟨169, true, (41993/200000)⟩, ⟨478, true, (77353/500000)⟩, ⟨457, true, (25491/200000)⟩, ⟨357, true, (23297/125000)⟩, ⟨37, false, (575313/1000000)⟩, ⟨468, true, (36241/250000)⟩, ⟨167, true, (130187/1000000)⟩, ⟨135, false, (34091/40000)⟩, ⟨134, false, (132669/200000)⟩, ⟨189, true, (202573/500000)⟩, ⟨569, true, (15721/50000)⟩, ⟨89, true, (728703/1000000)⟩, ⟨69, false, (454379/1000000)⟩, ⟨78, false, (541379/1000000)⟩, ⟨79, true, (24193/100000)⟩, ⟨479, true, (7207/62500)⟩, ⟨178, true, (90797/500000)⟩, ⟨345, true, (5909/40000)⟩, ⟨578, true, (60529/250000)⟩, ⟨157, true, (116779/1000000)⟩, ⟨47, true, (34669/200000)⟩, ⟨356, true, (179671/1000000)⟩, ⟨269, true, (44911/250000)⟩, ⟨179, true, (16319/125000)⟩, ⟨38, true, (68411/500000)⟩, ⟨689, true, (82279/250000)⟩, ⟨137, true, (315683/1000000)⟩, ⟨268, false, (339637/1000000)⟩, ⟨18, true, (165341/500000)⟩, ⟨56, true, (65687/200000)⟩, ⟨48, true, (41287/125000)⟩, ⟨25, true, (386869/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 25, 26, 27, 30, 31, 33, 34, 36, 37, 38, 40, 41, 43, 44, 49, 51, 52, 55, 58, 59, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 28, 35, 12, 77, 40, 76], ⟨27, true, (201849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 29, 57, 12, 75, 39, 2], ⟨67, true, (142733/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [45, 34, 26, 58, 41, 39, 22], ⟨78, true, (79089/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 35, 27, 59, 17, 56, 37], ⟨678, true, (143479/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 55, 56, 0, 5, 41, 76], ⟨17, true, (77419/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 56, 57, 1, 76, 26], ⟨67, false, (240669/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 57, 58, 2, 42, 51], ⟨278, false, (574977/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 58, 59, 3, 38, 72], ⟨279, true, (186379/1000000)⟩⟩]
def state76 : List Endpoint := [⟨279, true, (186379/1000000)⟩, ⟨278, false, (574977/1000000)⟩, ⟨67, false, (240669/1000000)⟩, ⟨17, true, (77419/500000)⟩, ⟨678, true, (143479/1000000)⟩, ⟨78, true, (79089/200000)⟩, ⟨67, true, (142733/1000000)⟩, ⟨27, true, (201849/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 59, 60, 4, 61, 50], ⟨178, false, (375757/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 60, 61, 5, 18, 27], ⟨179, true, (5249/40000)⟩⟩, ⟨.polynomial 56, [9, 83, 77], ⟨25, true, (387849/1000000)⟩⟩, ⟨.polynomial 112, [24, 9, 72], ⟨36, false, (16979/50000)⟩⟩, ⟨.polynomial 57, [41, 85, 23], ⟨45, true, (1969/5000)⟩⟩, ⟨.polynomial 58, [87, 84, 27], ⟨48, true, (82741/250000)⟩⟩, ⟨.polynomial 59, [87, 12, 68], ⟨56, true, (328733/1000000)⟩⟩, ⟨.polynomial 0, [64, 0, 86], ⟨568, false, (227381/500000)⟩⟩]
def state77 : List Endpoint := [⟨568, false, (227381/500000)⟩, ⟨56, true, (328733/1000000)⟩, ⟨48, true, (82741/250000)⟩, ⟨45, true, (1969/5000)⟩, ⟨36, false, (16979/50000)⟩, ⟨25, true, (387849/1000000)⟩, ⟨179, true, (5249/40000)⟩, ⟨178, false, (375757/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 113, [89, 13, 43], ⟨58, true, (730561/1000000)⟩⟩, ⟨.polynomial 60, [18, 88, 70], ⟨18, true, (165591/500000)⟩⟩, ⟨.polynomial 114, [15, 41, 69], ⟨89, true, (5843/8000)⟩⟩, ⟨.polynomial 100, [26, 87, 49], ⟨235, true, (101053/250000)⟩⟩, ⟨.polynomial 61, [27, 86, 81], ⟨237, true, (317541/1000000)⟩⟩, ⟨.polynomial 62, [28, 52, 81], ⟨239, true, (80837/200000)⟩⟩, ⟨.polynomial 64, [91, 88, 24], ⟨247, true, (314309/1000000)⟩⟩, ⟨.polynomial 101, [16, 89, 19], ⟨268, false, (169249/500000)⟩⟩]
def state78 : List Endpoint := [⟨268, false, (169249/500000)⟩, ⟨247, true, (314309/1000000)⟩, ⟨239, true, (80837/200000)⟩, ⟨237, true, (317541/1000000)⟩, ⟨235, true, (101053/250000)⟩, ⟨89, true, (5843/8000)⟩, ⟨18, true, (165591/500000)⟩, ⟨58, true, (730561/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 68, [86, 85, 39], ⟨137, true, (316187/1000000)⟩⟩, ⟨.polynomial 69, [87, 29, 78], ⟨138, true, (38711/125000)⟩⟩, ⟨.polynomial 70, [29, 85, 77], ⟨389, true, (191317/500000)⟩⟩, ⟨.polynomial 72, [29, 51, 79], ⟨469, true, (336621/1000000)⟩⟩, ⟨.polynomial 102, [56, 82, 43], ⟨156, true, (169983/500000)⟩⟩, ⟨.polynomial 73, [54, 19, 80], ⟨189, true, (405819/1000000)⟩⟩, ⟨.polynomial 74, [26, 82, 81], ⟨689, true, (329479/1000000)⟩⟩, ⟨.polynomial 3, [108, 14, 20, 64, 81], ⟨28, true, (138059/1000000)⟩⟩]
def state79 : List Endpoint := [⟨28, true, (138059/1000000)⟩, ⟨689, true, (329479/1000000)⟩, ⟨189, true, (405819/1000000)⟩, ⟨156, true, (169983/500000)⟩, ⟨469, true, (336621/1000000)⟩, ⟨389, true, (191317/500000)⟩, ⟨138, true, (38711/125000)⟩, ⟨137, true, (316187/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 9, [58, 6, 96, 95, 49], ⟨358, true, (20783/125000)⟩⟩, ⟨.polynomial 81, [108, 87, 106, 63, 39], ⟨357, true, (46671/250000)⟩⟩, ⟨.polynomial 118, [21, 88, 107, 39, 40], ⟨457, true, (64053/500000)⟩⟩, ⟨.polynomial 83, [20, 4, 106, 54, 19], ⟨69, true, (302469/1000000)⟩⟩, ⟨.polynomial 83, [21, 5, 107, 55, 57], ⟨568, true, (75681/250000)⟩⟩, ⟨.polynomial 104, [110, 89, 60, 91, 31], ⟨579, true, (8089/62500)⟩⟩, ⟨.polynomial 17, [6, 11, 19, 108, 83], ⟨38, true, (27553/200000)⟩⟩, ⟨.polynomial 116, [48, 90, 9, 91, 47], ⟨179, true, (16421/125000)⟩⟩]
def state80 : List Endpoint := [⟨179, true, (16421/125000)⟩, ⟨38, true, (27553/200000)⟩, ⟨579, true, (8089/62500)⟩, ⟨568, true, (75681/250000)⟩, ⟨69, true, (302469/1000000)⟩, ⟨457, true, (64053/500000)⟩, ⟨357, true, (46671/250000)⟩, ⟨358, true, (20783/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 88, [110, 4, 13, 40, 18, 111, 85], ⟨36, true, (16197/125000)⟩⟩, ⟨.polynomial 89, [107, 22, 93, 9, 33, 112, 63], ⟨269, true, (181199/1000000)⟩⟩, ⟨.polynomial 90, [96, 3, 103, 25, 8, 113, 64], ⟨356, true, (181233/1000000)⟩⟩, ⟨.polynomial 117, [113, 15, 16, 112, 21, 57, 88], ⟨346, true, (35791/250000)⟩⟩, ⟨.polynomial 27, [26, 68, 25, 100, 116, 54, 86], ⟨47, true, (2183/12500)⟩⟩, ⟨.polynomial 105, [27, 7, 15, 118, 117, 72, 93], ⟨157, true, (117651/1000000)⟩⟩, ⟨.polynomial 28, [117, 8, 15, 119, 27, 100, 67], ⟨578, true, (48683/200000)⟩⟩, ⟨.polynomial 106, [124, 18, 27, 48, 36, 109, 97], ⟨126, true, (144177/1000000)⟩⟩]
def state81 : List Endpoint := [⟨126, true, (144177/1000000)⟩, ⟨578, true, (48683/200000)⟩, ⟨157, true, (117651/1000000)⟩, ⟨47, true, (2183/12500)⟩, ⟨346, true, (35791/250000)⟩, ⟨356, true, (181233/1000000)⟩, ⟨269, true, (181199/1000000)⟩, ⟨36, true, (16197/125000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨126, true, (144177/1000000)⟩, ⟨578, true, (48683/200000)⟩, ⟨157, true, (117651/1000000)⟩, ⟨47, true, (2183/12500)⟩, ⟨346, true, (35791/250000)⟩, ⟨356, true, (181233/1000000)⟩, ⟨269, true, (181199/1000000)⟩, ⟨36, true, (16197/125000)⟩, ⟨179, true, (16421/125000)⟩, ⟨38, true, (27553/200000)⟩, ⟨579, true, (8089/62500)⟩, ⟨568, true, (75681/250000)⟩, ⟨69, true, (302469/1000000)⟩, ⟨457, true, (64053/500000)⟩, ⟨358, true, (20783/125000)⟩, ⟨689, true, (329479/1000000)⟩, ⟨389, true, (191317/500000)⟩, ⟨137, true, (316187/1000000)⟩, ⟨268, false, (169249/500000)⟩, ⟨247, true, (314309/1000000)⟩, ⟨237, true, (317541/1000000)⟩, ⟨235, true, (101053/250000)⟩, ⟨18, true, (165591/500000)⟩, ⟨58, true, (730561/1000000)⟩, ⟨568, false, (227381/500000)⟩, ⟨56, true, (328733/1000000)⟩, ⟨48, true, (82741/250000)⟩, ⟨45, true, (1969/5000)⟩, ⟨36, false, (16979/50000)⟩, ⟨25, true, (387849/1000000)⟩, ⟨178, false, (375757/1000000)⟩, ⟨279, true, (186379/1000000)⟩, ⟨278, false, (574977/1000000)⟩, ⟨17, true, (77419/500000)⟩, ⟨678, true, (143479/1000000)⟩, ⟨78, true, (79089/200000)⟩, ⟨67, true, (142733/1000000)⟩, ⟨467, true, (128309/1000000)⟩, ⟨368, true, (15461/125000)⟩, ⟨456, true, (20573/100000)⟩, ⟨56, false, (217617/500000)⟩, ⟨689, false, (435933/1000000)⟩, ⟨478, true, (77353/500000)⟩, ⟨37, false, (575313/1000000)⟩, ⟨167, true, (130187/1000000)⟩, ⟨569, true, (15721/50000)⟩, ⟨79, true, (24193/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 21, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 45, 46, 50, 52, 53, 54, 56, 58, 61, 63, 67, 71, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 94, [64, 17, 14, 62, 70, 2, 30], ⟨345, true, (5941/40000)⟩⟩, ⟨.polynomial 94, [65, 18, 15, 63, 71, 3, 48], ⟨178, true, (182383/1000000)⟩⟩, ⟨.polynomial 107, [85, 13, 23, 79, 31, 40, 58], ⟨268, true, (129741/1000000)⟩⟩, ⟨.polynomial 108, [30, 60, 67, 49, 29, 13, 58], ⟨479, true, (29081/250000)⟩⟩, ⟨.polynomial 33, [29, 61, 81, 14, 27, 62, 28], ⟨79, true, (48619/200000)⟩⟩, ⟨.polynomial 95, [61, 32, 52], ⟨34, false, (157739/200000)⟩⟩, ⟨.polynomial 36, [9, 85, 19], ⟨45, true, (197873/500000)⟩⟩, ⟨.polynomial 119, [47, 19, 52], ⟨59, true, (36331/200000)⟩⟩]
def state82 : List Endpoint := [⟨59, true, (36331/200000)⟩, ⟨45, true, (197873/500000)⟩, ⟨34, false, (157739/200000)⟩, ⟨79, true, (48619/200000)⟩, ⟨479, true, (29081/250000)⟩, ⟨268, true, (129741/1000000)⟩, ⟨178, true, (182383/1000000)⟩, ⟨345, true, (5941/40000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 40, [87, 63, 9], ⟨78, false, (6751/12500)⟩⟩, ⟨.polynomial 43, [86, 63, 24], ⟨69, false, (7094/15625)⟩⟩, ⟨.polynomial 97, [45, 5, 67], ⟨89, true, (36577/50000)⟩⟩, ⟨.polynomial 109, [24, 73, 13], ⟨145, true, (338757/1000000)⟩⟩, ⟨.polynomial 99, [49, 8, 70], ⟨469, true, (337633/1000000)⟩⟩, ⟨.polynomial 110, [15, 73, 57], ⟨156, true, (170419/500000)⟩⟩, ⟨.polynomial 111, [74, 24, 72], ⟨569, true, (9857/31250)⟩⟩, ⟨.polynomial 120, [26, 0, 56], ⟨589, true, (36443/200000)⟩⟩]
def state83 : List Endpoint := [⟨589, true, (36443/200000)⟩, ⟨569, true, (9857/31250)⟩, ⟨156, true, (170419/500000)⟩, ⟨469, true, (337633/1000000)⟩, ⟨145, true, (338757/1000000)⟩, ⟨89, true, (36577/50000)⟩, ⟨69, false, (7094/15625)⟩, ⟨78, false, (6751/12500)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 49, [14, 24, 73], ⟨189, true, (406751/1000000)⟩⟩, ⟨.polynomial 53, [5], ⟨134, false, (661243/1000000)⟩⟩, ⟨.polynomial 54, [17], ⟨135, false, (34059/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [13, 23, 99, 26, 52, 36, 81], ⟨167, true, (65271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [63, 87, 56, 27, 46, 90, 62], ⟨468, true, (29073/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [61, 81, 57, 100, 77, 49], ⟨37, false, (7181/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [62, 82, 58, 101, 103, 27], ⟨357, true, (93509/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [63, 83, 59, 102, 16, 62], ⟨457, true, (64261/500000)⟩⟩]
def state84 : List Endpoint := [⟨457, true, (64261/500000)⟩, ⟨357, true, (93509/500000)⟩, ⟨37, false, (7181/12500)⟩, ⟨468, true, (29073/200000)⟩, ⟨167, true, (65271/500000)⟩, ⟨135, false, (34059/40000)⟩, ⟨134, false, (661243/1000000)⟩, ⟨189, true, (406751/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [64, 84, 60, 103, 50, 88, 3], ⟨478, true, (38759/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [80, 36, 102, 50, 103, 86, 8], ⟨169, true, (210673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [81, 37, 103, 51, 80, 10], ⟨689, false, (108857/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 61, 104, 63, 110, 47, 103], ⟨236, true, (26333/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [82, 43, 40, 105, 83, 20], ⟨56, false, (434741/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [83, 44, 41, 106, 22, 93, 92], ⟨456, true, (206803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [83, 17, 36, 105, 106, 100, 46], ⟨368, true, (123731/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 27, 62, 50, 107, 101, 47], ⟨378, true, (98431/500000)⟩⟩]
def state85 : List Endpoint := [⟨378, true, (98431/500000)⟩, ⟨368, true, (123731/1000000)⟩, ⟨456, true, (206803/1000000)⟩, ⟨56, false, (434741/1000000)⟩, ⟨236, true, (26333/200000)⟩, ⟨689, false, (108857/250000)⟩, ⟨169, true, (210673/1000000)⟩, ⟨478, true, (38759/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨378, true, (98431/500000)⟩, ⟨368, true, (123731/1000000)⟩, ⟨456, true, (206803/1000000)⟩, ⟨56, false, (434741/1000000)⟩, ⟨236, true, (26333/200000)⟩, ⟨689, false, (108857/250000)⟩, ⟨169, true, (210673/1000000)⟩, ⟨478, true, (38759/250000)⟩, ⟨457, true, (64261/500000)⟩, ⟨357, true, (93509/500000)⟩, ⟨37, false, (7181/12500)⟩, ⟨468, true, (29073/200000)⟩, ⟨167, true, (65271/500000)⟩, ⟨135, false, (34059/40000)⟩, ⟨134, false, (661243/1000000)⟩, ⟨189, true, (406751/1000000)⟩, ⟨569, true, (9857/31250)⟩, ⟨156, true, (170419/500000)⟩, ⟨89, true, (36577/50000)⟩, ⟨69, false, (7094/15625)⟩, ⟨78, false, (6751/12500)⟩, ⟨79, true, (48619/200000)⟩, ⟨479, true, (29081/250000)⟩, ⟨268, true, (129741/1000000)⟩, ⟨178, true, (182383/1000000)⟩, ⟨345, true, (5941/40000)⟩, ⟨126, true, (144177/1000000)⟩, ⟨578, true, (48683/200000)⟩, ⟨157, true, (117651/1000000)⟩, ⟨47, true, (2183/12500)⟩, ⟨356, true, (181233/1000000)⟩, ⟨269, true, (181199/1000000)⟩, ⟨179, true, (16421/125000)⟩, ⟨38, true, (27553/200000)⟩, ⟨689, true, (329479/1000000)⟩, ⟨137, true, (316187/1000000)⟩, ⟨268, false, (169249/500000)⟩, ⟨247, true, (314309/1000000)⟩, ⟨18, true, (165591/500000)⟩, ⟨56, true, (328733/1000000)⟩, ⟨48, true, (82741/250000)⟩, ⟨25, true, (387849/1000000)⟩, ⟨278, false, (574977/1000000)⟩, ⟨17, true, (77419/500000)⟩, ⟨678, true, (143479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 47, 49, 50, 51, 54, 57, 58, 61, 64, 65, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [50, 57, 23, 26, 37, 60, 7], ⟨467, true, (128463/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [43, 45, 24, 71, 81, 44, 39], ⟨16, true, (72739/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 19, 68, 32, 83, 43, 82], ⟨26, true, (31301/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 31, 38, 12, 84, 44, 83], ⟨27, true, (202489/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 32, 64, 12, 82, 43, 2], ⟨67, true, (4467/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 37, 27, 65, 45, 43, 23], ⟨78, true, (198217/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 38, 28, 66, 17, 63, 40], ⟨678, true, (28741/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 62, 63, 0, 5, 45, 83], ⟨17, true, (3877/25000)⟩⟩]
def state86 : List Endpoint := [⟨17, true, (3877/25000)⟩, ⟨678, true, (28741/200000)⟩, ⟨78, true, (198217/500000)⟩, ⟨67, true, (4467/31250)⟩, ⟨27, true, (202489/1000000)⟩, ⟨26, true, (31301/250000)⟩, ⟨16, true, (72739/500000)⟩, ⟨467, true, (128463/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 63, 64, 1, 83, 27], ⟨67, false, (240213/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 64, 65, 2, 45, 58], ⟨278, false, (35899/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 65, 66, 3, 41, 79], ⟨279, true, (186927/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [16, 66, 67, 4, 17, 26], ⟨179, true, (131871/1000000)⟩⟩, ⟨.polynomial 56, [8, 89, 83], ⟨25, true, (388489/1000000)⟩⟩, ⟨.polynomial 112, [23, 8, 78], ⟨36, false, (42317/125000)⟩⟩, ⟨.polynomial 57, [43, 91, 22], ⟨45, true, (198081/500000)⟩⟩, ⟨.polynomial 58, [93, 90, 26], ⟨48, true, (66273/200000)⟩⟩]
def state87 : List Endpoint := [⟨48, true, (66273/200000)⟩, ⟨45, true, (198081/500000)⟩, ⟨36, false, (42317/125000)⟩, ⟨25, true, (388489/1000000)⟩, ⟨179, true, (131871/1000000)⟩, ⟨279, true, (186927/1000000)⟩, ⟨278, false, (35899/62500)⟩, ⟨67, false, (240213/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 59, [93, 11, 74], ⟨56, true, (20559/62500)⟩⟩, ⟨.polynomial 0, [70, 0, 92], ⟨568, false, (454551/1000000)⟩⟩, ⟨.polynomial 113, [95, 12, 45], ⟨58, true, (732849/1000000)⟩⟩, ⟨.polynomial 60, [17, 94, 76], ⟨18, true, (165739/500000)⟩⟩, ⟨.polynomial 114, [14, 41, 75], ⟨89, true, (732529/1000000)⟩⟩, ⟨.polynomial 100, [25, 93, 51], ⟨235, true, (202949/500000)⟩⟩, ⟨.polynomial 61, [26, 92, 87], ⟨237, true, (63533/200000)⟩⟩, ⟨.polynomial 62, [27, 54, 87], ⟨239, true, (50733/125000)⟩⟩]
def state88 : List Endpoint := [⟨239, true, (50733/125000)⟩, ⟨237, true, (63533/200000)⟩, ⟨235, true, (202949/500000)⟩, ⟨89, true, (732529/1000000)⟩, ⟨18, true, (165739/500000)⟩, ⟨58, true, (732849/1000000)⟩, ⟨568, false, (454551/1000000)⟩, ⟨56, true, (20559/62500)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 64, [97, 94, 23], ⟨247, true, (314463/1000000)⟩⟩, ⟨.polynomial 68, [91, 90, 37], ⟨137, true, (158271/500000)⟩⟩, ⟨.polynomial 69, [92, 27, 83], ⟨138, true, (309731/1000000)⟩⟩, ⟨.polynomial 70, [27, 90, 82], ⟨389, true, (191431/500000)⟩⟩, ⟨.polynomial 102, [56, 86, 40], ⟨156, true, (341193/1000000)⟩⟩, ⟨.polynomial 73, [53, 17, 84], ⟨189, true, (203627/500000)⟩⟩, ⟨.polynomial 74, [23, 86, 85], ⟨689, true, (65941/200000)⟩⟩, ⟨.polynomial 3, [112, 12, 18, 64, 85], ⟨28, true, (6941/50000)⟩⟩]
def state89 : List Endpoint := [⟨28, true, (6941/50000)⟩, ⟨689, true, (65941/200000)⟩, ⟨189, true, (203627/500000)⟩, ⟨156, true, (341193/1000000)⟩, ⟨389, true, (191431/500000)⟩, ⟨138, true, (309731/1000000)⟩, ⟨137, true, (158271/500000)⟩, ⟨247, true, (314463/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨28, true, (6941/50000)⟩, ⟨689, true, (65941/200000)⟩, ⟨189, true, (203627/500000)⟩, ⟨156, true, (341193/1000000)⟩, ⟨389, true, (191431/500000)⟩, ⟨138, true, (309731/1000000)⟩, ⟨137, true, (158271/500000)⟩, ⟨247, true, (314463/1000000)⟩, ⟨239, true, (50733/125000)⟩, ⟨237, true, (63533/200000)⟩, ⟨235, true, (202949/500000)⟩, ⟨89, true, (732529/1000000)⟩, ⟨18, true, (165739/500000)⟩, ⟨58, true, (732849/1000000)⟩, ⟨568, false, (454551/1000000)⟩, ⟨56, true, (20559/62500)⟩, ⟨48, true, (66273/200000)⟩, ⟨45, true, (198081/500000)⟩, ⟨36, false, (42317/125000)⟩, ⟨25, true, (388489/1000000)⟩, ⟨279, true, (186927/1000000)⟩, ⟨278, false, (35899/62500)⟩, ⟨67, false, (240213/1000000)⟩, ⟨17, true, (3877/25000)⟩, ⟨678, true, (28741/200000)⟩, ⟨78, true, (198217/500000)⟩, ⟨67, true, (4467/31250)⟩, ⟨26, true, (31301/250000)⟩, ⟨16, true, (72739/500000)⟩, ⟨368, true, (123731/1000000)⟩, ⟨456, true, (206803/1000000)⟩, ⟨56, false, (434741/1000000)⟩, ⟨689, false, (108857/250000)⟩, ⟨169, true, (210673/1000000)⟩, ⟨478, true, (38759/250000)⟩, ⟨37, false, (7181/12500)⟩, ⟨167, true, (65271/500000)⟩, ⟨134, false, (661243/1000000)⟩, ⟨569, true, (9857/31250)⟩, ⟨69, false, (7094/15625)⟩, ⟨78, false, (6751/12500)⟩, ⟨79, true, (48619/200000)⟩, ⟨479, true, (29081/250000)⟩, ⟨345, true, (5941/40000)⟩, ⟨578, true, (48683/200000)⟩, ⟨356, true, (181233/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 34, 35, 37, 38, 39, 42, 44, 46, 48, 51, 52, 53, 54, 57, 59, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 9, [43, 5, 69, 68, 37], ⟨358, true, (167177/1000000)⟩⟩, ⟨.polynomial 80, [80, 64, 18, 0, 55], ⟨345, true, (74599/500000)⟩⟩, ⟨.polynomial 81, [81, 61, 79, 47, 33], ⟨357, true, (18723/100000)⟩⟩, ⟨.polynomial 118, [20, 62, 80, 33, 34], ⟨457, true, (64493/500000)⟩⟩, ⟨.polynomial 83, [19, 5, 79, 42, 18], ⟨69, true, (303131/1000000)⟩⟩, ⟨.polynomial 83, [20, 6, 80, 43, 44], ⟨568, true, (303489/1000000)⟩⟩, ⟨.polynomial 104, [83, 63, 47, 65, 28], ⟨579, true, (130121/1000000)⟩⟩, ⟨.polynomial 17, [7, 11, 18, 81, 57], ⟨38, true, (69181/500000)⟩⟩]
def state90 : List Endpoint := [⟨38, true, (69181/500000)⟩, ⟨579, true, (130121/1000000)⟩, ⟨568, true, (303489/1000000)⟩, ⟨69, true, (303131/1000000)⟩, ⟨457, true, (64493/500000)⟩, ⟨357, true, (18723/100000)⟩, ⟨345, true, (74599/500000)⟩, ⟨358, true, (167177/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 116, [41, 64, 10, 65, 40], ⟨179, true, (65989/500000)⟩⟩, ⟨.polynomial 88, [83, 4, 13, 36, 17, 84, 59], ⟨36, true, (64959/500000)⟩⟩, ⟨.polynomial 89, [81, 21, 67, 10, 30, 85, 50], ⟨269, true, (182231/1000000)⟩⟩, ⟨.polynomial 90, [70, 3, 77, 24, 8, 86, 51], ⟨356, true, (9113/50000)⟩⟩, ⟨.polynomial 27, [24, 54, 23, 73, 88, 46, 59], ⟨47, true, (17551/100000)⟩⟩, ⟨.polynomial 105, [25, 6, 15, 90, 89, 57, 66], ⟨157, true, (14781/125000)⟩⟩, ⟨.polynomial 28, [89, 7, 15, 91, 25, 73, 53], ⟨578, true, (3053/12500)⟩⟩, ⟨.polynomial 106, [96, 18, 25, 43, 34, 82, 70], ⟨126, true, (18099/125000)⟩⟩]
def state91 : List Endpoint := [⟨126, true, (18099/125000)⟩, ⟨578, true, (3053/12500)⟩, ⟨157, true, (14781/125000)⟩, ⟨47, true, (17551/100000)⟩, ⟨356, true, (9113/50000)⟩, ⟨269, true, (182231/1000000)⟩, ⟨36, true, (64959/500000)⟩, ⟨179, true, (65989/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 94, [79, 22, 15, 77, 85, 2, 62], ⟨178, true, (3659/20000)⟩⟩, ⟨.polynomial 107, [98, 11, 27, 92, 36, 46, 72], ⟨268, true, (13011/100000)⟩⟩, ⟨.polynomial 108, [35, 74, 81, 59, 34, 11, 72], ⟨479, true, (117021/1000000)⟩⟩, ⟨.polynomial 33, [34, 75, 94, 12, 32, 76, 33], ⟨79, true, (121931/500000)⟩⟩, ⟨.polynomial 36, [7, 97, 16], ⟨45, true, (49687/125000)⟩⟩, ⟨.polynomial 119, [52, 16, 59], ⟨59, true, (91907/500000)⟩⟩, ⟨.polynomial 40, [99, 76, 7], ⟨78, false, (107851/200000)⟩⟩, ⟨.polynomial 43, [98, 76, 24], ⟨69, false, (45379/100000)⟩⟩]
def state92 : List Endpoint := [⟨69, false, (45379/100000)⟩, ⟨78, false, (107851/200000)⟩, ⟨59, true, (91907/500000)⟩, ⟨45, true, (49687/125000)⟩, ⟨79, true, (121931/500000)⟩, ⟨479, true, (117021/1000000)⟩, ⟨268, true, (13011/100000)⟩, ⟨178, true, (3659/20000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 97, [49, 4, 80], ⟨89, true, (45831/62500)⟩⟩, ⟨.polynomial 110, [11, 84, 61], ⟨156, true, (34179/100000)⟩⟩, ⟨.polynomial 111, [85, 19, 83], ⟨569, true, (316121/1000000)⟩⟩, ⟨.polynomial 120, [21, 0, 59], ⟨589, true, (92091/500000)⟩⟩, ⟨.polynomial 49, [11, 19, 84], ⟨189, true, (50991/125000)⟩⟩, ⟨.polynomial 54, [27], ⟨135, false, (425401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [65, 96, 56, 20, 46, 99, 64], ⟨468, true, (145617/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [62, 90, 57, 108, 86, 49], ⟨37, false, (286957/500000)⟩⟩]
def state93 : List Endpoint := [⟨37, false, (286957/500000)⟩, ⟨468, true, (145617/1000000)⟩, ⟨135, false, (425401/500000)⟩, ⟨189, true, (50991/125000)⟩, ⟨589, true, (92091/500000)⟩, ⟨569, true, (316121/1000000)⟩, ⟨156, true, (34179/100000)⟩, ⟨89, true, (45831/62500)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨37, false, (286957/500000)⟩, ⟨468, true, (145617/1000000)⟩, ⟨135, false, (425401/500000)⟩, ⟨189, true, (50991/125000)⟩, ⟨589, true, (92091/500000)⟩, ⟨569, true, (316121/1000000)⟩, ⟨156, true, (34179/100000)⟩, ⟨89, true, (45831/62500)⟩, ⟨69, false, (45379/100000)⟩, ⟨78, false, (107851/200000)⟩, ⟨59, true, (91907/500000)⟩, ⟨45, true, (49687/125000)⟩, ⟨79, true, (121931/500000)⟩, ⟨479, true, (117021/1000000)⟩, ⟨268, true, (13011/100000)⟩, ⟨178, true, (3659/20000)⟩, ⟨126, true, (18099/125000)⟩, ⟨578, true, (3053/12500)⟩, ⟨157, true, (14781/125000)⟩, ⟨47, true, (17551/100000)⟩, ⟨356, true, (9113/50000)⟩, ⟨269, true, (182231/1000000)⟩, ⟨179, true, (65989/500000)⟩, ⟨38, true, (69181/500000)⟩, ⟨568, true, (303489/1000000)⟩, ⟨69, true, (303131/1000000)⟩, ⟨689, true, (65941/200000)⟩, ⟨389, true, (191431/500000)⟩, ⟨137, true, (158271/500000)⟩, ⟨247, true, (314463/1000000)⟩, ⟨237, true, (63533/200000)⟩, ⟨18, true, (165739/500000)⟩, ⟨56, true, (20559/62500)⟩, ⟨48, true, (66273/200000)⟩, ⟨25, true, (388489/1000000)⟩, ⟨279, true, (186927/1000000)⟩, ⟨278, false, (35899/62500)⟩, ⟨17, true, (3877/25000)⟩, ⟨678, true, (28741/200000)⟩, ⟨67, true, (4467/31250)⟩, ⟨456, true, (206803/1000000)⟩, ⟨56, false, (434741/1000000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨145, false, (144071483/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (52453441921/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 33, 36, 38, 39, 41, 44, 47, 48, 51, 52, 53, 55, 56, 58, 62, 63, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [41, 53, 39, 70, 72, 20], ⟨357, true, (187449/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [42, 54, 40, 71, 12, 41], ⟨457, true, (129271/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 55, 41, 72, 35, 59, 3], ⟨478, true, (155247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [51, 27, 71, 35, 72, 57, 6], ⟨169, true, (21119/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [52, 28, 72, 36, 51, 8], ⟨689, false, (6797/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 43, 73, 44, 79, 35, 72], ⟨236, true, (26349/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [53, 32, 31, 74, 54, 16], ⟨56, false, (217143/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [54, 33, 32, 75, 18, 64, 63], ⟨456, true, (10377/50000)⟩⟩]
def state94 : List Endpoint := [⟨456, true, (10377/50000)⟩, ⟨56, false, (217143/500000)⟩, ⟨236, true, (26349/200000)⟩, ⟨689, false, (6797/15625)⟩, ⟨169, true, (21119/100000)⟩, ⟨478, true, (155247/1000000)⟩, ⟨457, true, (129271/1000000)⟩, ⟨357, true, (187449/1000000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 21, 43, 37, 75, 70, 35], ⟨378, true, (98497/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [54, 61, 23, 25, 38, 64, 6], ⟨467, true, (64281/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [46, 48, 24, 74, 83, 47, 41], ⟨16, true, (5827/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 17, 72, 31, 85, 45, 84], ⟨26, true, (125299/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 30, 40, 11, 86, 46, 85], ⟨27, true, (202937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 31, 68, 11, 84, 45, 2], ⟨67, true, (143091/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 36, 27, 69, 47, 45, 21], ⟨78, true, (79407/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 37, 28, 70, 16, 67, 41], ⟨678, true, (8991/62500)⟩⟩]
def state95 : List Endpoint := [⟨678, true, (8991/62500)⟩, ⟨78, true, (79407/200000)⟩, ⟨67, true, (143091/1000000)⟩, ⟨27, true, (202937/1000000)⟩, ⟨26, true, (125299/1000000)⟩, ⟨16, true, (5827/40000)⟩, ⟨467, true, (64281/500000)⟩, ⟨378, true, (98497/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨678, true, (8991/62500)⟩, ⟨78, true, (79407/200000)⟩, ⟨67, true, (143091/1000000)⟩, ⟨27, true, (202937/1000000)⟩, ⟨26, true, (125299/1000000)⟩, ⟨16, true, (5827/40000)⟩, ⟨467, true, (64281/500000)⟩, ⟨378, true, (98497/500000)⟩, ⟨456, true, (10377/50000)⟩, ⟨56, false, (217143/500000)⟩, ⟨236, true, (26349/200000)⟩, ⟨689, false, (6797/15625)⟩, ⟨169, true, (21119/100000)⟩, ⟨478, true, (155247/1000000)⟩, ⟨457, true, (129271/1000000)⟩, ⟨37, false, (286957/500000)⟩, ⟨468, true, (145617/1000000)⟩, ⟨189, true, (50991/125000)⟩, ⟨569, true, (316121/1000000)⟩, ⟨69, false, (45379/100000)⟩, ⟨78, false, (107851/200000)⟩, ⟨79, true, (121931/500000)⟩, ⟨178, true, (3659/20000)⟩, ⟨578, true, (3053/12500)⟩, ⟨47, true, (17551/100000)⟩, ⟨356, true, (9113/50000)⟩, ⟨269, true, (182231/1000000)⟩, ⟨38, true, (69181/500000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 24, 25, 28, 31, 33, 35, 36, 37, 39, 58, 60, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [11, 33, 34, 0, 48, 19], ⟨67, false, (239877/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [12, 34, 35, 1, 27, 44], ⟨279, true, (2927/15625)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [13, 35, 36, 2, 14, 19], ⟨179, true, (3309/25000)⟩⟩, ⟨.polynomial 56, [6, 53, 48], ⟨25, true, (388937/1000000)⟩⟩, ⟨.polynomial 57, [28, 54, 18], ⟨45, true, (397781/1000000)⟩⟩, ⟨.polynomial 58, [56, 53, 21], ⟨48, true, (331617/1000000)⟩⟩, ⟨.polynomial 59, [56, 8, 42], ⟨56, true, (329091/1000000)⟩⟩, ⟨.polynomial 0, [38, 0, 55], ⟨568, false, (113601/250000)⟩⟩]
def state96 : List Endpoint := [⟨568, false, (113601/250000)⟩, ⟨56, true, (329091/1000000)⟩, ⟨48, true, (331617/1000000)⟩, ⟨45, true, (397781/1000000)⟩, ⟨25, true, (388937/1000000)⟩, ⟨179, true, (3309/25000)⟩, ⟨279, true, (2927/15625)⟩, ⟨67, false, (239877/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 113, [58, 9, 31], ⟨58, true, (29371/40000)⟩⟩, ⟨.polynomial 60, [14, 57, 44], ⟨18, true, (13267/40000)⟩⟩, ⟨.polynomial 114, [11, 31, 43], ⟨89, true, (733897/1000000)⟩⟩, ⟨.polynomial 62, [21, 37, 51], ⟨239, true, (6359/15625)⟩⟩, ⟨.polynomial 70, [19, 51, 45], ⟨389, true, (191497/500000)⟩⟩, ⟨.polynomial 73, [35, 10, 46], ⟨189, true, (40831/100000)⟩⟩, ⟨.polynomial 74, [14, 48, 47], ⟨689, true, (5154/15625)⟩⟩, ⟨.polynomial 3, [69, 6, 11, 42, 47], ⟨28, true, (69653/500000)⟩⟩]
def state97 : List Endpoint := [⟨28, true, (69653/500000)⟩, ⟨689, true, (5154/15625)⟩, ⟨189, true, (40831/100000)⟩, ⟨389, true, (191497/500000)⟩, ⟨239, true, (6359/15625)⟩, ⟨89, true, (733897/1000000)⟩, ⟨18, true, (13267/40000)⟩, ⟨58, true, (29371/40000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 81, [68, 52, 66, 41, 25], ⟨357, true, (93823/500000)⟩⟩, ⟨.polynomial 118, [12, 53, 67, 25, 26], ⟨457, true, (64813/500000)⟩⟩, ⟨.polynomial 83, [11, 3, 66, 36, 10], ⟨69, true, (75897/250000)⟩⟩, ⟨.polynomial 83, [12, 4, 67, 37, 38], ⟨568, true, (303999/1000000)⟩⟩, ⟨.polynomial 104, [70, 54, 41, 56, 19], ⟨579, true, (653/5000)⟩⟩, ⟨.polynomial 17, [5, 8, 10, 68, 50], ⟨38, true, (138741/1000000)⟩⟩, ⟨.polynomial 116, [34, 55, 8, 56, 33], ⟨179, true, (66221/500000)⟩⟩, ⟨.polynomial 88, [70, 4, 10, 27, 11, 71, 52], ⟨36, true, (4067/31250)⟩⟩]
def state98 : List Endpoint := [⟨36, true, (4067/31250)⟩, ⟨179, true, (66221/500000)⟩, ⟨38, true, (138741/1000000)⟩, ⟨579, true, (653/5000)⟩, ⟨568, true, (303999/1000000)⟩, ⟨69, true, (75897/250000)⟩, ⟨457, true, (64813/500000)⟩, ⟨357, true, (93823/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 89, [68, 13, 58, 8, 22, 72, 44], ⟨269, true, (182899/1000000)⟩⟩, ⟨.polynomial 90, [61, 3, 66, 16, 8, 73, 45], ⟨356, true, (182921/1000000)⟩⟩, ⟨.polynomial 105, [16, 5, 12, 76, 75, 49, 56], ⟨157, true, (118659/1000000)⟩⟩, ⟨.polynomial 28, [75, 6, 12, 77, 16, 63, 46], ⟨578, true, (244771/1000000)⟩⟩, ⟨.polynomial 108, [23, 61, 66, 49, 22, 7, 59], ⟨479, true, (117493/1000000)⟩⟩, ⟨.polynomial 33, [22, 62, 77, 8, 20, 63, 21], ⟨79, true, (244361/1000000)⟩⟩, ⟨.polynomial 121, [6, 11, 70], ⟨39, true, (131683/250000)⟩⟩, ⟨.polynomial 40, [81, 32, 3], ⟨58, true, (367403/500000)⟩⟩]
def state99 : List Endpoint := [⟨58, true, (367403/500000)⟩, ⟨39, true, (131683/250000)⟩, ⟨79, true, (244361/1000000)⟩, ⟨479, true, (117493/1000000)⟩, ⟨578, true, (244771/1000000)⟩, ⟨157, true, (118659/1000000)⟩, ⟨356, true, (182921/1000000)⟩, ⟨269, true, (182899/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨58, true, (367403/500000)⟩, ⟨39, true, (131683/250000)⟩, ⟨79, true, (244361/1000000)⟩, ⟨479, true, (117493/1000000)⟩, ⟨578, true, (244771/1000000)⟩, ⟨157, true, (118659/1000000)⟩, ⟨356, true, (182921/1000000)⟩, ⟨269, true, (182899/1000000)⟩, ⟨36, true, (4067/31250)⟩, ⟨179, true, (66221/500000)⟩, ⟨579, true, (653/5000)⟩, ⟨568, true, (303999/1000000)⟩, ⟨69, true, (75897/250000)⟩, ⟨457, true, (64813/500000)⟩, ⟨357, true, (93823/500000)⟩, ⟨689, true, (5154/15625)⟩, ⟨18, true, (13267/40000)⟩, ⟨56, true, (329091/1000000)⟩, ⟨48, true, (331617/1000000)⟩, ⟨279, true, (2927/15625)⟩, ⟨78, true, (79407/200000)⟩, ⟨67, true, (143091/1000000)⟩, ⟨467, true, (64281/500000)⟩, ⟨56, false, (217143/500000)⟩, ⟨236, true, (26349/200000)⟩, ⟨689, false, (6797/15625)⟩, ⟨478, true, (155247/1000000)⟩, ⟨37, false, (286957/500000)⟩, ⟨149, false, (3131701733623/5500000000000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 22, 25, 26, 30, 33, 34, 38, 41, 42, 43, 45, 47, 60, 62, 63, 65, 66, 67, 68, 69, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 97, [20, 2, 31], ⟨89, true, (183599/250000)⟩⟩, ⟨.polynomial 44, [25, 42, 7], ⟨235, true, (203833/500000)⟩⟩, ⟨.polynomial 46, [42, 21, 12], ⟨259, true, (25683/62500)⟩⟩, ⟨.polynomial 122, [17, 39, 13], ⟨359, true, (205623/500000)⟩⟩, ⟨.polynomial 109, [17, 39, 9], ⟨145, true, (68257/200000)⟩⟩, ⟨.polynomial 123, [40, 8, 14], ⟨149, true, (68587/200000)⟩⟩, ⟨.polynomial 99, [28, 9, 38], ⟨469, true, (67811/200000)⟩⟩, ⟨.polynomial 111, [41, 17, 39], ⟨569, true, (1583/5000)⟩⟩]
def state100 : List Endpoint := [⟨569, true, (1583/5000)⟩, ⟨469, true, (67811/200000)⟩, ⟨149, true, (68587/200000)⟩, ⟨145, true, (68257/200000)⟩, ⟨359, true, (205623/500000)⟩, ⟨259, true, (25683/62500)⟩, ⟨235, true, (203833/500000)⟩, ⟨89, true, (183599/250000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 120, [19, 0, 33], ⟨589, true, (185591/1000000)⟩⟩, ⟨.polynomial 53, [4], ⟨134, false, (131743/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [37, 47, 31, 18, 28, 48, 36], ⟨468, true, (72891/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [34, 45, 32, 56, 57, 17], ⟨357, true, (187787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [42, 23, 55, 29, 41, 3], ⟨689, false, (434711/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [41, 22, 16, 48, 2, 46, 28], ⟨678, true, (71981/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [1, 45, 46, 0, 21, 53], ⟨279, true, (187599/1000000)⟩⟩]
def state101 : List Endpoint := [⟨279, true, (187599/1000000)⟩, ⟨678, true, (71981/500000)⟩, ⟨689, false, (434711/1000000)⟩, ⟨357, true, (187787/1000000)⟩, ⟨468, true, (72891/500000)⟩, ⟨134, false, (131743/200000)⟩, ⟨589, true, (185591/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-131683/250000),[])]
def factor1 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-367403/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-183599/250000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-13267/40000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-203833/500000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-25683/62500),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((131743/200000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-205623/500000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((131743/200000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-68587/200000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-1583/5000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-653/5000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-182921/1000000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-187787/1000000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-182899/1000000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-187599/1000000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-75897/250000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12]), ((-67811/200000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-244361/1000000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-303999/1000000),[])]
def factor24 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-5154/15625),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-244771/1000000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor35 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-331617/1000000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-329091/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨39, true, (131683/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((131683/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (367403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((367403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (183599/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((183599/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (13267/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((13267/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (203833/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((203833/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (25683/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((25683/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (131743/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((131743/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (205623/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((205623/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (68257/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((68257/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (68587/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((68587/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (1583/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((1583/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (653/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((653/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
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
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (182921/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((182921/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (187787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((187787/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (182899/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((182899/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (187599/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((187599/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨69, true, (75897/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((75897/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨469, true, (67811/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,9) false hs (by decide) (by decide +kernel)
    change (((67811/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (244361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((244361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (303999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((303999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (5154/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((5154/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (244771/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((244771/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (331617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((331617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨56, true, (329091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((329091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((127099/1000000),(192159/500000)), ((133601/1000000),(414079/1000000)), ((585181/1000000),(430951/500000)), ((91373/200000),(200133/250000)), ((8494/15625),(430951/500000)), ((14333/31250),(823201/1000000)), ((180941/500000),(637359/1000000)), ((220001/1000000),(271387/500000)), ((344269/1000000),(130801/200000)), ((550479/1000000),(821601/1000000)), ((52519/62500),1), ((127099/1000000),(384087/1000000)), ((133601/1000000),(226753/500000)), ((430291/500000),1)]

def box0 : Box := [((31/251),(41979/100000)), ((31/251),(468829/1000000)), ((65953/125000),(220/251)), ((23343/55000),(220/251)), ((22959/50000),(220/251)), ((22759/50000),(220/251)), ((289181/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((108659/500000),(730983/1000000)), ((104177/200000),(220/251)), ((837879/1000000),1), ((31/251),(216037/500000)), ((31/251),(260199/500000)), ((857901/1000000),1)]
def cutGroup0 : List Cut := [⟨0,2,true,(65953/125000)⟩, ⟨1,10,true,(160007/200000)⟩, ⟨1,11,false,(216037/500000)⟩, ⟨2,0,false,(41979/100000)⟩, ⟨2,10,true,(837879/1000000)⟩, ⟨2,13,true,(857901/1000000)⟩, ⟨3,5,true,(22759/50000)⟩, ⟨4,1,false,(468829/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmmpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(41979/100000)), ((31/251),(444841/1000000)), ((531171/1000000),(220/251)), ((23343/55000),(836023/1000000)), ((534433/1000000),(220/251)), ((22759/50000),(34379/40000)), ((289181/1000000),(353199/500000)), ((43301/200000),(629477/1000000)), ((108659/500000),(730983/1000000)), ((104177/200000),(220/251)), ((837879/1000000),1), ((31/251),(216037/500000)), ((31/251),(465249/1000000)), ((857901/1000000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(531171/1000000)⟩, ⟨5,1,false,(444841/1000000)⟩, ⟨6,4,true,(534433/1000000)⟩, ⟨6,12,false,(465567/1000000)⟩, ⟨7,3,false,(419181/500000)⟩, ⟨8,12,false,(465249/1000000)⟩, ⟨9,3,false,(836023/1000000)⟩, ⟨10,5,false,(34379/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(41979/100000)), ((31/251),(444841/1000000)), ((531171/1000000),(220/251)), ((23343/55000),(836023/1000000)), ((534433/1000000),(220/251)), ((22759/50000),(34379/40000)), ((76601/250000),(346787/500000)), ((43301/200000),(289771/500000)), ((4861/15625),(172177/250000)), ((104177/200000),(413279/500000)), ((837879/1000000),1), ((31/251),(216037/500000)), ((31/251),(465249/1000000)), ((857901/1000000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(289771/500000)⟩, ⟨12,9,false,(413279/500000)⟩, ⟨13,8,false,(360071/500000)⟩, ⟨14,8,true,(138299/500000)⟩, ⟨15,6,false,(346787/500000)⟩, ⟨16,8,false,(172177/250000)⟩, ⟨17,6,true,(76601/250000)⟩, ⟨18,8,true,(4861/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(41979/100000)), ((31/251),(444841/1000000)), ((534433/1000000),(220/251)), ((23343/55000),(836023/1000000)), ((534433/1000000),(220/251)), ((22759/50000),(34379/40000)), ((35947/100000),(320719/500000)), ((43301/200000),(556539/1000000)), ((10489/31250),(165971/250000)), ((263497/500000),(413279/500000)), ((837879/1000000),1), ((31/251),(216037/500000)), ((31/251),(465249/1000000)), ((857901/1000000),1)]
def cutGroup3 : List Cut := [⟨19,9,true,(263497/500000)⟩, ⟨20,6,true,(35947/100000)⟩, ⟨21,7,false,(22761/40000)⟩, ⟨22,8,true,(10489/31250)⟩, ⟨23,6,false,(320719/500000)⟩, ⟨24,7,false,(556539/1000000)⟩, ⟨25,8,false,(165971/250000)⟩, ⟨26,2,true,(534433/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125149/1000000),(41979/100000)), ((63323/500000),(444841/1000000)), ((567039/1000000),(869477/1000000)), ((212903/500000),(836023/1000000)), ((534433/1000000),(869477/1000000)), ((22759/50000),(34379/40000)), ((35947/100000),(320719/500000)), ((43301/200000),(556539/1000000)), ((10489/31250),(165971/250000)), ((263497/500000),(413279/500000)), ((837879/1000000),1), ((31/251),(216037/500000)), ((31591/250000),(465249/1000000)), ((857901/1000000),1)]
def cutGroup4 : List Cut := [⟨27,2,false,(869477/1000000)⟩, ⟨28,4,false,(869477/1000000)⟩, ⟨29,12,true,(31591/250000)⟩, ⟨30,1,true,(31591/250000)⟩, ⟨31,3,true,(212903/500000)⟩, ⟨32,0,true,(125149/1000000)⟩, ⟨33,1,true,(63323/500000)⟩, ⟨34,2,true,(567039/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125149/1000000),(194617/500000)), ((63323/500000),(444841/1000000)), ((567039/1000000),(869477/1000000)), ((227561/500000),(836023/1000000)), ((534433/1000000),(869477/1000000)), ((57103/125000),(34379/40000)), ((35947/100000),(320719/500000)), ((43301/200000),(556539/1000000)), ((10489/31250),(165971/250000)), ((263497/500000),(413279/500000)), ((419289/500000),1), ((31299/250000),(193597/500000)), ((63323/500000),(465249/1000000)), ((42939/50000),1)]
def cutGroup5 : List Cut := [⟨35,3,true,(227561/500000)⟩, ⟨1,11,false,(193597/500000)⟩, ⟨2,0,false,(194617/500000)⟩, ⟨2,10,true,(419289/500000)⟩, ⟨2,13,true,(42939/50000)⟩, ⟨3,5,true,(57103/125000)⟩, ⟨36,12,true,(63323/500000)⟩, ⟨37,11,true,(31299/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125149/1000000),(194617/500000)), ((63323/500000),(419323/1000000)), ((567039/1000000),(869167/1000000)), ((227561/500000),(812869/1000000)), ((268787/500000),(869477/1000000)), ((57103/125000),(82787/100000)), ((35947/100000),(320719/500000)), ((43301/200000),(556539/1000000)), ((10489/31250),(165971/250000)), ((263497/500000),(824187/1000000)), ((419289/500000),1), ((31299/250000),(193597/500000)), ((63323/500000),(458231/1000000)), ((42939/50000),1)]
def cutGroup6 : List Cut := [⟨5,1,false,(419323/1000000)⟩, ⟨6,4,true,(268787/500000)⟩, ⟨6,12,false,(458549/1000000)⟩, ⟨38,2,false,(869167/1000000)⟩, ⟨7,3,false,(812869/1000000)⟩, ⟨8,12,false,(458231/1000000)⟩, ⟨10,5,false,(82787/100000)⟩, ⟨12,9,false,(824187/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((125149/1000000),(194617/500000)), ((63323/500000),(419323/1000000)), ((567039/1000000),(869167/1000000)), ((227561/500000),(812869/1000000)), ((268787/500000),(869167/1000000)), ((57103/125000),(82787/100000)), ((180241/500000),(19957/31250)), ((43633/200000),(137247/250000)), ((34063/100000),(657013/1000000)), ((274347/500000),(824187/1000000)), ((419289/500000),1), ((31299/250000),(193597/500000)), ((63323/500000),(458231/1000000)), ((42939/50000),1)]
def cutGroup7 : List Cut := [⟨19,9,true,(274347/500000)⟩, ⟨39,7,true,(43633/200000)⟩, ⟨20,6,true,(180241/500000)⟩, ⟨22,8,true,(34063/100000)⟩, ⟨23,6,false,(19957/31250)⟩, ⟨24,7,false,(137247/250000)⟩, ⟨25,8,false,(657013/1000000)⟩, ⟨26,4,false,(869167/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126981/1000000),(194617/500000)), ((8293/62500),(419323/1000000)), ((567039/1000000),(54047/62500)), ((227561/500000),(812869/1000000)), ((268787/500000),(54047/62500)), ((57103/125000),(82787/100000)), ((180241/500000),(19957/31250)), ((43633/200000),(137247/250000)), ((34063/100000),(657013/1000000)), ((274347/500000),(824187/1000000)), ((419289/500000),1), ((1957/15625),(193597/500000)), ((132361/1000000),(458231/1000000)), ((42939/50000),1)]
def cutGroup8 : List Cut := [⟨40,0,true,(1957/15625)⟩, ⟨41,11,true,(1957/15625)⟩, ⟨27,2,false,(54047/62500)⟩, ⟨28,4,false,(54047/62500)⟩, ⟨29,12,true,(132361/1000000)⟩, ⟨30,1,true,(132361/1000000)⟩, ⟨32,0,true,(126981/1000000)⟩, ⟨33,1,true,(8293/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126981/1000000),(192159/500000)), ((8293/62500),(419323/1000000)), ((585181/1000000),(54047/62500)), ((91373/200000),(812869/1000000)), ((268787/500000),(54047/62500)), ((14333/31250),(82787/100000)), ((180241/500000),(19957/31250)), ((43633/200000),(137247/250000)), ((34063/100000),(657013/1000000)), ((274347/500000),(824187/1000000)), ((52519/62500),1), ((1957/15625),(384087/1000000)), ((8293/62500),(458231/1000000)), ((430291/500000),1)]
def cutGroup9 : List Cut := [⟨34,2,true,(585181/1000000)⟩, ⟨35,3,true,(91373/200000)⟩, ⟨1,11,false,(384087/1000000)⟩, ⟨2,0,false,(192159/500000)⟩, ⟨2,10,true,(52519/62500)⟩, ⟨2,13,true,(430291/500000)⟩, ⟨3,5,true,(14333/31250)⟩, ⟨36,12,true,(8293/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((126981/1000000),(192159/500000)), ((8293/62500),(414079/1000000)), ((585181/1000000),(864399/1000000)), ((91373/200000),(200133/250000)), ((8494/15625),(54047/62500)), ((14333/31250),(823201/1000000)), ((180241/500000),(19957/31250)), ((43633/200000),(137247/250000)), ((34063/100000),(657013/1000000)), ((274347/500000),(824187/1000000)), ((52519/62500),1), ((63519/500000),(384087/1000000)), ((8293/62500),(226753/500000)), ((430291/500000),1)]
def cutGroup10 : List Cut := [⟨37,11,true,(63519/500000)⟩, ⟨5,1,false,(414079/1000000)⟩, ⟨6,4,true,(8494/15625)⟩, ⟨6,12,false,(7091/15625)⟩, ⟨38,2,false,(864399/1000000)⟩, ⟨7,3,false,(200133/250000)⟩, ⟨8,12,false,(226753/500000)⟩, ⟨10,5,false,(823201/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((126981/1000000),(192159/500000)), ((8293/62500),(414079/1000000)), ((585181/1000000),(864399/1000000)), ((91373/200000),(200133/250000)), ((8494/15625),(54047/62500)), ((14333/31250),(823201/1000000)), ((180941/500000),(637359/1000000)), ((220001/1000000),(271387/500000)), ((344269/1000000),(657013/1000000)), ((550479/1000000),(821601/1000000)), ((52519/62500),1), ((63519/500000),(384087/1000000)), ((8293/62500),(226753/500000)), ((430291/500000),1)]
def cutGroup11 : List Cut := [⟨12,9,false,(821601/1000000)⟩, ⟨19,9,true,(550479/1000000)⟩, ⟨42,7,false,(136801/250000)⟩, ⟨39,7,true,(220001/1000000)⟩, ⟨20,6,true,(180941/500000)⟩, ⟨22,8,true,(344269/1000000)⟩, ⟨23,6,false,(637359/1000000)⟩, ⟨24,7,false,(271387/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,8,false,(130801/200000)⟩, ⟨26,4,false,(864399/1000000)⟩, ⟨40,0,true,(127099/1000000)⟩, ⟨41,11,true,(127099/1000000)⟩, ⟨27,2,false,(430951/500000)⟩, ⟨28,4,false,(430951/500000)⟩, ⟨29,12,true,(133601/1000000)⟩, ⟨30,1,true,(133601/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmmpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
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
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  exact coordinate_bounds p hbox hs hstate101


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1273692229/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-229543033683/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9615398557/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-139705279083/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((12489073017/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-60334400193/1000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-24064585741/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-170168687087/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((38011532243/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-142475454213/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-35986432453/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-10765021809/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((43429825977/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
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
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((27163099881/40000000000))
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
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((658778051/976562500))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨389, false, (29413250373/50000000000)⟩, ⟨139, false, (658778051/976562500)⟩, ⟨138, false, (283119915183/500000000000)⟩, ⟨135, false, (430951/500000)⟩, ⟨134, false, (809935531911/1000000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨129, false, (446535345827/1000000000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨258, false, (162857300703/200000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨124, false, (820172398931/1000000000000)⟩, ⟨245, false, (27163099881/40000000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨18, false, (348051/500000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨56, false, (133508903693/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (202498819199/250000000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨25, false, (293092719857/500000000000)⟩, ⟨24, false, (278331738453/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (4840928789/12500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (171000911847/1000000000000)⟩, ⟨134, true, (228556166759/500000000000)⟩, ⟨345, true, (69049/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (57487307891/500000000000)⟩, ⟨127, true, (170168687087/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (457914384511/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (50623191067/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (100320237011/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (271078114623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((271078114623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (271443833241/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((271443833241/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (29413250373/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((29413250373/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (658778051/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((658778051/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (283119915183/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((283119915183/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (430951/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((430951/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (809935531911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((809935531911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (866399/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((866399/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (446535345827/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((446535345827/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (382267465243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((382267465243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (162857300703/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((162857300703/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (866399/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((866399/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (820172398931/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((820172398931/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (27163099881/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((27163099881/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (872901/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((872901/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (348051/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((348051/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (872901/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((872901/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (133508903693/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((133508903693/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (202498819199/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((202498819199/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (430951/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((430951/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (185763419757/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((185763419757/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (293092719857/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((293092719857/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (278331738453/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((278331738453/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (4840928789/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-4840928789/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (171000911847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-171000911847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (228556166759/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-228556166759/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (69049/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-69049/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (57487307891/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-57487307891/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (170168687087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-170168687087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (457914384511/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-457914384511/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,8) true (50623191067/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-50623191067/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (100320237011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-100320237011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 5 6 8
def clause : Clause := [[(-1,[56, 789]), (1,[568, 79]), (-1,[68, 579]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (-1,[478, 679]), (1,[479, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (1,[179, 689]), (-1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 79, 62], ⟨25, true, (3579/12500)⟩⟩, ⟨.polynomial 1, [18, 81, 74], ⟨568, false, (500901/1000000)⟩⟩, ⟨.polynomial 2, [17, 75, 28], ⟨69, false, (500901/1000000)⟩⟩, ⟨.polynomial 3, [65, 64, 39], ⟨125, true, (44521/125000)⟩⟩, ⟨.polynomial 4, [59, 50, 41], ⟨349, true, (357/1000)⟩⟩, ⟨.polynomial 5, [94, 86, 92, 90, 28], ⟨13, true, (124859/1000000)⟩⟩, ⟨.polynomial 6, [95, 84, 5, 90, 27], ⟨28, true, (27129/250000)⟩⟩, ⟨.polynomial 7, [92, 80, 91, 87, 24], ⟨36, true, (1063/10000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (1063/10000)⟩, ⟨28, true, (27129/250000)⟩, ⟨13, true, (124859/1000000)⟩, ⟨349, true, (357/1000)⟩, ⟨125, true, (44521/125000)⟩, ⟨69, false, (500901/1000000)⟩, ⟨568, false, (500901/1000000)⟩, ⟨25, true, (3579/12500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 82, 85, 83, 23], ⟨15, true, (6479/62500)⟩⟩, ⟨.polynomial 9, [97, 69, 96, 73, 22], ⟨29, true, (29451/250000)⟩⟩, ⟨.polynomial 10, [99, 63, 4, 81, 31], ⟨123, true, (1153/10000)⟩⟩, ⟨.polynomial 11, [68, 60, 65, 64, 18], ⟨358, true, (63629/500000)⟩⟩, ⟨.polynomial 12, [68, 59, 7, 63, 16], ⟨346, true, (56117/500000)⟩⟩, ⟨.polynomial 13, [98, 75, 92, 84, 36], ⟨357, true, (154369/1000000)⟩⟩, ⟨.polynomial 14, [5, 0, 93, 67, 35], ⟨157, true, (93449/1000000)⟩⟩, ⟨.polynomial 15, [100, 49, 6, 67, 21], ⟨59, true, (108439/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (108439/1000000)⟩, ⟨157, true, (93449/1000000)⟩, ⟨357, true, (154369/1000000)⟩, ⟨346, true, (56117/500000)⟩, ⟨358, true, (63629/500000)⟩, ⟨123, true, (1153/10000)⟩, ⟨29, true, (29451/250000)⟩, ⟨15, true, (6479/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [94, 57, 0, 58, 35], ⟨589, true, (54077/500000)⟩⟩, ⟨.polynomial 17, [104, 56, 91, 83, 26], ⟨14, true, (153477/1000000)⟩⟩, ⟨.polynomial 18, [12, 52, 92, 71, 22], ⟨15, true, (112889/1000000)⟩⟩, ⟨.polynomial 19, [12, 64, 91, 87, 27], ⟨38, true, (109439/1000000)⟩⟩, ⟨.polynomial 20, [102, 55, 95, 62, 37], ⟨148, true, (153507/1000000)⟩⟩, ⟨.polynomial 21, [103, 4, 93, 63, 38], ⟨489, true, (27127/250000)⟩⟩, ⟨.polynomial 22, [100, 48, 95, 5, 37], ⟨568, true, (233341/1000000)⟩⟩, ⟨.polynomial 23, [90, 48, 81, 69, 26], ⟨279, true, (153823/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (153823/1000000)⟩, ⟨568, true, (233341/1000000)⟩, ⟨489, true, (27127/250000)⟩, ⟨148, true, (153507/1000000)⟩, ⟨38, true, (109439/1000000)⟩, ⟨15, true, (112889/1000000)⟩, ⟨14, true, (153477/1000000)⟩, ⟨589, true, (54077/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [88, 49, 0, 2, 32], ⟨479, true, (93759/1000000)⟩⟩, ⟨.polynomial 25, [57, 5, 72, 103, 77, 98, 40], ⟨356, true, (138643/1000000)⟩⟩, ⟨.polynomial 26, [55, 25, 99, 22, 101, 89, 37], ⟨16, true, (105243/1000000)⟩⟩, ⟨.polynomial 27, [9, 1, 0, 84, 110, 80, 48], ⟨146, true, (116433/1000000)⟩⟩, ⟨.polynomial 28, [111, 73, 101, 23, 110, 75, 48], ⟨468, true, (3283/31250)⟩⟩, ⟨.polynomial 29, [28, 69, 91, 11, 108, 95, 31], ⟨27, true, (153783/1000000)⟩⟩, ⟨.polynomial 30, [55, 86, 75, 70, 76, 9, 31], ⟨378, true, (76301/500000)⟩⟩, ⟨.polynomial 31, [56, 3, 57, 71, 58, 10, 32], ⟨678, true, (94163/1000000)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (94163/1000000)⟩, ⟨378, true, (76301/500000)⟩, ⟨27, true, (153783/1000000)⟩, ⟨468, true, (3283/31250)⟩, ⟨146, true, (116433/1000000)⟩, ⟨16, true, (105243/1000000)⟩, ⟨356, true, (138643/1000000)⟩, ⟨479, true, (93759/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨678, true, (94163/1000000)⟩, ⟨378, true, (76301/500000)⟩, ⟨27, true, (153783/1000000)⟩, ⟨468, true, (3283/31250)⟩, ⟨16, true, (105243/1000000)⟩, ⟨356, true, (138643/1000000)⟩, ⟨479, true, (93759/1000000)⟩, ⟨279, true, (153823/1000000)⟩, ⟨568, true, (233341/1000000)⟩, ⟨38, true, (109439/1000000)⟩, ⟨15, true, (112889/1000000)⟩, ⟨157, true, (93449/1000000)⟩, ⟨357, true, (154369/1000000)⟩, ⟨346, true, (56117/500000)⟩, ⟨358, true, (63629/500000)⟩, ⟨123, true, (1153/10000)⟩, ⟨29, true, (29451/250000)⟩, ⟨36, true, (1063/10000)⟩, ⟨28, true, (27129/250000)⟩, ⟨69, false, (500901/1000000)⟩, ⟨568, false, (500901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨389, false, (29413250373/50000000000)⟩, ⟨138, false, (283119915183/500000000000)⟩, ⟨135, false, (430951/500000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨245, false, (27163099881/40000000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨18, false, (348051/500000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨56, false, (133508903693/250000000000)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨25, false, (293092719857/500000000000)⟩, ⟨24, false, (278331738453/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (171000911847/1000000000000)⟩, ⟨134, true, (228556166759/500000000000)⟩, ⟨345, true, (69049/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (170168687087/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (457914384511/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 17, 18, 19, 20, 21, 22, 24, 25, 29, 30, 32, 33, 34, 35, 37, 38, 40, 42, 44, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 70, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111, 112, 114, 115, 117, 119, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [80, 6, 77, 51, 79, 50, 21], ⟨47, true, (28797/200000)⟩⟩, ⟨.polynomial 33, [79, 47, 42, 84, 78, 49, 20], ⟨578, true, (197919/1000000)⟩⟩, ⟨.polynomial 34, [55, 83, 84, 53, 87, 13, 37], ⟨178, true, (143859/1000000)⟩⟩, ⟨.polynomial 35, [21, 45, 80, 70, 19, 3, 30], ⟨67, true, (49473/500000)⟩⟩, ⟨.polynomial 36, [18, 0, 86, 62, 13, 52, 40], ⟨678, true, (1013/10000)⟩⟩, ⟨.polynomial 37, [70, 50, 60, 63, 69, 53, 31], ⟨467, true, (11791/125000)⟩⟩, ⟨.polynomial 38, [90, 46, 84, 52, 88, 48, 26], ⟨79, true, (197919/1000000)⟩⟩, ⟨.polynomial 39, [9, 90, 76], ⟨25, true, (339783/1000000)⟩⟩]
def state4 : List Endpoint := [⟨25, true, (339783/1000000)⟩, ⟨79, true, (197919/1000000)⟩, ⟨467, true, (11791/125000)⟩, ⟨678, true, (1013/10000)⟩, ⟨67, true, (49473/500000)⟩, ⟨178, true, (143859/1000000)⟩, ⟨578, true, (197919/1000000)⟩, ⟨47, true, (28797/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [25, 4, 66], ⟨37, true, (149123/500000)⟩⟩, ⟨.polynomial 41, [8, 92, 63], ⟨45, true, (65997/200000)⟩⟩, ⟨.polynomial 42, [96, 88, 13], ⟨48, true, (18191/62500)⟩⟩, ⟨.polynomial 43, [94, 7, 59], ⟨56, true, (142473/500000)⟩⟩, ⟨.polynomial 44, [16, 90, 56], ⟨18, true, (291243/1000000)⟩⟩, ⟨.polynomial 45, [9, 91, 8], ⟨78, true, (146623/500000)⟩⟩, ⟨.polynomial 46, [90, 84, 19], ⟨235, true, (324643/1000000)⟩⟩, ⟨.polynomial 47, [87, 82, 9], ⟨247, true, (35041/125000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (35041/125000)⟩, ⟨235, true, (324643/1000000)⟩, ⟨78, true, (146623/500000)⟩, ⟨18, true, (291243/1000000)⟩, ⟨56, true, (142473/500000)⟩, ⟨48, true, (18191/62500)⟩, ⟨45, true, (65997/200000)⟩, ⟨37, true, (149123/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [85, 84, 27], ⟨125, true, (356617/1000000)⟩⟩, ⟨.polynomial 49, [86, 24, 63], ⟨259, true, (339823/1000000)⟩⟩, ⟨.polynomial 50, [81, 74, 24], ⟨349, true, (357759/1000000)⟩⟩, ⟨.polynomial 51, [31, 75, 65], ⟨359, true, (340369/1000000)⟩⟩, ⟨.polynomial 52, [21, 76, 60], ⟨389, true, (169301/500000)⟩⟩, ⟨.polynomial 53, [75, 72, 32], ⟨145, true, (279449/1000000)⟩⟩, ⟨.polynomial 54, [16, 28, 64], ⟨469, true, (281087/1000000)⟩⟩, ⟨.polynomial 55, [34, 71, 68], ⟨156, true, (279449/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (279449/1000000)⟩, ⟨469, true, (281087/1000000)⟩, ⟨145, true, (279449/1000000)⟩, ⟨389, true, (169301/500000)⟩, ⟨359, true, (340369/1000000)⟩, ⟨349, true, (357759/1000000)⟩, ⟨259, true, (339823/1000000)⟩, ⟨125, true, (356617/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [21, 67, 64], ⟨189, true, (329859/1000000)⟩⟩, ⟨.polynomial 57, [20, 67, 65], ⟨689, true, (2873/10000)⟩⟩, ⟨.polynomial 58, [15, 65], ⟨248, true, (66339/500000)⟩⟩, ⟨.polynomial 59, [14, 52], ⟨13, true, (130037/1000000)⟩⟩, ⟨.polynomial 60, [10, 66], ⟨59, true, (72551/500000)⟩⟩, ⟨.polynomial 61, [9, 53], ⟨589, true, (144643/1000000)⟩⟩, ⟨.polynomial 62, [8], ⟨134, false, (720551/1000000)⟩⟩, ⟨.polynomial 63, [92], ⟨345, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (720551/1000000)⟩, ⟨589, true, (144643/1000000)⟩, ⟨59, true, (72551/500000)⟩, ⟨13, true, (130037/1000000)⟩, ⟨248, true, (66339/500000)⟩, ⟨689, true, (2873/10000)⟩, ⟨189, true, (329859/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [70, 101, 115, 34, 121, 68], ⟨37, false, (573661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [71, 102, 116, 35, 51, 66], ⟨78, false, (578709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [72, 103, 117, 36, 73, 64], ⟨247, false, (551919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 104, 118, 37, 122, 20], ⟨357, true, (16161/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [74, 105, 119, 38, 8, 51, 62], ⟨137, false, (549493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 106, 120, 39, 26, 10, 90], ⟨478, true, (130717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [75, 51, 124, 55, 119, 97, 89], ⟨167, true, (116279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [75, 3, 122, 30, 49, 100], ⟨157, true, (1921/20000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (1921/20000)⟩, ⟨167, true, (116279/1000000)⟩, ⟨478, true, (130717/1000000)⟩, ⟨137, false, (549493/1000000)⟩, ⟨357, true, (16161/100000)⟩, ⟨247, false, (551919/1000000)⟩, ⟨78, false, (578709/1000000)⟩, ⟨37, false, (573661/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨157, true, (1921/20000)⟩, ⟨167, true, (116279/1000000)⟩, ⟨478, true, (130717/1000000)⟩, ⟨137, false, (549493/1000000)⟩, ⟨357, true, (16161/100000)⟩, ⟨247, false, (551919/1000000)⟩, ⟨78, false, (578709/1000000)⟩, ⟨37, false, (573661/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (720551/1000000)⟩, ⟨589, true, (144643/1000000)⟩, ⟨59, true, (72551/500000)⟩, ⟨13, true, (130037/1000000)⟩, ⟨248, true, (66339/500000)⟩, ⟨689, true, (2873/10000)⟩, ⟨189, true, (329859/1000000)⟩, ⟨156, true, (279449/1000000)⟩, ⟨469, true, (281087/1000000)⟩, ⟨389, true, (169301/500000)⟩, ⟨349, true, (357759/1000000)⟩, ⟨125, true, (356617/1000000)⟩, ⟨247, true, (35041/125000)⟩, ⟨78, true, (146623/500000)⟩, ⟨18, true, (291243/1000000)⟩, ⟨56, true, (142473/500000)⟩, ⟨48, true, (18191/62500)⟩, ⟨45, true, (65997/200000)⟩, ⟨25, true, (339783/1000000)⟩, ⟨79, true, (197919/1000000)⟩, ⟨678, true, (1013/10000)⟩, ⟨67, true, (49473/500000)⟩, ⟨578, true, (197919/1000000)⟩, ⟨47, true, (28797/200000)⟩, ⟨479, true, (93759/1000000)⟩, ⟨279, true, (153823/1000000)⟩, ⟨568, true, (233341/1000000)⟩, ⟨38, true, (109439/1000000)⟩, ⟨15, true, (112889/1000000)⟩, ⟨36, true, (1063/10000)⟩, ⟨28, true, (27129/250000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨389, false, (29413250373/50000000000)⟩, ⟨135, false, (430951/500000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨245, false, (27163099881/40000000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨18, false, (348051/500000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨56, false, (133508903693/250000000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨25, false, (293092719857/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (228556166759/500000000000)⟩, ⟨345, true, (69049/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (457914384511/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 39, 46, 47, 48, 49, 50, 57, 58, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 80, 82, 84, 86, 87, 88, 89, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 122, 123, 126, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [7, 68, 30, 38, 90, 4], ⟨356, true, (28491/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 69, 31, 39, 26, 73, 3], ⟨468, true, (132097/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 63, 32, 90, 27, 67, 0], ⟨478, true, (134299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [54, 38, 88, 27, 40, 26], ⟨16, true, (107099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [55, 39, 89, 28, 15, 88], ⟨69, true, (48401/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [56, 40, 90, 29, 54, 15], ⟨689, false, (95909/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [57, 37, 28, 94, 92, 68, 21], ⟨179, true, (23647/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [57, 65, 92, 3, 39, 70, 4], ⟨467, true, (21233/200000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (21233/200000)⟩, ⟨179, true, (23647/200000)⟩, ⟨689, false, (95909/200000)⟩, ⟨69, true, (48401/200000)⟩, ⟨16, true, (107099/1000000)⟩, ⟨478, true, (134299/1000000)⟩, ⟨468, true, (132097/1000000)⟩, ⟨356, true, (28491/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 37, 93, 38, 100, 91, 90], ⟨236, true, (12289/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [58, 23, 4, 94, 60, 20], ⟨56, false, (238571/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [59, 24, 5, 95, 59], ⟨69, false, (492601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [60, 25, 6, 96, 50, 86], ⟨268, true, (21931/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [61, 26, 7, 97, 38, 77, 76], ⟨456, true, (170999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [62, 69, 41, 35, 39, 78, 77], ⟨457, true, (14781/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [62, 1, 92, 94, 95, 34], ⟨126, true, (2231/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [20, 7, 91, 95, 94, 49], ⟨269, true, (7143/50000)⟩⟩]
def state10 : List Endpoint := [⟨269, true, (7143/50000)⟩, ⟨126, true, (2231/20000)⟩, ⟨457, true, (14781/125000)⟩, ⟨456, true, (170999/1000000)⟩, ⟨268, true, (21931/200000)⟩, ⟨69, false, (492601/1000000)⟩, ⟨56, false, (238571/500000)⟩, ⟨236, true, (12289/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 33, 0, 96, 98, 88, 34], ⟨368, true, (119363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 50, 51, 38, 99, 89, 35], ⟨378, true, (34493/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [64, 76, 6, 3, 39, 81, 15], ⟨467, true, (30453/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 33, 3, 7, 110, 42, 105], ⟨16, true, (15711/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [64, 36, 90, 19, 112, 47, 111], ⟨26, true, (29907/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [65, 21, 90, 25, 113, 48, 112], ⟨27, true, (43221/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [25, 23, 90, 92, 93, 26], ⟨356, true, (144809/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [66, 79, 89, 5, 105, 68], ⟨278, false, (115551/200000)⟩⟩]
def state11 : List Endpoint := [⟨278, false, (115551/200000)⟩, ⟨356, true, (144809/1000000)⟩, ⟨27, true, (43221/250000)⟩, ⟨26, true, (29907/250000)⟩, ⟨16, true, (15711/125000)⟩, ⟨467, true, (30453/250000)⟩, ⟨378, true, (34493/200000)⟩, ⟨368, true, (119363/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨278, false, (115551/200000)⟩, ⟨356, true, (144809/1000000)⟩, ⟨27, true, (43221/250000)⟩, ⟨26, true, (29907/250000)⟩, ⟨16, true, (15711/125000)⟩, ⟨467, true, (30453/250000)⟩, ⟨378, true, (34493/200000)⟩, ⟨368, true, (119363/1000000)⟩, ⟨269, true, (7143/50000)⟩, ⟨457, true, (14781/125000)⟩, ⟨456, true, (170999/1000000)⟩, ⟨69, false, (492601/1000000)⟩, ⟨56, false, (238571/500000)⟩, ⟨236, true, (12289/100000)⟩, ⟨179, true, (23647/200000)⟩, ⟨689, false, (95909/200000)⟩, ⟨478, true, (134299/1000000)⟩, ⟨468, true, (132097/1000000)⟩, ⟨157, true, (1921/20000)⟩, ⟨167, true, (116279/1000000)⟩, ⟨357, true, (16161/100000)⟩, ⟨247, false, (551919/1000000)⟩, ⟨78, false, (578709/1000000)⟩, ⟨37, false, (573661/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (720551/1000000)⟩, ⟨59, true, (72551/500000)⟩, ⟨13, true, (130037/1000000)⟩, ⟨248, true, (66339/500000)⟩, ⟨689, true, (2873/10000)⟩, ⟨349, true, (357759/1000000)⟩, ⟨18, true, (291243/1000000)⟩, ⟨56, true, (142473/500000)⟩, ⟨79, true, (197919/1000000)⟩, ⟨479, true, (93759/1000000)⟩, ⟨38, true, (109439/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨389, false, (29413250373/50000000000)⟩, ⟨135, false, (430951/500000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨25, false, (293092719857/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (228556166759/500000000000)⟩, ⟨345, true, (69049/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 21, 22, 24, 25, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 43, 47, 48, 52, 57, 60, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 18, 56, 9, 79, 32, 4], ⟨67, true, (133001/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [38, 15, 35, 57, 18, 52, 30], ⟨678, true, (16857/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [17, 51, 52, 0, 6, 33, 78], ⟨17, true, (27557/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [18, 52, 53, 1, 78, 14], ⟨67, false, (141751/500000)⟩⟩, ⟨.polynomial 0, [6, 82, 73], ⟨25, true, (89721/250000)⟩⟩, ⟨.polynomial 64, [84, 80, 22], ⟨48, true, (318097/1000000)⟩⟩, ⟨.polynomial 65, [84, 5, 60], ⟨56, true, (319001/1000000)⟩⟩, ⟨.polynomial 1, [52, 0, 82], ⟨568, false, (4609/10000)⟩⟩]
def state12 : List Endpoint := [⟨568, false, (4609/10000)⟩, ⟨56, true, (319001/1000000)⟩, ⟨48, true, (318097/1000000)⟩, ⟨25, true, (89721/250000)⟩, ⟨67, false, (141751/500000)⟩, ⟨17, true, (27557/200000)⟩, ⟨678, true, (16857/125000)⟩, ⟨67, true, (133001/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [12, 83, 59], ⟨18, true, (38961/125000)⟩⟩, ⟨.polynomial 67, [8, 84, 7], ⟨78, true, (360857/1000000)⟩⟩, ⟨.polynomial 68, [23, 80, 11], ⟨235, true, (360699/1000000)⟩⟩, ⟨.polynomial 69, [24, 79, 72], ⟨237, true, (30889/100000)⟩⟩, ⟨.polynomial 70, [25, 20, 72], ⟨239, true, (287/800)⟩⟩, ⟨.polynomial 71, [85, 83, 23], ⟨245, true, (356999/1000000)⟩⟩, ⟨.polynomial 72, [86, 82, 19], ⟨247, true, (76953/250000)⟩⟩, ⟨.polynomial 73, [15, 83, 13], ⟨268, false, (349899/1000000)⟩⟩]
def state13 : List Endpoint := [⟨268, false, (349899/1000000)⟩, ⟨247, true, (76953/250000)⟩, ⟨245, true, (356999/1000000)⟩, ⟨239, true, (287/800)⟩, ⟨237, true, (30889/100000)⟩, ⟨235, true, (360699/1000000)⟩, ⟨78, true, (360857/1000000)⟩, ⟨18, true, (38961/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [36, 75, 68], ⟨359, true, (34761/100000)⟩⟩, ⟨.polynomial 75, [79, 78, 36], ⟨137, true, (302279/1000000)⟩⟩, ⟨.polynomial 76, [80, 25, 69], ⟨138, true, (305363/1000000)⟩⟩, ⟨.polynomial 77, [25, 78, 68], ⟨389, true, (71693/200000)⟩⟩, ⟨.polynomial 78, [29, 76, 38], ⟨145, true, (153649/500000)⟩⟩, ⟨.polynomial 79, [39, 75, 40], ⟨156, true, (305329/1000000)⟩⟩, ⟨.polynomial 80, [20, 72, 71], ⟨689, true, (40107/125000)⟩⟩, ⟨.polynomial 6, [105, 100, 18, 58, 69], ⟨28, true, (30113/250000)⟩⟩]
def state14 : List Endpoint := [⟨28, true, (30113/250000)⟩, ⟨689, true, (40107/125000)⟩, ⟨156, true, (305329/1000000)⟩, ⟨145, true, (153649/500000)⟩, ⟨389, true, (71693/200000)⟩, ⟨138, true, (305363/1000000)⟩, ⟨137, true, (302279/1000000)⟩, ⟨359, true, (34761/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [101, 100, 50, 15, 68], ⟨15, true, (125751/1000000)⟩⟩, ⟨.polynomial 81, [98, 96, 12, 53, 66], ⟨234, true, (16179/125000)⟩⟩, ⟨.polynomial 11, [92, 7, 90, 89, 51], ⟨358, true, (148097/1000000)⟩⟩, ⟨.polynomial 82, [1, 85, 13, 91, 51], ⟨248, true, (36959/250000)⟩⟩, ⟨.polynomial 83, [93, 86, 92, 7, 52], ⟨148, true, (726/3125)⟩⟩, ⟨.polynomial 84, [93, 86, 59, 87, 53], ⟨489, true, (27399/200000)⟩⟩, ⟨.polynomial 13, [110, 99, 108, 19, 78], ⟨357, true, (167331/1000000)⟩⟩, ⟨.polynomial 14, [6, 0, 109, 94, 77], ⟨157, true, (3103/31250)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (3103/31250)⟩, ⟨357, true, (167331/1000000)⟩, ⟨489, true, (27399/200000)⟩, ⟨148, true, (726/3125)⟩, ⟨248, true, (36959/250000)⟩, ⟨358, true, (148097/1000000)⟩, ⟨234, true, (16179/125000)⟩, ⟨15, true, (125751/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [5, 89, 15, 90, 56], ⟨589, true, (2354/15625)⟩⟩, ⟨.polynomial 86, [26, 84, 108, 11, 25], ⟨16, true, (15747/125000)⟩⟩, ⟨.polynomial 87, [27, 11, 109, 87, 26], ⟨69, true, (278369/1000000)⟩⟩, ⟨.polynomial 88, [113, 85, 68, 89, 31], ⟨579, true, (95433/1000000)⟩⟩, ⟨.polynomial 19, [12, 16, 110, 109, 77], ⟨38, true, (12433/100000)⟩⟩, ⟨.polynomial 89, [13, 14, 112, 104, 81], ⟨268, true, (59107/500000)⟩⟩, ⟨.polynomial 22, [115, 15, 113, 5, 82], ⟨568, true, (271147/1000000)⟩⟩, ⟨.polynomial 23, [26, 88, 106, 98, 78], ⟨279, true, (166431/1000000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (166431/1000000)⟩, ⟨568, true, (271147/1000000)⟩, ⟨268, true, (59107/500000)⟩, ⟨38, true, (12433/100000)⟩, ⟨579, true, (95433/1000000)⟩, ⟨69, true, (278369/1000000)⟩, ⟨16, true, (15747/125000)⟩, ⟨589, true, (2354/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [111, 89, 0, 10, 81], ⟨479, true, (10081/100000)⟩⟩, ⟨.polynomial 90, [114, 6, 21, 44, 28, 116, 82], ⟨36, true, (117883/1000000)⟩⟩, ⟨.polynomial 91, [110, 116, 92, 18, 2, 117, 64], ⟨269, true, (15763/100000)⟩⟩, ⟨.polynomial 92, [97, 6, 104, 120, 12, 118, 65], ⟨356, true, (79199/500000)⟩⟩, ⟨.polynomial 93, [107, 47, 19, 57, 71, 114, 90], ⟨126, true, (32071/250000)⟩⟩, ⟨.polynomial 94, [17, 105, 15, 58, 116, 52, 86], ⟨346, true, (130911/1000000)⟩⟩, ⟨.polynomial 30, [95, 111, 26, 102, 105, 17, 83], ⟨378, true, (179753/1000000)⟩⟩, ⟨.polynomial 32, [38, 6, 121, 103, 123, 63, 83], ⟨47, true, (78589/500000)⟩⟩]
def state17 : List Endpoint := [⟨47, true, (78589/500000)⟩, ⟨378, true, (179753/1000000)⟩, ⟨346, true, (130911/1000000)⟩, ⟨126, true, (32071/250000)⟩, ⟨356, true, (79199/500000)⟩, ⟨269, true, (15763/100000)⟩, ⟨36, true, (117883/1000000)⟩, ⟨479, true, (10081/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨47, true, (78589/500000)⟩, ⟨378, true, (179753/1000000)⟩, ⟨346, true, (130911/1000000)⟩, ⟨126, true, (32071/250000)⟩, ⟨356, true, (79199/500000)⟩, ⟨269, true, (15763/100000)⟩, ⟨36, true, (117883/1000000)⟩, ⟨479, true, (10081/100000)⟩, ⟨279, true, (166431/1000000)⟩, ⟨568, true, (271147/1000000)⟩, ⟨268, true, (59107/500000)⟩, ⟨38, true, (12433/100000)⟩, ⟨579, true, (95433/1000000)⟩, ⟨69, true, (278369/1000000)⟩, ⟨16, true, (15747/125000)⟩, ⟨157, true, (3103/31250)⟩, ⟨357, true, (167331/1000000)⟩, ⟨248, true, (36959/250000)⟩, ⟨358, true, (148097/1000000)⟩, ⟨15, true, (125751/1000000)⟩, ⟨689, true, (40107/125000)⟩, ⟨389, true, (71693/200000)⟩, ⟨137, true, (302279/1000000)⟩, ⟨268, false, (349899/1000000)⟩, ⟨247, true, (76953/250000)⟩, ⟨239, true, (287/800)⟩, ⟨237, true, (30889/100000)⟩, ⟨78, true, (360857/1000000)⟩, ⟨568, false, (4609/10000)⟩, ⟨56, true, (319001/1000000)⟩, ⟨48, true, (318097/1000000)⟩, ⟨25, true, (89721/250000)⟩, ⟨17, true, (27557/200000)⟩, ⟨678, true, (16857/125000)⟩, ⟨67, true, (133001/1000000)⟩, ⟨278, false, (115551/200000)⟩, ⟨27, true, (43221/250000)⟩, ⟨467, true, (30453/250000)⟩, ⟨457, true, (14781/125000)⟩, ⟨69, false, (492601/1000000)⟩, ⟨56, false, (238571/500000)⟩, ⟨236, true, (12289/100000)⟩, ⟨179, true, (23647/200000)⟩, ⟨478, true, (134299/1000000)⟩, ⟨167, true, (116279/1000000)⟩, ⟨247, false, (551919/1000000)⟩, ⟨37, false, (573661/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨389, false, (29413250373/50000000000)⟩, ⟨135, false, (430951/500000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨25, false, (293092719857/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (69049/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 23, 25, 28, 30, 32, 33, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 48, 50, 53, 57, 59, 60, 61, 62, 64, 67, 69, 71, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 95, [82, 7, 21, 24, 25, 43, 53], ⟨347, true, (24223/125000)⟩⟩, ⟨.polynomial 33, [85, 13, 21, 88, 84, 65, 40], ⟨578, true, (41923/200000)⟩⟩, ⟨.polynomial 96, [70, 24, 20, 68, 76, 17, 49], ⟨178, true, (167057/1000000)⟩⟩, ⟨.polynomial 38, [32, 64, 87, 15, 89, 65, 31], ⟨79, true, (111829/500000)⟩⟩, ⟨.polynomial 40, [10, 38, 75], ⟨37, true, (85971/250000)⟩⟩, ⟨.polynomial 41, [5, 92, 43], ⟨45, true, (184213/500000)⟩⟩, ⟨.polynomial 44, [20, 90, 69], ⟨18, true, (38997/125000)⟩⟩, ⟨.polynomial 97, [91, 63, 27], ⟨69, false, (91809/200000)⟩⟩]
def state18 : List Endpoint := [⟨69, false, (91809/200000)⟩, ⟨18, true, (38997/125000)⟩, ⟨45, true, (184213/500000)⟩, ⟨37, true, (85971/250000)⟩, ⟨79, true, (111829/500000)⟩, ⟨178, true, (167057/1000000)⟩, ⟨578, true, (41923/200000)⟩, ⟨347, true, (24223/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 98, [4, 64, 69], ⟨78, false, (556243/1000000)⟩⟩, ⟨.polynomial 46, [50, 88, 13], ⟨235, true, (23393/62500)⟩⟩, ⟨.polynomial 49, [88, 18, 22], ⟨259, true, (22179/62500)⟩⟩, ⟨.polynomial 50, [10, 80, 18], ⟨349, true, (193797/500000)⟩⟩, ⟨.polynomial 51, [28, 81, 24], ⟨359, true, (88941/250000)⟩⟩, ⟨.polynomial 52, [14, 82, 74], ⟨389, true, (365753/1000000)⟩⟩, ⟨.polynomial 53, [52, 80, 29], ⟨145, true, (19409/62500)⟩⟩, ⟨.polynomial 54, [52, 22, 77], ⟨469, true, (157811/500000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (157811/500000)⟩, ⟨145, true, (19409/62500)⟩, ⟨389, true, (365753/1000000)⟩, ⟨359, true, (88941/250000)⟩, ⟨349, true, (193797/500000)⟩, ⟨259, true, (22179/62500)⟩, ⟨235, true, (23393/62500)⟩, ⟨78, false, (556243/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [31, 80, 60], ⟨156, true, (12343/40000)⟩⟩, ⟨.polynomial 99, [81, 29, 79], ⟨569, true, (281433/1000000)⟩⟩, ⟨.polynomial 56, [15, 60, 79], ⟨189, true, (94573/250000)⟩⟩, ⟨.polynomial 60, [8, 79], ⟨59, true, (37881/250000)⟩⟩, ⟨.polynomial 100, [46, 65], ⟨234, true, (889/6250)⟩⟩, ⟨.polynomial 61, [8, 72], ⟨589, true, (30237/200000)⟩⟩, ⟨.polynomial 62, [7], ⟨134, false, (43091/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 101, 110, 59, 112, 13], ⟨357, true, (84743/500000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (84743/500000)⟩, ⟨134, false, (43091/62500)⟩, ⟨589, true, (30237/200000)⟩, ⟨234, true, (889/6250)⟩, ⟨59, true, (37881/250000)⟩, ⟨189, true, (94573/250000)⟩, ⟨569, true, (281433/1000000)⟩, ⟨156, true, (12343/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [84, 102, 111, 60, 54, 41, 92], ⟨478, true, (34353/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [84, 27, 113, 31, 57, 47, 91], ⟨167, true, (127083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 2, 113, 21, 45, 99], ⟨157, true, (99611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [73, 98, 61, 33, 57, 101, 2], ⟨468, true, (69309/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [68, 92, 62, 115, 58, 96, 0], ⟨478, true, (29153/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [86, 38, 113, 58, 85, 7], ⟨689, false, (444793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 28, 57, 117, 115, 95, 11], ⟨179, true, (24679/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [22, 64, 115, 65, 122, 57, 113], ⟨236, true, (25819/200000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (25819/200000)⟩, ⟨179, true, (24679/200000)⟩, ⟨689, false, (444793/1000000)⟩, ⟨478, true, (29153/200000)⟩, ⟨468, true, (69309/500000)⟩, ⟨157, true, (99611/1000000)⟩, ⟨167, true, (127083/1000000)⟩, ⟨478, true, (34353/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨236, true, (25819/200000)⟩, ⟨179, true, (24679/200000)⟩, ⟨689, false, (444793/1000000)⟩, ⟨478, true, (29153/200000)⟩, ⟨468, true, (69309/500000)⟩, ⟨157, true, (99611/1000000)⟩, ⟨167, true, (127083/1000000)⟩, ⟨357, true, (84743/500000)⟩, ⟨134, false, (43091/62500)⟩, ⟨234, true, (889/6250)⟩, ⟨59, true, (37881/250000)⟩, ⟨569, true, (281433/1000000)⟩, ⟨156, true, (12343/40000)⟩, ⟨469, true, (157811/500000)⟩, ⟨389, true, (365753/1000000)⟩, ⟨349, true, (193797/500000)⟩, ⟨78, false, (556243/1000000)⟩, ⟨69, false, (91809/200000)⟩, ⟨18, true, (38997/125000)⟩, ⟨45, true, (184213/500000)⟩, ⟨79, true, (111829/500000)⟩, ⟨178, true, (167057/1000000)⟩, ⟨578, true, (41923/200000)⟩, ⟨47, true, (78589/500000)⟩, ⟨126, true, (32071/250000)⟩, ⟨356, true, (79199/500000)⟩, ⟨269, true, (15763/100000)⟩, ⟨479, true, (10081/100000)⟩, ⟨279, true, (166431/1000000)⟩, ⟨268, true, (59107/500000)⟩, ⟨38, true, (12433/100000)⟩, ⟨69, true, (278369/1000000)⟩, ⟨689, true, (40107/125000)⟩, ⟨137, true, (302279/1000000)⟩, ⟨268, false, (349899/1000000)⟩, ⟨247, true, (76953/250000)⟩, ⟨78, true, (360857/1000000)⟩, ⟨56, true, (319001/1000000)⟩, ⟨48, true, (318097/1000000)⟩, ⟨25, true, (89721/250000)⟩, ⟨17, true, (27557/200000)⟩, ⟨678, true, (16857/125000)⟩, ⟨278, false, (115551/200000)⟩, ⟨37, false, (573661/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨135, false, (430951/500000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (69049/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 18, 20, 23, 24, 25, 26, 28, 29, 30, 32, 35, 36, 37, 39, 40, 42, 43, 45, 52, 54, 55, 56, 59, 61, 62, 63, 64, 65, 67, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [52, 32, 31, 79, 53, 10], ⟨56, false, (221451/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [53, 33, 32, 80, 20, 64, 63], ⟨456, true, (194239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [54, 58, 22, 38, 21, 65, 64], ⟨457, true, (15293/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [54, 16, 29, 79, 80, 72, 17], ⟨368, true, (122277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 31, 32, 39, 81, 73, 18], ⟨378, true, (94951/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [55, 63, 34, 29, 40, 66, 8], ⟨467, true, (127983/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [48, 47, 35, 78, 91, 46, 24], ⟨16, true, (137411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [55, 19, 74, 32, 93, 46, 92], ⟨26, true, (121689/1000000)⟩⟩]
def state22 : List Endpoint := [⟨26, true, (121689/1000000)⟩, ⟨16, true, (137411/1000000)⟩, ⟨467, true, (127983/1000000)⟩, ⟨378, true, (94951/500000)⟩, ⟨368, true, (122277/1000000)⟩, ⟨457, true, (15293/125000)⟩, ⟨456, true, (194239/1000000)⟩, ⟨56, false, (221451/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 13, 41, 15, 94, 47, 93], ⟨27, true, (23281/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 14, 70, 6, 92, 46, 2], ⟨67, true, (141723/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 11, 37, 71, 48, 28, 88], ⟨78, true, (3789/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [57, 12, 38, 72, 15, 69, 43], ⟨678, true, (35617/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [14, 68, 69, 0, 5, 30, 92], ⟨17, true, (14807/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [15, 69, 70, 1, 92, 30], ⟨67, false, (247641/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [16, 70, 71, 2, 48, 63], ⟨278, false, (115451/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [17, 71, 72, 3, 41, 86], ⟨279, true, (178063/1000000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (178063/1000000)⟩, ⟨278, false, (115451/200000)⟩, ⟨67, false, (247641/1000000)⟩, ⟨17, true, (14807/100000)⟩, ⟨678, true, (35617/250000)⟩, ⟨78, true, (3789/10000)⟩, ⟨67, true, (141723/1000000)⟩, ⟨27, true, (23281/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [18, 72, 73, 4, 18], ⟨678, false, (258793/1000000)⟩⟩, ⟨.polynomial 0, [8, 99, 90], ⟨25, true, (46531/125000)⟩⟩, ⟨.polynomial 101, [61, 8, 84], ⟨36, false, (169469/500000)⟩⟩, ⟨.polynomial 102, [42, 101, 16], ⟨45, true, (186261/500000)⟩⟩, ⟨.polynomial 64, [103, 99, 24], ⟨48, true, (162309/500000)⟩⟩, ⟨.polynomial 65, [103, 11, 80], ⟨56, true, (327723/1000000)⟩⟩, ⟨.polynomial 1, [75, 0, 101], ⟨568, false, (226089/500000)⟩⟩, ⟨.polynomial 66, [16, 102, 81], ⟨18, true, (323411/1000000)⟩⟩]
def state24 : List Endpoint := [⟨18, true, (323411/1000000)⟩, ⟨568, false, (226089/500000)⟩, ⟨56, true, (327723/1000000)⟩, ⟨48, true, (162309/500000)⟩, ⟨45, true, (186261/500000)⟩, ⟨36, false, (169469/500000)⟩, ⟨25, true, (46531/125000)⟩, ⟨678, false, (258793/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 103, [13, 44, 80], ⟨89, true, (347779/500000)⟩⟩, ⟨.polynomial 68, [25, 99, 50], ⟨235, true, (380493/1000000)⟩⟩, ⟨.polynomial 69, [26, 98, 92], ⟨237, true, (63019/200000)⟩⟩, ⟨.polynomial 70, [27, 53, 92], ⟨239, true, (15189/40000)⟩⟩, ⟨.polynomial 71, [104, 102, 26], ⟨245, true, (380239/1000000)⟩⟩, ⟨.polynomial 72, [105, 101, 23], ⟨247, true, (313983/1000000)⟩⟩, ⟨.polynomial 73, [15, 102, 18], ⟨268, false, (341787/1000000)⟩⟩, ⟨.polynomial 75, [98, 97, 37], ⟨137, true, (313083/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (313083/1000000)⟩, ⟨268, false, (341787/1000000)⟩, ⟨247, true, (313983/1000000)⟩, ⟨245, true, (380239/1000000)⟩, ⟨239, true, (15189/40000)⟩, ⟨237, true, (63019/200000)⟩, ⟨235, true, (380493/1000000)⟩, ⟨89, true, (347779/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 76, [99, 28, 90], ⟨138, true, (308277/1000000)⟩⟩, ⟨.polynomial 77, [28, 97, 89], ⟨389, true, (187951/500000)⟩⟩, ⟨.polynomial 79, [39, 93, 40], ⟨156, true, (159847/500000)⟩⟩, ⟨.polynomial 104, [56, 36, 91], ⟨189, true, (95863/250000)⟩⟩, ⟨.polynomial 80, [24, 93, 92], ⟨689, true, (82117/250000)⟩⟩, ⟨.polynomial 6, [123, 118, 19, 67, 91], ⟨28, true, (6429/50000)⟩⟩, ⟨.polynomial 7, [122, 117, 68, 16, 91], ⟨36, true, (60309/500000)⟩⟩, ⟨.polynomial 11, [109, 6, 108, 107, 47], ⟨358, true, (971/6250)⟩⟩]
def state26 : List Endpoint := [⟨358, true, (971/6250)⟩, ⟨36, true, (60309/500000)⟩, ⟨28, true, (6429/50000)⟩, ⟨689, true, (82117/250000)⟩, ⟨189, true, (95863/250000)⟩, ⟨156, true, (159847/500000)⟩, ⟨389, true, (187951/500000)⟩, ⟨138, true, (308277/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨358, true, (971/6250)⟩, ⟨36, true, (60309/500000)⟩, ⟨28, true, (6429/50000)⟩, ⟨689, true, (82117/250000)⟩, ⟨189, true, (95863/250000)⟩, ⟨156, true, (159847/500000)⟩, ⟨389, true, (187951/500000)⟩, ⟨137, true, (313083/1000000)⟩, ⟨268, false, (341787/1000000)⟩, ⟨247, true, (313983/1000000)⟩, ⟨245, true, (380239/1000000)⟩, ⟨239, true, (15189/40000)⟩, ⟨237, true, (63019/200000)⟩, ⟨235, true, (380493/1000000)⟩, ⟨89, true, (347779/500000)⟩, ⟨18, true, (323411/1000000)⟩, ⟨568, false, (226089/500000)⟩, ⟨56, true, (327723/1000000)⟩, ⟨48, true, (162309/500000)⟩, ⟨45, true, (186261/500000)⟩, ⟨36, false, (169469/500000)⟩, ⟨25, true, (46531/125000)⟩, ⟨678, false, (258793/1000000)⟩, ⟨279, true, (178063/1000000)⟩, ⟨278, false, (115451/200000)⟩, ⟨67, false, (247641/1000000)⟩, ⟨17, true, (14807/100000)⟩, ⟨678, true, (35617/250000)⟩, ⟨78, true, (3789/10000)⟩, ⟨67, true, (141723/1000000)⟩, ⟨26, true, (121689/1000000)⟩, ⟨16, true, (137411/1000000)⟩, ⟨467, true, (127983/1000000)⟩, ⟨368, true, (122277/1000000)⟩, ⟨457, true, (15293/125000)⟩, ⟨56, false, (221451/500000)⟩, ⟨236, true, (25819/200000)⟩, ⟨179, true, (24679/200000)⟩, ⟨689, false, (444793/1000000)⟩, ⟨478, true, (29153/200000)⟩, ⟨167, true, (127083/1000000)⟩, ⟨234, true, (889/6250)⟩, ⟨569, true, (281433/1000000)⟩, ⟨349, true, (193797/500000)⟩, ⟨78, false, (556243/1000000)⟩, ⟨69, false, (91809/200000)⟩, ⟨79, true, (111829/500000)⟩, ⟨578, true, (41923/200000)⟩, ⟨269, true, (15763/100000)⟩, ⟨37, false, (573661/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 39, 40, 41, 42, 43, 46, 49, 51, 55, 56, 57, 60, 62, 66, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 82, [41, 68, 10, 74, 50], ⟨248, true, (19849/125000)⟩⟩, ⟨.polynomial 84, [75, 68, 44, 69, 51], ⟨489, true, (73031/500000)⟩⟩, ⟨.polynomial 105, [89, 70, 21, 2, 60], ⟨345, true, (140241/1000000)⟩⟩, ⟨.polynomial 106, [33, 6, 85, 51, 48], ⟨268, true, (119009/1000000)⟩⟩, ⟨.polynomial 107, [5, 68, 21, 75, 29], ⟨356, true, (168371/1000000)⟩⟩, ⟨.polynomial 87, [22, 8, 87, 47, 21], ⟨69, true, (36993/125000)⟩⟩, ⟨.polynomial 87, [23, 9, 88, 48, 51], ⟨568, true, (291517/1000000)⟩⟩, ⟨.polynomial 108, [83, 10, 3, 69, 29], ⟨269, true, (32161/200000)⟩⟩]
def state27 : List Endpoint := [⟨269, true, (32161/200000)⟩, ⟨568, true, (291517/1000000)⟩, ⟨69, true, (36993/125000)⟩, ⟨356, true, (168371/1000000)⟩, ⟨268, true, (119009/1000000)⟩, ⟨345, true, (140241/1000000)⟩, ⟨489, true, (73031/500000)⟩, ⟨248, true, (19849/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 88, [93, 70, 54, 72, 33], ⟨579, true, (59459/500000)⟩⟩, ⟨.polynomial 19, [11, 15, 23, 90, 63], ⟨38, true, (8153/62500)⟩⟩, ⟨.polynomial 24, [89, 71, 33, 8, 64], ⟨479, true, (104513/1000000)⟩⟩, ⟨.polynomial 109, [3, 72, 86, 73, 49], ⟨279, true, (178727/1000000)⟩⟩, ⟨.polynomial 90, [93, 6, 18, 42, 23, 94, 66], ⟨36, true, (125323/1000000)⟩⟩, ⟨.polynomial 91, [89, 27, 75, 15, 1, 95, 57], ⟨269, true, (20959/125000)⟩⟩, ⟨.polynomial 94, [13, 84, 12, 50, 93, 47, 68], ⟨346, true, (68377/500000)⟩⟩, ⟨.polynomial 32, [30, 4, 29, 81, 98, 54, 66], ⟨47, true, (81191/500000)⟩⟩]
def state28 : List Endpoint := [⟨47, true, (81191/500000)⟩, ⟨346, true, (68377/500000)⟩, ⟨269, true, (20959/125000)⟩, ⟨36, true, (125323/1000000)⟩, ⟨279, true, (178727/1000000)⟩, ⟨479, true, (104513/1000000)⟩, ⟨38, true, (8153/62500)⟩, ⟨579, true, (59459/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 110, [31, 7, 20, 101, 99, 63, 73], ⟨157, true, (21449/200000)⟩⟩, ⟨.polynomial 33, [99, 8, 20, 102, 31, 81, 62], ⟨578, true, (115777/500000)⟩⟩, ⟨.polynomial 111, [107, 23, 31, 49, 39, 90, 77], ⟨126, true, (67661/500000)⟩⟩, ⟨.polynomial 96, [87, 26, 19, 85, 93, 2, 69], ⟨178, true, (43741/250000)⟩⟩, ⟨.polynomial 112, [109, 13, 33, 102, 41, 53, 79], ⟨268, true, (3133/25000)⟩⟩, ⟨.polynomial 113, [40, 82, 89, 67, 39, 12, 79], ⟨479, true, (107741/1000000)⟩⟩, ⟨.polynomial 38, [39, 83, 104, 13, 106, 84, 38], ⟨79, true, (234597/1000000)⟩⟩, ⟨.polynomial 97, [105, 17, 26], ⟨89, true, (179353/250000)⟩⟩]
def state29 : List Endpoint := [⟨89, true, (179353/250000)⟩, ⟨79, true, (234597/1000000)⟩, ⟨479, true, (107741/1000000)⟩, ⟨268, true, (3133/25000)⟩, ⟨178, true, (43741/250000)⟩, ⟨126, true, (67661/500000)⟩, ⟨578, true, (115777/500000)⟩, ⟨157, true, (21449/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 97, [106, 81, 27], ⟨69, false, (451433/1000000)⟩⟩, ⟨.polynomial 98, [2, 82, 86], ⟨78, false, (68163/125000)⟩⟩, ⟨.polynomial 114, [102, 5, 53], ⟨278, true, (90197/250000)⟩⟩, ⟨.polynomial 53, [61, 93, 10], ⟨145, true, (322589/1000000)⟩⟩, ⟨.polynomial 54, [60, 6, 90], ⟨469, true, (82181/250000)⟩⟩, ⟨.polynomial 55, [12, 93, 69], ⟨156, true, (10229/31250)⟩⟩, ⟨.polynomial 99, [94, 21, 92], ⟨569, true, (152459/500000)⟩⟩, ⟨.polynomial 56, [11, 68, 92], ⟨189, true, (391359/1000000)⟩⟩]
def state30 : List Endpoint := [⟨189, true, (391359/1000000)⟩, ⟨569, true, (152459/500000)⟩, ⟨156, true, (10229/31250)⟩, ⟨469, true, (82181/250000)⟩, ⟨145, true, (322589/1000000)⟩, ⟨278, true, (90197/250000)⟩, ⟨78, false, (68163/125000)⟩, ⟨69, false, (451433/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨189, true, (391359/1000000)⟩, ⟨569, true, (152459/500000)⟩, ⟨156, true, (10229/31250)⟩, ⟨469, true, (82181/250000)⟩, ⟨145, true, (322589/1000000)⟩, ⟨278, true, (90197/250000)⟩, ⟨78, false, (68163/125000)⟩, ⟨69, false, (451433/1000000)⟩, ⟨89, true, (179353/250000)⟩, ⟨79, true, (234597/1000000)⟩, ⟨479, true, (107741/1000000)⟩, ⟨268, true, (3133/25000)⟩, ⟨178, true, (43741/250000)⟩, ⟨126, true, (67661/500000)⟩, ⟨578, true, (115777/500000)⟩, ⟨157, true, (21449/200000)⟩, ⟨47, true, (81191/500000)⟩, ⟨346, true, (68377/500000)⟩, ⟨269, true, (20959/125000)⟩, ⟨36, true, (125323/1000000)⟩, ⟨279, true, (178727/1000000)⟩, ⟨38, true, (8153/62500)⟩, ⟨568, true, (291517/1000000)⟩, ⟨69, true, (36993/125000)⟩, ⟨356, true, (168371/1000000)⟩, ⟨345, true, (140241/1000000)⟩, ⟨689, true, (82117/250000)⟩, ⟨389, true, (187951/500000)⟩, ⟨137, true, (313083/1000000)⟩, ⟨268, false, (341787/1000000)⟩, ⟨247, true, (313983/1000000)⟩, ⟨245, true, (380239/1000000)⟩, ⟨237, true, (63019/200000)⟩, ⟨18, true, (323411/1000000)⟩, ⟨568, false, (226089/500000)⟩, ⟨56, true, (327723/1000000)⟩, ⟨48, true, (162309/500000)⟩, ⟨36, false, (169469/500000)⟩, ⟨25, true, (46531/125000)⟩, ⟨278, false, (115451/200000)⟩, ⟨17, true, (14807/100000)⟩, ⟨678, true, (35617/250000)⟩, ⟨78, true, (3789/10000)⟩, ⟨67, true, (141723/1000000)⟩, ⟨56, false, (221451/500000)⟩, ⟨689, false, (444793/1000000)⟩, ⟨478, true, (29153/200000)⟩, ⟨37, false, (573661/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 29, 35, 38, 39, 40, 41, 42, 44, 47, 48, 49, 50, 52, 53, 56, 58, 59, 60, 61, 67, 70, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120, 121] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 115, [1, 44], ⟨59, true, (34581/200000)⟩⟩, ⟨.polynomial 116, [2, 46], ⟨589, true, (172341/1000000)⟩⟩, ⟨.polynomial 62, [6], ⟨134, false, (677411/1000000)⟩⟩, ⟨.polynomial 63, [28], ⟨135, false, (859759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [62, 21, 86, 23, 44, 32, 68], ⟨167, true, (3267/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [52, 74, 48, 24, 41, 77, 51], ⟨468, true, (35519/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [50, 68, 49, 87, 63, 43], ⟨37, false, (57111/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 69, 50, 88, 90, 31], ⟨357, true, (181079/1000000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (181079/1000000)⟩, ⟨37, false, (57111/100000)⟩, ⟨468, true, (35519/250000)⟩, ⟨167, true, (3267/25000)⟩, ⟨135, false, (859759/1000000)⟩, ⟨134, false, (677411/1000000)⟩, ⟨589, true, (172341/1000000)⟩, ⟨59, true, (34581/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 70, 51, 89, 44, 74, 2], ⟨478, true, (151939/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [53, 71, 52, 90, 88, 43], ⟨678, false, (48551/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [66, 32, 89, 45, 90, 73, 10], ⟨169, true, (25627/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [67, 33, 90, 46, 66, 9], ⟨689, false, (433817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 26, 54, 93, 92, 75, 12], ⟨179, true, (124787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [19, 54, 92, 56, 98, 45, 91], ⟨236, true, (130877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [69, 40, 37, 93, 70, 13], ⟨56, false, (108253/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 18, 33, 92, 93, 87, 42], ⟨368, true, (61683/500000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (61683/500000)⟩, ⟨56, false, (108253/250000)⟩, ⟨236, true, (130877/1000000)⟩, ⟨179, true, (124787/1000000)⟩, ⟨689, false, (433817/1000000)⟩, ⟨169, true, (25627/125000)⟩, ⟨678, false, (48551/200000)⟩, ⟨478, true, (151939/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 26, 36, 46, 94, 88, 43], ⟨378, true, (195523/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [70, 78, 28, 30, 47, 81, 8], ⟨467, true, (130313/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [57, 59, 29, 92, 102, 58, 51], ⟨16, true, (35519/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [71, 45, 37, 30, 50, 85, 84], ⟨456, true, (201897/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [72, 79, 40, 25, 51, 86, 85], ⟨457, true, (15479/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 23, 91, 45, 106, 59, 105], ⟨26, true, (61603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 37, 50, 14, 107, 60, 106], ⟨27, true, (3042/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 38, 87, 2, 105, 58, 4], ⟨67, true, (144403/1000000)⟩⟩]
def state33 : List Endpoint := [⟨67, true, (144403/1000000)⟩, ⟨27, true, (3042/15625)⟩, ⟨26, true, (61603/500000)⟩, ⟨457, true, (15479/125000)⟩, ⟨456, true, (201897/1000000)⟩, ⟨16, true, (35519/250000)⟩, ⟨467, true, (130313/1000000)⟩, ⟨378, true, (195523/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 11, 34, 88, 60, 57, 32], ⟨78, true, (195637/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [75, 12, 35, 89, 19, 86, 51], ⟨678, true, (144687/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [75, 85, 13, 38, 30, 92, 91], ⟨457, true, (15493/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [15, 86, 87, 1, 8, 60, 107], ⟨17, true, (30583/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [16, 87, 88, 2, 107, 35], ⟨67, false, (29743/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [17, 88, 89, 3, 58, 81], ⟨278, false, (2841/5000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [18, 89, 90, 4, 91, 79], ⟨178, false, (23389/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [19, 90, 91, 5, 20, 31], ⟨179, true, (15981/125000)⟩⟩]
def state34 : List Endpoint := [⟨179, true, (15981/125000)⟩, ⟨178, false, (23389/62500)⟩, ⟨278, false, (2841/5000)⟩, ⟨67, false, (29743/125000)⟩, ⟨17, true, (30583/200000)⟩, ⟨457, true, (15493/125000)⟩, ⟨678, true, (144687/1000000)⟩, ⟨78, true, (195637/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨179, true, (15981/125000)⟩, ⟨178, false, (23389/62500)⟩, ⟨278, false, (2841/5000)⟩, ⟨67, false, (29743/125000)⟩, ⟨17, true, (30583/200000)⟩, ⟨457, true, (15493/125000)⟩, ⟨678, true, (144687/1000000)⟩, ⟨78, true, (195637/500000)⟩, ⟨67, true, (144403/1000000)⟩, ⟨27, true, (3042/15625)⟩, ⟨26, true, (61603/500000)⟩, ⟨456, true, (201897/1000000)⟩, ⟨16, true, (35519/250000)⟩, ⟨467, true, (130313/1000000)⟩, ⟨378, true, (195523/1000000)⟩, ⟨368, true, (61683/500000)⟩, ⟨56, false, (108253/250000)⟩, ⟨236, true, (130877/1000000)⟩, ⟨689, false, (433817/1000000)⟩, ⟨169, true, (25627/125000)⟩, ⟨678, false, (48551/200000)⟩, ⟨478, true, (151939/1000000)⟩, ⟨37, false, (57111/100000)⟩, ⟨468, true, (35519/250000)⟩, ⟨167, true, (3267/25000)⟩, ⟨134, false, (677411/1000000)⟩, ⟨569, true, (152459/500000)⟩, ⟨78, false, (68163/125000)⟩, ⟨69, false, (451433/1000000)⟩, ⟨79, true, (234597/1000000)⟩, ⟨479, true, (107741/1000000)⟩, ⟨268, true, (3133/25000)⟩, ⟨178, true, (43741/250000)⟩, ⟨578, true, (115777/500000)⟩, ⟨157, true, (21449/200000)⟩, ⟨47, true, (81191/500000)⟩, ⟨269, true, (20959/125000)⟩, ⟨36, true, (125323/1000000)⟩, ⟨38, true, (8153/62500)⟩, ⟨356, true, (168371/1000000)⟩, ⟨345, true, (140241/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 33, 38, 39, 41, 42, 43, 44, 46, 47, 48, 50, 51, 53, 56, 57, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 0, [9, 74, 68], ⟨25, true, (23793/62500)⟩⟩, ⟨.polynomial 101, [23, 9, 63], ⟨36, false, (333707/1000000)⟩⟩, ⟨.polynomial 102, [37, 76, 7], ⟨45, true, (189663/500000)⟩⟩, ⟨.polynomial 64, [78, 75, 26], ⟨48, true, (82019/250000)⟩⟩, ⟨.polynomial 65, [78, 12, 59], ⟨56, true, (330403/1000000)⟩⟩, ⟨.polynomial 1, [54, 0, 77], ⟨568, false, (224749/500000)⟩⟩, ⟨.polynomial 117, [80, 13, 39], ⟨58, true, (178957/250000)⟩⟩, ⟨.polynomial 66, [19, 79, 61], ⟨18, true, (82019/250000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (82019/250000)⟩, ⟨58, true, (178957/250000)⟩, ⟨568, false, (224749/500000)⟩, ⟨56, true, (330403/1000000)⟩, ⟨48, true, (82019/250000)⟩, ⟨45, true, (189663/500000)⟩, ⟨36, false, (333707/1000000)⟩, ⟨25, true, (23793/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 103, [15, 37, 60], ⟨89, true, (718871/1000000)⟩⟩, ⟨.polynomial 68, [26, 78, 48], ⟨235, true, (49031/125000)⟩⟩, ⟨.polynomial 69, [27, 77, 72], ⟨237, true, (316877/1000000)⟩⟩, ⟨.polynomial 70, [28, 47, 72], ⟨239, true, (391549/1000000)⟩⟩, ⟨.polynomial 71, [82, 81, 23], ⟨245, true, (387897/1000000)⟩⟩, ⟨.polynomial 72, [83, 80, 26], ⟨247, true, (316313/1000000)⟩⟩, ⟨.polynomial 73, [16, 81, 20], ⟨268, false, (330513/1000000)⟩⟩, ⟨.polynomial 75, [78, 77, 39], ⟨137, true, (7917/25000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (7917/25000)⟩, ⟨268, false, (330513/1000000)⟩, ⟨247, true, (316313/1000000)⟩, ⟨245, true, (387897/1000000)⟩, ⟨239, true, (391549/1000000)⟩, ⟨237, true, (316877/1000000)⟩, ⟨235, true, (49031/125000)⟩, ⟨89, true, (718871/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 76, [79, 31, 70], ⟨138, true, (154683/500000)⟩⟩, ⟨.polynomial 77, [31, 77, 69], ⟨389, true, (381523/1000000)⟩⟩, ⟨.polynomial 118, [31, 48, 71], ⟨469, true, (165527/500000)⟩⟩, ⟨.polynomial 79, [53, 74, 43], ⟨156, true, (13237/40000)⟩⟩, ⟨.polynomial 104, [52, 20, 72], ⟨189, true, (98953/250000)⟩⟩, ⟨.polynomial 80, [27, 74, 73], ⟨689, true, (330687/1000000)⟩⟩, ⟨.polynomial 6, [100, 15, 21, 60, 72], ⟨28, true, (26971/200000)⟩⟩, ⟨.polynomial 11, [63, 6, 88, 87, 48], ⟨358, true, (159323/1000000)⟩⟩]
def state37 : List Endpoint := [⟨358, true, (159323/1000000)⟩, ⟨28, true, (26971/200000)⟩, ⟨689, true, (330687/1000000)⟩, ⟨189, true, (98953/250000)⟩, ⟨156, true, (13237/40000)⟩, ⟨469, true, (165527/500000)⟩, ⟨389, true, (381523/1000000)⟩, ⟨138, true, (154683/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 119, [21, 79, 98, 35, 40], ⟨457, true, (124831/1000000)⟩⟩, ⟨.polynomial 107, [62, 80, 20, 87, 28], ⟨356, true, (178119/1000000)⟩⟩, ⟨.polynomial 87, [21, 4, 98, 52, 20], ⟨69, true, (306157/1000000)⟩⟩, ⟨.polynomial 87, [22, 5, 99, 53, 55], ⟨568, true, (60969/200000)⟩⟩, ⟨.polynomial 108, [95, 6, 59, 81, 48], ⟨269, true, (174697/1000000)⟩⟩, ⟨.polynomial 88, [103, 82, 58, 84, 32], ⟨579, true, (3201/25000)⟩⟩, ⟨.polynomial 120, [43, 82, 51, 83, 50], ⟨479, true, (108131/1000000)⟩⟩, ⟨.polynomial 19, [8, 13, 22, 102, 76], ⟨38, true, (34137/250000)⟩⟩]
def state38 : List Endpoint := [⟨38, true, (34137/250000)⟩, ⟨479, true, (108131/1000000)⟩, ⟨579, true, (3201/25000)⟩, ⟨269, true, (174697/1000000)⟩, ⟨568, true, (60969/200000)⟩, ⟨69, true, (306157/1000000)⟩, ⟨356, true, (178119/1000000)⟩, ⟨457, true, (124831/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 109, [3, 84, 98, 85, 50], ⟨279, true, (186227/1000000)⟩⟩, ⟨.polynomial 121, [52, 85, 12, 86, 51], ⟨179, true, (128803/1000000)⟩⟩, ⟨.polynomial 90, [105, 7, 16, 44, 22, 106, 79], ⟨36, true, (64573/500000)⟩⟩, ⟨.polynomial 91, [102, 26, 88, 12, 2, 107, 62], ⟨269, true, (2217/12500)⟩⟩, ⟨.polynomial 122, [107, 17, 18, 106, 24, 59, 81], ⟨346, true, (17587/125000)⟩⟩, ⟨.polynomial 32, [29, 6, 28, 94, 110, 58, 79], ⟨47, true, (168783/1000000)⟩⟩, ⟨.polynomial 110, [30, 8, 17, 112, 111, 71, 86], ⟨157, true, (114963/1000000)⟩⟩, ⟨.polynomial 33, [111, 9, 17, 113, 30, 94, 67], ⟨578, true, (242597/1000000)⟩⟩]
def state39 : List Endpoint := [⟨578, true, (242597/1000000)⟩, ⟨157, true, (114963/1000000)⟩, ⟨47, true, (168783/1000000)⟩, ⟨346, true, (17587/125000)⟩, ⟨269, true, (2217/12500)⟩, ⟨36, true, (64573/500000)⟩, ⟨179, true, (128803/1000000)⟩, ⟨279, true, (186227/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨578, true, (242597/1000000)⟩, ⟨157, true, (114963/1000000)⟩, ⟨47, true, (168783/1000000)⟩, ⟨346, true, (17587/125000)⟩, ⟨269, true, (2217/12500)⟩, ⟨36, true, (64573/500000)⟩, ⟨179, true, (128803/1000000)⟩, ⟨279, true, (186227/1000000)⟩, ⟨38, true, (34137/250000)⟩, ⟨579, true, (3201/25000)⟩, ⟨568, true, (60969/200000)⟩, ⟨69, true, (306157/1000000)⟩, ⟨356, true, (178119/1000000)⟩, ⟨457, true, (124831/1000000)⟩, ⟨358, true, (159323/1000000)⟩, ⟨689, true, (330687/1000000)⟩, ⟨156, true, (13237/40000)⟩, ⟨389, true, (381523/1000000)⟩, ⟨137, true, (7917/25000)⟩, ⟨268, false, (330513/1000000)⟩, ⟨247, true, (316313/1000000)⟩, ⟨245, true, (387897/1000000)⟩, ⟨237, true, (316877/1000000)⟩, ⟨235, true, (49031/125000)⟩, ⟨18, true, (82019/250000)⟩, ⟨58, true, (178957/250000)⟩, ⟨568, false, (224749/500000)⟩, ⟨56, true, (330403/1000000)⟩, ⟨48, true, (82019/250000)⟩, ⟨45, true, (189663/500000)⟩, ⟨36, false, (333707/1000000)⟩, ⟨25, true, (23793/62500)⟩, ⟨178, false, (23389/62500)⟩, ⟨278, false, (2841/5000)⟩, ⟨17, true, (30583/200000)⟩, ⟨678, true, (144687/1000000)⟩, ⟨67, true, (144403/1000000)⟩, ⟨456, true, (201897/1000000)⟩, ⟨16, true, (35519/250000)⟩, ⟨467, true, (130313/1000000)⟩, ⟨368, true, (61683/500000)⟩, ⟨56, false, (108253/250000)⟩, ⟨689, false, (433817/1000000)⟩, ⟨478, true, (151939/1000000)⟩, ⟨37, false, (57111/100000)⟩, ⟨167, true, (3267/25000)⟩, ⟨79, true, (234597/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 18, 20, 22, 24, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 46, 48, 51, 52, 53, 55, 56, 58, 61, 62, 64, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 111, [84, 16, 23, 38, 31, 69, 56], ⟨126, true, (141441/1000000)⟩⟩, ⟨.polynomial 96, [66, 19, 15, 64, 72, 2, 33], ⟨345, true, (146863/1000000)⟩⟩, ⟨.polynomial 96, [67, 20, 16, 65, 73, 3, 49], ⟨178, true, (179607/1000000)⟩⟩, ⟨.polynomial 112, [87, 13, 26, 81, 34, 43, 59], ⟨268, true, (25941/200000)⟩⟩, ⟨.polynomial 113, [33, 62, 69, 50, 32, 13, 59], ⟨479, true, (113531/1000000)⟩⟩, ⟨.polynomial 38, [32, 63, 83, 14, 30, 64, 31], ⟨79, true, (242953/1000000)⟩⟩, ⟨.polynomial 41, [8, 86, 19], ⟨45, true, (193307/500000)⟩⟩, ⟨.polynomial 97, [85, 18, 22], ⟨89, true, (182461/250000)⟩⟩]
def state40 : List Endpoint := [⟨89, true, (182461/250000)⟩, ⟨45, true, (193307/500000)⟩, ⟨79, true, (242953/1000000)⟩, ⟨479, true, (113531/1000000)⟩, ⟨268, true, (25941/200000)⟩, ⟨178, true, (179607/1000000)⟩, ⟨345, true, (146863/1000000)⟩, ⟨126, true, (141441/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 97, [86, 62, 23], ⟨69, false, (224607/500000)⟩⟩, ⟨.polynomial 98, [3, 63, 67], ⟨78, false, (134237/250000)⟩⟩, ⟨.polynomial 53, [23, 73, 11], ⟨145, true, (166397/500000)⟩⟩, ⟨.polynomial 54, [50, 6, 70], ⟨469, true, (84211/250000)⟩⟩, ⟨.polynomial 55, [13, 73, 57], ⟨156, true, (338643/1000000)⟩⟩, ⟨.polynomial 99, [74, 22, 72], ⟨569, true, (7851/25000)⟩⟩, ⟨.polynomial 123, [24, 0, 56], ⟨589, true, (46267/250000)⟩⟩, ⟨.polynomial 56, [12, 21, 73], ⟨189, true, (40141/100000)⟩⟩]
def state41 : List Endpoint := [⟨189, true, (40141/100000)⟩, ⟨589, true, (46267/250000)⟩, ⟨569, true, (7851/25000)⟩, ⟨156, true, (338643/1000000)⟩, ⟨469, true, (84211/250000)⟩, ⟨145, true, (166397/500000)⟩, ⟨78, false, (134237/250000)⟩, ⟨69, false, (224607/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 115, [2, 57], ⟨59, true, (90557/500000)⟩⟩, ⟨.polynomial 62, [6], ⟨134, false, (333603/500000)⟩⟩, ⟨.polynomial 63, [16], ⟨135, false, (853137/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [76, 22, 100, 24, 53, 37, 82], ⟨167, true, (6617/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [64, 88, 56, 25, 48, 91, 63], ⟨468, true, (144607/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [62, 82, 57, 101, 77, 51], ⟨37, false, (112669/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [63, 83, 58, 102, 104, 34], ⟨357, true, (187309/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [64, 84, 59, 103, 16, 60], ⟨457, true, (126397/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (126397/1000000)⟩, ⟨357, true, (187309/1000000)⟩, ⟨37, false, (112669/200000)⟩, ⟨468, true, (144607/1000000)⟩, ⟨167, true, (6617/50000)⟩, ⟨135, false, (853137/1000000)⟩, ⟨134, false, (333603/500000)⟩, ⟨59, true, (90557/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 85, 60, 104, 52, 89, 3], ⟨478, true, (38643/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [66, 86, 61, 105, 103, 51], ⟨678, false, (236443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [81, 36, 104, 53, 105, 88, 10], ⟨169, true, (26217/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [82, 37, 105, 54, 81, 12], ⟨689, false, (429781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [18, 63, 106, 64, 112, 50, 105], ⟨236, true, (5271/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [83, 44, 40, 107, 84, 12], ⟨56, false, (214959/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [83, 18, 34, 106, 107, 101, 47], ⟨368, true, (12397/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 26, 38, 51, 108, 102, 48], ⟨378, true, (3099/15625)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (3099/15625)⟩, ⟨368, true, (12397/100000)⟩, ⟨56, false, (214959/500000)⟩, ⟨236, true, (5271/40000)⟩, ⟨689, false, (429781/1000000)⟩, ⟨169, true, (26217/125000)⟩, ⟨678, false, (236443/1000000)⟩, ⟨478, true, (38643/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨378, true, (3099/15625)⟩, ⟨368, true, (12397/100000)⟩, ⟨56, false, (214959/500000)⟩, ⟨236, true, (5271/40000)⟩, ⟨689, false, (429781/1000000)⟩, ⟨169, true, (26217/125000)⟩, ⟨678, false, (236443/1000000)⟩, ⟨478, true, (38643/250000)⟩, ⟨457, true, (126397/1000000)⟩, ⟨357, true, (187309/1000000)⟩, ⟨37, false, (112669/200000)⟩, ⟨468, true, (144607/1000000)⟩, ⟨167, true, (6617/50000)⟩, ⟨135, false, (853137/1000000)⟩, ⟨134, false, (333603/500000)⟩, ⟨189, true, (40141/100000)⟩, ⟨569, true, (7851/25000)⟩, ⟨156, true, (338643/1000000)⟩, ⟨78, false, (134237/250000)⟩, ⟨69, false, (224607/500000)⟩, ⟨89, true, (182461/250000)⟩, ⟨79, true, (242953/1000000)⟩, ⟨479, true, (113531/1000000)⟩, ⟨268, true, (25941/200000)⟩, ⟨178, true, (179607/1000000)⟩, ⟨345, true, (146863/1000000)⟩, ⟨126, true, (141441/1000000)⟩, ⟨578, true, (242597/1000000)⟩, ⟨157, true, (114963/1000000)⟩, ⟨47, true, (168783/1000000)⟩, ⟨269, true, (2217/12500)⟩, ⟨179, true, (128803/1000000)⟩, ⟨38, true, (34137/250000)⟩, ⟨356, true, (178119/1000000)⟩, ⟨689, true, (330687/1000000)⟩, ⟨137, true, (7917/25000)⟩, ⟨268, false, (330513/1000000)⟩, ⟨247, true, (316313/1000000)⟩, ⟨245, true, (387897/1000000)⟩, ⟨18, true, (82019/250000)⟩, ⟨56, true, (330403/1000000)⟩, ⟨48, true, (82019/250000)⟩, ⟨25, true, (23793/62500)⟩, ⟨278, false, (2841/5000)⟩, ⟨17, true, (30583/200000)⟩, ⟨678, true, (144687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 40, 44, 47, 50, 51, 52, 53, 56, 59, 60, 63, 65, 66, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [51, 59, 23, 26, 37, 62, 7], ⟨467, true, (26311/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [44, 46, 24, 73, 83, 45, 40], ⟨16, true, (145153/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 36, 32, 25, 40, 66, 65], ⟨456, true, (51389/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 20, 71, 36, 86, 45, 85], ⟨26, true, (3109/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 32, 39, 13, 87, 46, 86], ⟨27, true, (49947/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 33, 67, 13, 85, 45, 3], ⟨67, true, (145811/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [54, 37, 28, 68, 47, 45, 26], ⟨78, true, (198497/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 38, 29, 69, 18, 66, 41], ⟨678, true, (9127/62500)⟩⟩]
def state44 : List Endpoint := [⟨678, true, (9127/62500)⟩, ⟨78, true, (198497/500000)⟩, ⟨67, true, (145811/1000000)⟩, ⟨27, true, (49947/250000)⟩, ⟨26, true, (3109/25000)⟩, ⟨456, true, (51389/250000)⟩, ⟨16, true, (145153/1000000)⟩, ⟨467, true, (26311/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 65, 66, 0, 6, 47, 86], ⟨17, true, (155153/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 66, 67, 1, 86, 28], ⟨67, false, (5867/25000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 67, 68, 2, 46, 60], ⟨278, false, (7037/12500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [15, 68, 69, 3, 70, 58], ⟨178, false, (371259/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [16, 69, 70, 4, 17, 27], ⟨179, true, (26449/200000)⟩⟩, ⟨.polynomial 0, [8, 92, 86], ⟨25, true, (96447/250000)⟩⟩, ⟨.polynomial 101, [24, 8, 81], ⟨36, false, (162267/500000)⟩⟩, ⟨.polynomial 102, [44, 94, 23], ⟨45, true, (19409/50000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (19409/50000)⟩, ⟨36, false, (162267/500000)⟩, ⟨25, true, (96447/250000)⟩, ⟨179, true, (26449/200000)⟩, ⟨178, false, (371259/1000000)⟩, ⟨278, false, (7037/12500)⟩, ⟨67, false, (5867/25000)⟩, ⟨17, true, (155153/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 64, [96, 93, 27], ⟨48, true, (330607/1000000)⟩⟩, ⟨.polynomial 65, [96, 11, 77], ⟨56, true, (331811/1000000)⟩⟩, ⟨.polynomial 1, [72, 0, 95], ⟨568, false, (44809/100000)⟩⟩, ⟨.polynomial 117, [98, 12, 46], ⟨58, true, (732591/1000000)⟩⟩, ⟨.polynomial 66, [18, 97, 79], ⟨18, true, (331153/1000000)⟩⟩, ⟨.polynomial 103, [14, 42, 78], ⟨89, true, (732947/1000000)⟩⟩, ⟨.polynomial 68, [25, 96, 55], ⟨235, true, (201447/500000)⟩⟩, ⟨.polynomial 69, [26, 95, 90], ⟨237, true, (12711/40000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (12711/40000)⟩, ⟨235, true, (201447/500000)⟩, ⟨89, true, (732947/1000000)⟩, ⟨18, true, (331153/1000000)⟩, ⟨58, true, (732591/1000000)⟩, ⟨568, false, (44809/100000)⟩, ⟨56, true, (331811/1000000)⟩, ⟨48, true, (330607/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 70, [27, 54, 90], ⟨239, true, (80427/200000)⟩⟩, ⟨.polynomial 72, [100, 97, 24], ⟨247, true, (63511/200000)⟩⟩, ⟨.polynomial 73, [15, 98, 18], ⟨268, false, (40491/125000)⟩⟩, ⟨.polynomial 75, [95, 94, 39], ⟨137, true, (15917/50000)⟩⟩, ⟨.polynomial 76, [96, 29, 87], ⟨138, true, (30997/100000)⟩⟩, ⟨.polynomial 77, [29, 94, 86], ⟨389, true, (24021/62500)⟩⟩, ⟨.polynomial 118, [29, 52, 88], ⟨469, true, (169043/500000)⟩⟩, ⟨.polynomial 79, [59, 91, 43], ⟨156, true, (340303/1000000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (340303/1000000)⟩, ⟨469, true, (169043/500000)⟩, ⟨389, true, (24021/62500)⟩, ⟨138, true, (30997/100000)⟩, ⟨137, true, (15917/50000)⟩, ⟨268, false, (40491/125000)⟩, ⟨247, true, (63511/200000)⟩, ⟨239, true, (80427/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 104, [56, 19, 89], ⟨189, true, (101213/250000)⟩⟩, ⟨.polynomial 80, [25, 91, 90], ⟨689, true, (5188/15625)⟩⟩, ⟨.polynomial 6, [117, 14, 20, 66, 89], ⟨28, true, (70083/500000)⟩⟩, ⟨.polynomial 11, [60, 6, 105, 104, 49], ⟨358, true, (41241/250000)⟩⟩, ⟨.polynomial 124, [117, 96, 115, 69, 38], ⟨357, true, (188657/1000000)⟩⟩, ⟨.polynomial 119, [21, 97, 116, 34, 39], ⟨457, true, (128437/1000000)⟩⟩, ⟨.polynomial 87, [20, 4, 115, 54, 19], ⟨69, true, (38881/125000)⟩⟩, ⟨.polynomial 87, [21, 5, 116, 55, 58], ⟨568, true, (310269/1000000)⟩⟩]
def state48 : List Endpoint := [⟨568, true, (310269/1000000)⟩, ⟨69, true, (38881/125000)⟩, ⟨457, true, (128437/1000000)⟩, ⟨357, true, (188657/1000000)⟩, ⟨358, true, (41241/250000)⟩, ⟨28, true, (70083/500000)⟩, ⟨689, true, (5188/15625)⟩, ⟨189, true, (101213/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨568, true, (310269/1000000)⟩, ⟨69, true, (38881/125000)⟩, ⟨457, true, (128437/1000000)⟩, ⟨357, true, (188657/1000000)⟩, ⟨358, true, (41241/250000)⟩, ⟨28, true, (70083/500000)⟩, ⟨689, true, (5188/15625)⟩, ⟨189, true, (101213/250000)⟩, ⟨156, true, (340303/1000000)⟩, ⟨469, true, (169043/500000)⟩, ⟨389, true, (24021/62500)⟩, ⟨137, true, (15917/50000)⟩, ⟨268, false, (40491/125000)⟩, ⟨247, true, (63511/200000)⟩, ⟨239, true, (80427/200000)⟩, ⟨237, true, (12711/40000)⟩, ⟨235, true, (201447/500000)⟩, ⟨89, true, (732947/1000000)⟩, ⟨18, true, (331153/1000000)⟩, ⟨58, true, (732591/1000000)⟩, ⟨568, false, (44809/100000)⟩, ⟨56, true, (331811/1000000)⟩, ⟨48, true, (330607/1000000)⟩, ⟨45, true, (19409/50000)⟩, ⟨36, false, (162267/500000)⟩, ⟨25, true, (96447/250000)⟩, ⟨178, false, (371259/1000000)⟩, ⟨278, false, (7037/12500)⟩, ⟨67, false, (5867/25000)⟩, ⟨17, true, (155153/1000000)⟩, ⟨678, true, (9127/62500)⟩, ⟨78, true, (198497/500000)⟩, ⟨67, true, (145811/1000000)⟩, ⟨26, true, (3109/25000)⟩, ⟨456, true, (51389/250000)⟩, ⟨16, true, (145153/1000000)⟩, ⟨467, true, (26311/200000)⟩, ⟨368, true, (12397/100000)⟩, ⟨56, false, (214959/500000)⟩, ⟨689, false, (429781/1000000)⟩, ⟨169, true, (26217/125000)⟩, ⟨678, false, (236443/1000000)⟩, ⟨478, true, (38643/250000)⟩, ⟨37, false, (112669/200000)⟩, ⟨468, true, (144607/1000000)⟩, ⟨167, true, (6617/50000)⟩, ⟨569, true, (7851/25000)⟩, ⟨78, false, (134237/250000)⟩, ⟨69, false, (224607/500000)⟩, ⟨79, true, (242953/1000000)⟩, ⟨479, true, (113531/1000000)⟩, ⟨268, true, (25941/200000)⟩, ⟨578, true, (242597/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 44, 45, 46, 47, 50, 51, 52, 56, 58, 59, 61, 62, 63, 67, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 108, [79, 6, 51, 65, 41], ⟨269, true, (90807/500000)⟩⟩, ⟨.polynomial 88, [87, 66, 50, 68, 29], ⟨579, true, (33283/250000)⟩⟩, ⟨.polynomial 19, [7, 12, 19, 85, 59], ⟨38, true, (140853/1000000)⟩⟩, ⟨.polynomial 109, [2, 67, 81, 68, 42], ⟨279, true, (189473/1000000)⟩⟩, ⟨.polynomial 121, [44, 68, 11, 69, 43], ⟨179, true, (13299/100000)⟩⟩, ⟨.polynomial 90, [88, 6, 15, 38, 19, 89, 62], ⟨36, true, (131719/1000000)⟩⟩, ⟨.polynomial 91, [85, 23, 71, 11, 2, 90, 53], ⟨269, true, (184041/1000000)⟩⟩, ⟨.polynomial 92, [74, 4, 81, 26, 10, 91, 54], ⟨356, true, (183957/1000000)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (183957/1000000)⟩, ⟨269, true, (184041/1000000)⟩, ⟨36, true, (131719/1000000)⟩, ⟨179, true, (13299/100000)⟩, ⟨279, true, (189473/1000000)⟩, ⟨38, true, (140853/1000000)⟩, ⟨579, true, (33283/250000)⟩, ⟨269, true, (90807/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 122, [91, 17, 18, 90, 22, 52, 65], ⟨346, true, (18083/125000)⟩⟩, ⟨.polynomial 32, [27, 59, 26, 78, 94, 51, 63], ⟨47, true, (174109/1000000)⟩⟩, ⟨.polynomial 110, [28, 8, 17, 96, 95, 62, 70], ⟨157, true, (59743/500000)⟩⟩, ⟨.polynomial 33, [95, 9, 17, 97, 28, 78, 59], ⟨578, true, (124021/500000)⟩⟩, ⟨.polynomial 111, [102, 20, 28, 47, 37, 87, 74], ⟨126, true, (146197/1000000)⟩⟩, ⟨.polynomial 96, [84, 24, 17, 82, 90, 2, 39], ⟨345, true, (75499/500000)⟩⟩, ⟨.polynomial 96, [85, 25, 18, 83, 91, 3, 67], ⟨178, true, (229/1250)⟩⟩, ⟨.polynomial 112, [105, 15, 31, 99, 40, 52, 77], ⟨268, true, (132439/1000000)⟩⟩]
def state50 : List Endpoint := [⟨268, true, (132439/1000000)⟩, ⟨178, true, (229/1250)⟩, ⟨345, true, (75499/500000)⟩, ⟨126, true, (146197/1000000)⟩, ⟨578, true, (124021/500000)⟩, ⟨157, true, (59743/500000)⟩, ⟨47, true, (174109/1000000)⟩, ⟨346, true, (18083/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 113, [39, 80, 87, 65, 38, 14, 77], ⟨479, true, (3677/31250)⟩⟩, ⟨.polynomial 38, [38, 81, 101, 15, 36, 82, 37], ⟨79, true, (49709/200000)⟩⟩, ⟨.polynomial 41, [8, 104, 20], ⟨45, true, (197773/500000)⟩⟩, ⟨.polynomial 125, [57, 20, 65], ⟨59, true, (19517/100000)⟩⟩, ⟨.polynomial 97, [104, 80, 26], ⟨69, false, (447869/1000000)⟩⟩, ⟨.polynomial 98, [3, 81, 85], ⟨78, false, (132839/250000)⟩⟩, ⟨.polynomial 98, [53, 4, 86], ⟨89, true, (738539/1000000)⟩⟩, ⟨.polynomial 53, [25, 92, 12], ⟨145, true, (340923/1000000)⟩⟩]
def state51 : List Endpoint := [⟨145, true, (340923/1000000)⟩, ⟨89, true, (738539/1000000)⟩, ⟨78, false, (132839/250000)⟩, ⟨69, false, (447869/1000000)⟩, ⟨59, true, (19517/100000)⟩, ⟨45, true, (197773/500000)⟩, ⟨79, true, (49709/200000)⟩, ⟨479, true, (3677/31250)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [60, 7, 89], ⟨469, true, (342219/1000000)⟩⟩, ⟨.polynomial 55, [14, 92, 70], ⟨156, true, (172413/500000)⟩⟩, ⟨.polynomial 99, [93, 24, 91], ⟨569, true, (79783/250000)⟩⟩, ⟨.polynomial 123, [27, 0, 66], ⟨589, true, (9981/50000)⟩⟩, ⟨.polynomial 56, [13, 23, 92], ⟨189, true, (40919/100000)⟩⟩, ⟨.polynomial 62, [5], ⟨134, false, (659077/1000000)⟩⟩, ⟨.polynomial 63, [16], ⟨135, false, (424501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [94, 22, 118, 25, 60, 42, 100], ⟨167, true, (133303/1000000)⟩⟩]
def state52 : List Endpoint := [⟨167, true, (133303/1000000)⟩, ⟨135, false, (424501/500000)⟩, ⟨134, false, (659077/1000000)⟩, ⟨189, true, (40919/100000)⟩, ⟨589, true, (9981/50000)⟩, ⟨569, true, (79783/250000)⟩, ⟨156, true, (172413/500000)⟩, ⟨469, true, (342219/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨167, true, (133303/1000000)⟩, ⟨135, false, (424501/500000)⟩, ⟨134, false, (659077/1000000)⟩, ⟨189, true, (40919/100000)⟩, ⟨589, true, (9981/50000)⟩, ⟨569, true, (79783/250000)⟩, ⟨156, true, (172413/500000)⟩, ⟨469, true, (342219/1000000)⟩, ⟨89, true, (738539/1000000)⟩, ⟨78, false, (132839/250000)⟩, ⟨69, false, (447869/1000000)⟩, ⟨59, true, (19517/100000)⟩, ⟨45, true, (197773/500000)⟩, ⟨79, true, (49709/200000)⟩, ⟨479, true, (3677/31250)⟩, ⟨268, true, (132439/1000000)⟩, ⟨178, true, (229/1250)⟩, ⟨345, true, (75499/500000)⟩, ⟨126, true, (146197/1000000)⟩, ⟨578, true, (124021/500000)⟩, ⟨157, true, (59743/500000)⟩, ⟨47, true, (174109/1000000)⟩, ⟨356, true, (183957/1000000)⟩, ⟨269, true, (184041/1000000)⟩, ⟨36, true, (131719/1000000)⟩, ⟨179, true, (13299/100000)⟩, ⟨279, true, (189473/1000000)⟩, ⟨38, true, (140853/1000000)⟩, ⟨568, true, (310269/1000000)⟩, ⟨69, true, (38881/125000)⟩, ⟨689, true, (5188/15625)⟩, ⟨389, true, (24021/62500)⟩, ⟨137, true, (15917/50000)⟩, ⟨268, false, (40491/125000)⟩, ⟨247, true, (63511/200000)⟩, ⟨237, true, (12711/40000)⟩, ⟨18, true, (331153/1000000)⟩, ⟨568, false, (44809/100000)⟩, ⟨56, true, (331811/1000000)⟩, ⟨48, true, (330607/1000000)⟩, ⟨36, false, (162267/500000)⟩, ⟨25, true, (96447/250000)⟩, ⟨278, false, (7037/12500)⟩, ⟨17, true, (155153/1000000)⟩, ⟨678, true, (9127/62500)⟩, ⟨67, true, (145811/1000000)⟩, ⟨456, true, (51389/250000)⟩, ⟨56, false, (214959/500000)⟩, ⟨478, true, (38643/250000)⟩, ⟨37, false, (112669/200000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 38, 42, 43, 44, 45, 47, 50, 52, 53, 54, 56, 57, 59, 61, 62, 64, 66, 70, 74, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [49, 71, 45, 24, 39, 74, 48], ⟨468, true, (146621/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [48, 65, 46, 84, 60, 41], ⟨37, false, (139803/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [49, 66, 47, 85, 87, 24], ⟨357, true, (189919/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [50, 67, 48, 86, 15, 49], ⟨457, true, (13003/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [51, 68, 49, 87, 43, 72, 3], ⟨478, true, (77999/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [52, 69, 50, 88, 86, 42], ⟨678, false, (234111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 34, 87, 44, 88, 71, 9], ⟨169, true, (213191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [65, 35, 88, 45, 64, 11], ⟨689, false, (426823/1000000)⟩⟩]
def state53 : List Endpoint := [⟨689, false, (426823/1000000)⟩, ⟨169, true, (213191/1000000)⟩, ⟨678, false, (234111/1000000)⟩, ⟨478, true, (77999/500000)⟩, ⟨457, true, (13003/100000)⟩, ⟨357, true, (189919/1000000)⟩, ⟨37, false, (139803/250000)⟩, ⟨468, true, (146621/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 52, 89, 53, 95, 43, 88], ⟨236, true, (6617/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 39, 38, 90, 67, 20], ⟨56, false, (106769/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 40, 39, 91, 22, 78, 77], ⟨456, true, (208081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 18, 34, 90, 91, 85, 42], ⟨368, true, (7767/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 26, 38, 46, 92, 86, 43], ⟨378, true, (199781/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [68, 76, 28, 31, 47, 79, 8], ⟨467, true, (66181/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [56, 58, 29, 90, 100, 57, 50], ⟨16, true, (36741/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [16, 21, 87, 37, 102, 56, 101], ⟨26, true, (7817/62500)⟩⟩]
def state54 : List Endpoint := [⟨26, true, (7817/62500)⟩, ⟨16, true, (36741/250000)⟩, ⟨467, true, (66181/500000)⟩, ⟨378, true, (199781/1000000)⟩, ⟨368, true, (7767/62500)⟩, ⟨456, true, (208081/1000000)⟩, ⟨56, false, (106769/250000)⟩, ⟨236, true, (6617/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 36, 48, 13, 103, 57, 102], ⟨27, true, (202783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [70, 37, 83, 13, 101, 55, 2], ⟨67, true, (29367/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 43, 32, 84, 57, 54, 26], ⟨78, true, (400701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 44, 33, 85, 18, 82, 49], ⟨678, true, (36789/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 81, 82, 0, 5, 56, 102], ⟨17, true, (156649/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 82, 83, 1, 102, 31], ⟨67, false, (116217/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 83, 84, 2, 55, 76], ⟨278, false, (279711/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [15, 84, 85, 3, 86, 74], ⟨178, false, (7381/20000)⟩⟩]
def state55 : List Endpoint := [⟨178, false, (7381/20000)⟩, ⟨278, false, (279711/500000)⟩, ⟨67, false, (116217/500000)⟩, ⟨17, true, (156649/1000000)⟩, ⟨678, true, (36789/250000)⟩, ⟨78, true, (400701/1000000)⟩, ⟨67, true, (29367/200000)⟩, ⟨27, true, (202783/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨178, false, (7381/20000)⟩, ⟨278, false, (279711/500000)⟩, ⟨67, false, (116217/500000)⟩, ⟨17, true, (156649/1000000)⟩, ⟨678, true, (36789/250000)⟩, ⟨78, true, (400701/1000000)⟩, ⟨67, true, (29367/200000)⟩, ⟨27, true, (202783/1000000)⟩, ⟨26, true, (7817/62500)⟩, ⟨16, true, (36741/250000)⟩, ⟨467, true, (66181/500000)⟩, ⟨378, true, (199781/1000000)⟩, ⟨368, true, (7767/62500)⟩, ⟨456, true, (208081/1000000)⟩, ⟨56, false, (106769/250000)⟩, ⟨236, true, (6617/50000)⟩, ⟨689, false, (426823/1000000)⟩, ⟨169, true, (213191/1000000)⟩, ⟨678, false, (234111/1000000)⟩, ⟨478, true, (77999/500000)⟩, ⟨457, true, (13003/100000)⟩, ⟨37, false, (139803/250000)⟩, ⟨468, true, (146621/1000000)⟩, ⟨167, true, (133303/1000000)⟩, ⟨134, false, (659077/1000000)⟩, ⟨189, true, (40919/100000)⟩, ⟨569, true, (79783/250000)⟩, ⟨78, false, (132839/250000)⟩, ⟨69, false, (447869/1000000)⟩, ⟨79, true, (49709/200000)⟩, ⟨479, true, (3677/31250)⟩, ⟨268, true, (132439/1000000)⟩, ⟨178, true, (229/1250)⟩, ⟨345, true, (75499/500000)⟩, ⟨578, true, (124021/500000)⟩, ⟨157, true, (59743/500000)⟩, ⟨47, true, (174109/1000000)⟩, ⟨356, true, (183957/1000000)⟩, ⟨269, true, (184041/1000000)⟩, ⟨38, true, (140853/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 33, 34, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 51, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [16, 51, 52, 4, 17, 25], ⟨179, true, (135609/1000000)⟩⟩, ⟨.polynomial 0, [8, 74, 68], ⟨25, true, (388783/1000000)⟩⟩, ⟨.polynomial 101, [23, 8, 63], ⟨36, false, (319377/1000000)⟩⟩, ⟨.polynomial 102, [39, 76, 23], ⟨45, true, (397139/1000000)⟩⟩, ⟨.polynomial 64, [78, 75, 26], ⟨48, true, (332621/1000000)⟩⟩, ⟨.polynomial 65, [78, 11, 59], ⟨56, true, (66567/200000)⟩⟩, ⟨.polynomial 1, [54, 0, 77], ⟨568, false, (223533/500000)⟩⟩, ⟨.polynomial 117, [80, 12, 41], ⟨58, true, (741743/1000000)⟩⟩]
def state56 : List Endpoint := [⟨58, true, (741743/1000000)⟩, ⟨568, false, (223533/500000)⟩, ⟨56, true, (66567/200000)⟩, ⟨48, true, (332621/1000000)⟩, ⟨45, true, (397139/1000000)⟩, ⟨36, false, (319377/1000000)⟩, ⟨25, true, (388783/1000000)⟩, ⟨179, true, (135609/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 66, [17, 79, 61], ⟨18, true, (83241/250000)⟩⟩, ⟨.polynomial 103, [14, 38, 60], ⟨89, true, (371123/500000)⟩⟩, ⟨.polynomial 68, [25, 78, 47], ⟨235, true, (409297/1000000)⟩⟩, ⟨.polynomial 69, [26, 77, 72], ⟨237, true, (15917/50000)⟩⟩, ⟨.polynomial 70, [27, 50, 72], ⟨239, true, (409381/1000000)⟩⟩, ⟨.polynomial 72, [82, 79, 23], ⟨247, true, (159181/500000)⟩⟩, ⟨.polynomial 73, [15, 80, 18], ⟨268, false, (159633/500000)⟩⟩, ⟨.polynomial 75, [77, 76, 38], ⟨137, true, (319303/1000000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (319303/1000000)⟩, ⟨268, false, (159633/500000)⟩, ⟨247, true, (159181/500000)⟩, ⟨239, true, (409381/1000000)⟩, ⟨237, true, (15917/50000)⟩, ⟨235, true, (409297/1000000)⟩, ⟨89, true, (371123/500000)⟩, ⟨18, true, (83241/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 76, [78, 28, 69], ⟨138, true, (4848/15625)⟩⟩, ⟨.polynomial 77, [28, 76, 68], ⟨389, true, (385781/1000000)⟩⟩, ⟨.polynomial 118, [28, 48, 70], ⟨469, true, (171513/500000)⟩⟩, ⟨.polynomial 79, [54, 73, 42], ⟨156, true, (345789/1000000)⟩⟩, ⟨.polynomial 104, [52, 19, 71], ⟨189, true, (411809/1000000)⟩⟩, ⟨.polynomial 80, [25, 73, 72], ⟨689, true, (83289/250000)⟩⟩, ⟨.polynomial 6, [99, 14, 20, 61, 71], ⟨28, true, (14357/100000)⟩⟩, ⟨.polynomial 11, [56, 6, 87, 86, 47], ⟨358, true, (42253/250000)⟩⟩]
def state58 : List Endpoint := [⟨358, true, (42253/250000)⟩, ⟨28, true, (14357/100000)⟩, ⟨689, true, (83289/250000)⟩, ⟨189, true, (411809/1000000)⟩, ⟨156, true, (345789/1000000)⟩, ⟨469, true, (171513/500000)⟩, ⟨389, true, (385781/1000000)⟩, ⟨138, true, (4848/15625)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 124, [99, 78, 97, 61, 38], ⟨357, true, (191183/1000000)⟩⟩, ⟨.polynomial 119, [21, 79, 98, 38, 39], ⟨457, true, (8237/62500)⟩⟩, ⟨.polynomial 87, [20, 4, 97, 52, 19], ⟨69, true, (314417/1000000)⟩⟩, ⟨.polynomial 87, [21, 5, 98, 53, 55], ⟨568, true, (313853/1000000)⟩⟩, ⟨.polynomial 108, [94, 6, 59, 80, 46], ⟨269, true, (46239/250000)⟩⟩, ⟨.polynomial 88, [102, 81, 58, 83, 31], ⟨579, true, (8541/62500)⟩⟩, ⟨.polynomial 19, [7, 12, 20, 100, 74], ⟨38, true, (359/2500)⟩⟩, ⟨.polynomial 109, [2, 82, 96, 83, 47], ⟨279, true, (95757/500000)⟩⟩]
def state59 : List Endpoint := [⟨279, true, (95757/500000)⟩, ⟨38, true, (359/2500)⟩, ⟨579, true, (8541/62500)⟩, ⟨269, true, (46239/250000)⟩, ⟨568, true, (313853/1000000)⟩, ⟨69, true, (314417/1000000)⟩, ⟨457, true, (8237/62500)⟩, ⟨357, true, (191183/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 121, [49, 83, 11, 84, 48], ⟨179, true, (6809/50000)⟩⟩, ⟨.polynomial 90, [103, 6, 15, 41, 20, 104, 77], ⟨36, true, (133383/1000000)⟩⟩, ⟨.polynomial 91, [100, 24, 86, 11, 2, 105, 61], ⟨269, true, (94279/500000)⟩⟩, ⟨.polynomial 92, [89, 4, 96, 27, 10, 106, 62], ⟨356, true, (188417/1000000)⟩⟩, ⟨.polynomial 122, [106, 17, 18, 105, 23, 58, 80], ⟨346, true, (14751/100000)⟩⟩, ⟨.polynomial 32, [28, 67, 27, 93, 109, 56, 78], ⟨47, true, (177847/1000000)⟩⟩, ⟨.polynomial 110, [29, 8, 17, 111, 110, 72, 85], ⟨157, true, (30607/250000)⟩⟩, ⟨.polynomial 33, [110, 9, 17, 112, 29, 93, 67], ⟨578, true, (251683/1000000)⟩⟩]
def state60 : List Endpoint := [⟨578, true, (251683/1000000)⟩, ⟨157, true, (30607/250000)⟩, ⟨47, true, (177847/1000000)⟩, ⟨346, true, (14751/100000)⟩, ⟨356, true, (188417/1000000)⟩, ⟨269, true, (94279/500000)⟩, ⟨36, true, (133383/1000000)⟩, ⟨179, true, (6809/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨578, true, (251683/1000000)⟩, ⟨157, true, (30607/250000)⟩, ⟨47, true, (177847/1000000)⟩, ⟨346, true, (14751/100000)⟩, ⟨356, true, (188417/1000000)⟩, ⟨269, true, (94279/500000)⟩, ⟨36, true, (133383/1000000)⟩, ⟨179, true, (6809/50000)⟩, ⟨279, true, (95757/500000)⟩, ⟨38, true, (359/2500)⟩, ⟨579, true, (8541/62500)⟩, ⟨568, true, (313853/1000000)⟩, ⟨69, true, (314417/1000000)⟩, ⟨457, true, (8237/62500)⟩, ⟨358, true, (42253/250000)⟩, ⟨689, true, (83289/250000)⟩, ⟨156, true, (345789/1000000)⟩, ⟨389, true, (385781/1000000)⟩, ⟨137, true, (319303/1000000)⟩, ⟨268, false, (159633/500000)⟩, ⟨247, true, (159181/500000)⟩, ⟨237, true, (15917/50000)⟩, ⟨235, true, (409297/1000000)⟩, ⟨18, true, (83241/250000)⟩, ⟨58, true, (741743/1000000)⟩, ⟨568, false, (223533/500000)⟩, ⟨56, true, (66567/200000)⟩, ⟨48, true, (332621/1000000)⟩, ⟨45, true, (397139/1000000)⟩, ⟨36, false, (319377/1000000)⟩, ⟨25, true, (388783/1000000)⟩, ⟨178, false, (7381/20000)⟩, ⟨278, false, (279711/500000)⟩, ⟨17, true, (156649/1000000)⟩, ⟨678, true, (36789/250000)⟩, ⟨78, true, (400701/1000000)⟩, ⟨67, true, (29367/200000)⟩, ⟨16, true, (36741/250000)⟩, ⟨467, true, (66181/500000)⟩, ⟨368, true, (7767/62500)⟩, ⟨456, true, (208081/1000000)⟩, ⟨56, false, (106769/250000)⟩, ⟨689, false, (426823/1000000)⟩, ⟨478, true, (77999/500000)⟩, ⟨37, false, (139803/250000)⟩, ⟨167, true, (133303/1000000)⟩, ⟨569, true, (79783/250000)⟩, ⟨79, true, (49709/200000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 20, 22, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 44, 45, 46, 49, 50, 52, 53, 54, 56, 59, 61, 63, 66, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 111, [85, 16, 22, 37, 30, 70, 57], ⟨126, true, (2981/20000)⟩⟩, ⟨.polynomial 96, [67, 19, 15, 65, 73, 2, 32], ⟨345, true, (76953/500000)⟩⟩, ⟨.polynomial 96, [68, 20, 16, 66, 74, 3, 50], ⟨178, true, (185617/1000000)⟩⟩, ⟨.polynomial 112, [88, 14, 25, 82, 33, 42, 60], ⟨268, true, (33521/250000)⟩⟩, ⟨.polynomial 113, [32, 63, 70, 51, 31, 14, 60], ⟨479, true, (24173/200000)⟩⟩, ⟨.polynomial 38, [31, 64, 84, 15, 29, 65, 30], ⟨79, true, (62991/250000)⟩⟩, ⟨.polynomial 41, [8, 87, 19], ⟨45, true, (402639/1000000)⟩⟩, ⟨.polynomial 125, [48, 19, 53], ⟨59, true, (206473/1000000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (206473/1000000)⟩, ⟨45, true, (402639/1000000)⟩, ⟨79, true, (62991/250000)⟩, ⟨479, true, (24173/200000)⟩, ⟨268, true, (33521/250000)⟩, ⟨178, true, (185617/1000000)⟩, ⟨345, true, (76953/500000)⟩, ⟨126, true, (2981/20000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 97, [87, 63, 23], ⟨69, false, (89349/200000)⟩⟩, ⟨.polynomial 98, [3, 64, 68], ⟨78, false, (527937/1000000)⟩⟩, ⟨.polynomial 98, [45, 4, 69], ⟨89, true, (149133/200000)⟩⟩, ⟨.polynomial 53, [24, 75, 12], ⟨145, true, (17361/50000)⟩⟩, ⟨.polynomial 54, [50, 7, 72], ⟨469, true, (346227/1000000)⟩⟩, ⟨.polynomial 55, [14, 75, 58], ⟨156, true, (348731/1000000)⟩⟩, ⟨.polynomial 99, [76, 24, 74], ⟨569, true, (10083/31250)⟩⟩, ⟨.polynomial 123, [26, 0, 57], ⟨589, true, (104843/500000)⟩⟩]
def state62 : List Endpoint := [⟨589, true, (104843/500000)⟩, ⟨569, true, (10083/31250)⟩, ⟨156, true, (348731/1000000)⟩, ⟨469, true, (346227/1000000)⟩, ⟨145, true, (17361/50000)⟩, ⟨89, true, (149133/200000)⟩, ⟨78, false, (527937/1000000)⟩, ⟨69, false, (89349/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 56, [13, 23, 75], ⟨189, true, (414797/1000000)⟩⟩, ⟨.polynomial 62, [5], ⟨134, false, (32639/50000)⟩⟩, ⟨.polynomial 63, [16], ⟨135, false, (423047/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [77, 22, 101, 25, 52, 37, 83], ⟨167, true, (133959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [64, 89, 56, 26, 47, 92, 63], ⟨468, true, (36969/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [62, 83, 57, 102, 78, 50], ⟨37, false, (22243/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [63, 84, 58, 103, 105, 26], ⟨357, true, (96077/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [64, 85, 59, 104, 16, 63], ⟨457, true, (13299/100000)⟩⟩]
def state63 : List Endpoint := [⟨457, true, (13299/100000)⟩, ⟨357, true, (96077/500000)⟩, ⟨37, false, (22243/40000)⟩, ⟨468, true, (36969/250000)⟩, ⟨167, true, (133959/1000000)⟩, ⟨135, false, (423047/500000)⟩, ⟨134, false, (32639/50000)⟩, ⟨189, true, (414797/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 86, 60, 105, 51, 90, 3], ⟨478, true, (157129/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [81, 36, 104, 51, 105, 88, 8], ⟨169, true, (2157/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [82, 37, 105, 52, 81, 10], ⟨689, false, (212363/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 61, 106, 63, 112, 48, 105], ⟨236, true, (26539/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [83, 43, 40, 107, 84, 20], ⟨56, false, (106187/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [84, 44, 41, 108, 22, 95, 94], ⟨456, true, (105589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [84, 17, 35, 107, 108, 102, 47], ⟨368, true, (124427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [85, 26, 39, 51, 109, 103, 48], ⟨378, true, (200583/1000000)⟩⟩]
def state64 : List Endpoint := [⟨378, true, (200583/1000000)⟩, ⟨368, true, (124427/1000000)⟩, ⟨456, true, (105589/500000)⟩, ⟨56, false, (106187/250000)⟩, ⟨236, true, (26539/200000)⟩, ⟨689, false, (212363/500000)⟩, ⟨169, true, (2157/10000)⟩, ⟨478, true, (157129/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨378, true, (200583/1000000)⟩, ⟨368, true, (124427/1000000)⟩, ⟨456, true, (105589/500000)⟩, ⟨56, false, (106187/250000)⟩, ⟨236, true, (26539/200000)⟩, ⟨689, false, (212363/500000)⟩, ⟨169, true, (2157/10000)⟩, ⟨478, true, (157129/1000000)⟩, ⟨457, true, (13299/100000)⟩, ⟨357, true, (96077/500000)⟩, ⟨37, false, (22243/40000)⟩, ⟨468, true, (36969/250000)⟩, ⟨167, true, (133959/1000000)⟩, ⟨135, false, (423047/500000)⟩, ⟨134, false, (32639/50000)⟩, ⟨189, true, (414797/1000000)⟩, ⟨569, true, (10083/31250)⟩, ⟨156, true, (348731/1000000)⟩, ⟨89, true, (149133/200000)⟩, ⟨78, false, (527937/1000000)⟩, ⟨69, false, (89349/200000)⟩, ⟨79, true, (62991/250000)⟩, ⟨479, true, (24173/200000)⟩, ⟨268, true, (33521/250000)⟩, ⟨178, true, (185617/1000000)⟩, ⟨345, true, (76953/500000)⟩, ⟨126, true, (2981/20000)⟩, ⟨578, true, (251683/1000000)⟩, ⟨157, true, (30607/250000)⟩, ⟨47, true, (177847/1000000)⟩, ⟨356, true, (188417/1000000)⟩, ⟨269, true, (94279/500000)⟩, ⟨179, true, (6809/50000)⟩, ⟨38, true, (359/2500)⟩, ⟨689, true, (83289/250000)⟩, ⟨137, true, (319303/1000000)⟩, ⟨268, false, (159633/500000)⟩, ⟨247, true, (159181/500000)⟩, ⟨18, true, (83241/250000)⟩, ⟨56, true, (66567/200000)⟩, ⟨48, true, (332621/1000000)⟩, ⟨25, true, (388783/1000000)⟩, ⟨278, false, (279711/500000)⟩, ⟨17, true, (156649/1000000)⟩, ⟨678, true, (36789/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 41, 47, 50, 51, 52, 55, 58, 59, 62, 64, 65, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [50, 58, 23, 26, 37, 61, 7], ⟨467, true, (26583/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [43, 45, 24, 72, 82, 44, 39], ⟨16, true, (148147/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 19, 69, 32, 84, 43, 83], ⟨26, true, (125511/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 31, 38, 12, 85, 44, 84], ⟨27, true, (12789/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 32, 65, 12, 83, 43, 2], ⟨67, true, (73797/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 37, 27, 66, 45, 43, 23], ⟨78, true, (403549/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 38, 28, 67, 17, 64, 40], ⟨678, true, (147979/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 63, 64, 0, 5, 45, 84], ⟨17, true, (78809/500000)⟩⟩]
def state65 : List Endpoint := [⟨17, true, (78809/500000)⟩, ⟨678, true, (147979/1000000)⟩, ⟨78, true, (403549/1000000)⟩, ⟨67, true, (73797/500000)⟩, ⟨27, true, (12789/62500)⟩, ⟨26, true, (125511/1000000)⟩, ⟨16, true, (148147/1000000)⟩, ⟨467, true, (26583/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 64, 65, 1, 84, 28], ⟨67, false, (230739/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 65, 66, 2, 45, 58], ⟨278, false, (278443/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 66, 67, 3, 41, 80], ⟨279, true, (193249/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 67, 68, 4, 69, 57], ⟨178, false, (183733/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 68, 69, 5, 18, 27], ⟨179, true, (17257/125000)⟩⟩, ⟨.polynomial 0, [9, 91, 85], ⟨25, true, (12207/31250)⟩⟩, ⟨.polynomial 101, [24, 9, 80], ⟨36, false, (315481/1000000)⟩⟩, ⟨.polynomial 102, [44, 93, 23], ⟨45, true, (403837/1000000)⟩⟩]
def state66 : List Endpoint := [⟨45, true, (403837/1000000)⟩, ⟨36, false, (315481/1000000)⟩, ⟨25, true, (12207/31250)⟩, ⟨179, true, (17257/125000)⟩, ⟨178, false, (183733/500000)⟩, ⟨279, true, (193249/1000000)⟩, ⟨278, false, (278443/500000)⟩, ⟨67, false, (230739/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [95, 92, 27], ⟨48, true, (83469/250000)⟩⟩, ⟨.polynomial 65, [95, 12, 76], ⟨56, true, (166797/500000)⟩⟩, ⟨.polynomial 1, [71, 0, 94], ⟨568, false, (446307/1000000)⟩⟩, ⟨.polynomial 117, [97, 13, 46], ⟨58, true, (93529/125000)⟩⟩, ⟨.polynomial 66, [18, 96, 78], ⟨18, true, (334147/1000000)⟩⟩, ⟨.polynomial 103, [15, 42, 77], ⟨89, true, (748513/1000000)⟩⟩, ⟨.polynomial 68, [26, 95, 52], ⟨235, true, (12941/31250)⟩⟩, ⟨.polynomial 69, [27, 94, 89], ⟨237, true, (63739/200000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (63739/200000)⟩, ⟨235, true, (12941/31250)⟩, ⟨89, true, (748513/1000000)⟩, ⟨18, true, (334147/1000000)⟩, ⟨58, true, (93529/125000)⟩, ⟨568, false, (446307/1000000)⟩, ⟨56, true, (166797/500000)⟩, ⟨48, true, (83469/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 70, [28, 55, 89], ⟨239, true, (414253/1000000)⟩⟩, ⟨.polynomial 72, [99, 96, 24], ⟨247, true, (63783/200000)⟩⟩, ⟨.polynomial 73, [16, 97, 19], ⟨268, false, (315907/1000000)⟩⟩, ⟨.polynomial 75, [94, 93, 39], ⟨137, true, (319959/1000000)⟩⟩, ⟨.polynomial 76, [95, 29, 86], ⟨138, true, (310427/1000000)⟩⟩, ⟨.polynomial 77, [29, 93, 85], ⟨389, true, (386583/1000000)⟩⟩, ⟨.polynomial 118, [29, 52, 87], ⟨469, true, (17339/50000)⟩⟩, ⟨.polynomial 79, [59, 90, 43], ⟨156, true, (349387/1000000)⟩⟩]
def state68 : List Endpoint := [⟨156, true, (349387/1000000)⟩, ⟨469, true, (17339/50000)⟩, ⟨389, true, (386583/1000000)⟩, ⟨138, true, (310427/1000000)⟩, ⟨137, true, (319959/1000000)⟩, ⟨268, false, (315907/1000000)⟩, ⟨247, true, (63783/200000)⟩, ⟨239, true, (414253/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 104, [56, 19, 88], ⟨189, true, (416673/1000000)⟩⟩, ⟨.polynomial 80, [26, 90, 89], ⟨689, true, (333979/1000000)⟩⟩, ⟨.polynomial 6, [116, 14, 20, 67, 88], ⟨28, true, (18227/125000)⟩⟩, ⟨.polynomial 11, [60, 6, 104, 103, 49], ⟨358, true, (172061/1000000)⟩⟩, ⟨.polynomial 124, [116, 95, 114, 66, 39], ⟨357, true, (24151/125000)⟩⟩, ⟨.polynomial 119, [21, 96, 115, 39, 40], ⟨457, true, (134659/1000000)⟩⟩, ⟨.polynomial 87, [20, 4, 114, 54, 19], ⟨69, true, (316867/1000000)⟩⟩, ⟨.polynomial 87, [21, 5, 115, 55, 59], ⟨568, true, (316557/1000000)⟩⟩]
def state69 : List Endpoint := [⟨568, true, (316557/1000000)⟩, ⟨69, true, (316867/1000000)⟩, ⟨457, true, (134659/1000000)⟩, ⟨357, true, (24151/125000)⟩, ⟨358, true, (172061/1000000)⟩, ⟨28, true, (18227/125000)⟩, ⟨689, true, (333979/1000000)⟩, ⟨189, true, (416673/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨568, true, (316557/1000000)⟩, ⟨69, true, (316867/1000000)⟩, ⟨457, true, (134659/1000000)⟩, ⟨357, true, (24151/125000)⟩, ⟨358, true, (172061/1000000)⟩, ⟨28, true, (18227/125000)⟩, ⟨689, true, (333979/1000000)⟩, ⟨189, true, (416673/1000000)⟩, ⟨156, true, (349387/1000000)⟩, ⟨469, true, (17339/50000)⟩, ⟨389, true, (386583/1000000)⟩, ⟨137, true, (319959/1000000)⟩, ⟨268, false, (315907/1000000)⟩, ⟨247, true, (63783/200000)⟩, ⟨239, true, (414253/1000000)⟩, ⟨237, true, (63739/200000)⟩, ⟨235, true, (12941/31250)⟩, ⟨89, true, (748513/1000000)⟩, ⟨18, true, (334147/1000000)⟩, ⟨58, true, (93529/125000)⟩, ⟨568, false, (446307/1000000)⟩, ⟨56, true, (166797/500000)⟩, ⟨48, true, (83469/250000)⟩, ⟨45, true, (403837/1000000)⟩, ⟨36, false, (315481/1000000)⟩, ⟨25, true, (12207/31250)⟩, ⟨178, false, (183733/500000)⟩, ⟨279, true, (193249/1000000)⟩, ⟨278, false, (278443/500000)⟩, ⟨67, false, (230739/1000000)⟩, ⟨17, true, (78809/500000)⟩, ⟨678, true, (147979/1000000)⟩, ⟨78, true, (403549/1000000)⟩, ⟨67, true, (73797/500000)⟩, ⟨26, true, (125511/1000000)⟩, ⟨16, true, (148147/1000000)⟩, ⟨467, true, (26583/200000)⟩, ⟨368, true, (124427/1000000)⟩, ⟨456, true, (105589/500000)⟩, ⟨56, false, (106187/250000)⟩, ⟨689, false, (212363/500000)⟩, ⟨169, true, (2157/10000)⟩, ⟨478, true, (157129/1000000)⟩, ⟨37, false, (22243/40000)⟩, ⟨468, true, (36969/250000)⟩, ⟨167, true, (133959/1000000)⟩, ⟨569, true, (10083/31250)⟩, ⟨78, false, (527937/1000000)⟩, ⟨69, false, (89349/200000)⟩, ⟨79, true, (62991/250000)⟩, ⟨479, true, (24173/200000)⟩, ⟨578, true, (251683/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 50, 51, 52, 56, 59, 60, 61, 62, 67, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 88, [85, 64, 49, 66, 29], ⟨579, true, (69519/500000)⟩⟩, ⟨.polynomial 19, [6, 11, 18, 83, 57], ⟨38, true, (2272/15625)⟩⟩, ⟨.polynomial 121, [43, 65, 9, 66, 42], ⟨179, true, (138467/1000000)⟩⟩, ⟨.polynomial 90, [85, 4, 13, 37, 17, 86, 59], ⟨36, true, (134481/1000000)⟩⟩, ⟨.polynomial 91, [82, 21, 68, 9, 31, 87, 51], ⟨269, true, (5987/31250)⟩⟩, ⟨.polynomial 92, [71, 3, 78, 24, 8, 88, 52], ⟨356, true, (5983/31250)⟩⟩, ⟨.polynomial 122, [88, 15, 16, 87, 20, 50, 62], ⟨346, true, (9339/62500)⟩⟩, ⟨.polynomial 32, [25, 57, 24, 75, 91, 49, 60], ⟨47, true, (45149/250000)⟩⟩]
def state70 : List Endpoint := [⟨47, true, (45149/250000)⟩, ⟨346, true, (9339/62500)⟩, ⟨356, true, (5983/31250)⟩, ⟨269, true, (5987/31250)⟩, ⟨36, true, (134481/1000000)⟩, ⟨179, true, (138467/1000000)⟩, ⟨38, true, (2272/15625)⟩, ⟨579, true, (69519/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 110, [26, 7, 15, 93, 92, 59, 67], ⟨157, true, (124431/1000000)⟩⟩, ⟨.polynomial 33, [92, 8, 15, 94, 26, 75, 57], ⟨578, true, (15893/62500)⟩⟩, ⟨.polynomial 111, [99, 18, 26, 45, 35, 84, 71], ⟨126, true, (151027/1000000)⟩⟩, ⟨.polynomial 96, [81, 22, 15, 79, 87, 2, 37], ⟨345, true, (78007/500000)⟩⟩, ⟨.polynomial 96, [82, 23, 16, 80, 88, 3, 64], ⟨178, true, (23419/125000)⟩⟩, ⟨.polynomial 112, [102, 13, 29, 96, 38, 50, 74], ⟨268, true, (135231/1000000)⟩⟩, ⟨.polynomial 113, [37, 77, 84, 63, 36, 13, 74], ⟨479, true, (2461/20000)⟩⟩, ⟨.polynomial 38, [36, 78, 98, 14, 34, 79, 35], ⟨79, true, (254399/1000000)⟩⟩]
def state71 : List Endpoint := [⟨79, true, (254399/1000000)⟩, ⟨479, true, (2461/20000)⟩, ⟨268, true, (135231/1000000)⟩, ⟨178, true, (23419/125000)⟩, ⟨345, true, (78007/500000)⟩, ⟨126, true, (151027/1000000)⟩, ⟨578, true, (15893/62500)⟩, ⟨157, true, (124431/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 41, [8, 101, 18], ⟨45, true, (81651/200000)⟩⟩, ⟨.polynomial 125, [56, 18, 63], ⟨59, true, (8591/40000)⟩⟩, ⟨.polynomial 97, [101, 77, 24], ⟨69, false, (222961/500000)⟩⟩, ⟨.polynomial 98, [3, 78, 82], ⟨78, false, (262751/500000)⟩⟩, ⟨.polynomial 98, [52, 4, 83], ⟨89, true, (187737/250000)⟩⟩, ⟨.polynomial 53, [23, 89, 12], ⟨145, true, (35209/100000)⟩⟩, ⟨.polynomial 54, [58, 7, 86], ⟨469, true, (69793/200000)⟩⟩, ⟨.polynomial 55, [14, 89, 68], ⟨156, true, (35139/100000)⟩⟩]
def state72 : List Endpoint := [⟨156, true, (35139/100000)⟩, ⟨469, true, (69793/200000)⟩, ⟨145, true, (35209/100000)⟩, ⟨89, true, (187737/250000)⟩, ⟨78, false, (262751/500000)⟩, ⟨69, false, (222961/500000)⟩, ⟨59, true, (8591/40000)⟩, ⟨45, true, (81651/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 99, [90, 23, 88], ⟨569, true, (162519/500000)⟩⟩, ⟨.polynomial 123, [25, 0, 65], ⟨589, true, (216869/1000000)⟩⟩, ⟨.polynomial 56, [13, 23, 89], ⟨189, true, (418819/1000000)⟩⟩, ⟨.polynomial 62, [5], ⟨134, false, (64791/100000)⟩⟩, ⟨.polynomial 63, [16], ⟨135, false, (421993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [91, 22, 115, 25, 59, 40, 97], ⟨167, true, (84/625)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [73, 103, 63, 26, 52, 106, 72], ⟨468, true, (148793/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [70, 97, 64, 116, 92, 55], ⟨37, false, (110709/200000)⟩⟩]
def state73 : List Endpoint := [⟨37, false, (110709/200000)⟩, ⟨468, true, (148793/1000000)⟩, ⟨167, true, (84/625)⟩, ⟨135, false, (421993/500000)⟩, ⟨134, false, (64791/100000)⟩, ⟨189, true, (418819/1000000)⟩, ⟨589, true, (216869/1000000)⟩, ⟨569, true, (162519/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨37, false, (110709/200000)⟩, ⟨468, true, (148793/1000000)⟩, ⟨167, true, (84/625)⟩, ⟨135, false, (421993/500000)⟩, ⟨134, false, (64791/100000)⟩, ⟨189, true, (418819/1000000)⟩, ⟨589, true, (216869/1000000)⟩, ⟨569, true, (162519/500000)⟩, ⟨156, true, (35139/100000)⟩, ⟨469, true, (69793/200000)⟩, ⟨89, true, (187737/250000)⟩, ⟨78, false, (262751/500000)⟩, ⟨69, false, (222961/500000)⟩, ⟨59, true, (8591/40000)⟩, ⟨45, true, (81651/200000)⟩, ⟨79, true, (254399/1000000)⟩, ⟨479, true, (2461/20000)⟩, ⟨268, true, (135231/1000000)⟩, ⟨178, true, (23419/125000)⟩, ⟨345, true, (78007/500000)⟩, ⟨126, true, (151027/1000000)⟩, ⟨578, true, (15893/62500)⟩, ⟨157, true, (124431/1000000)⟩, ⟨47, true, (45149/250000)⟩, ⟨356, true, (5983/31250)⟩, ⟨269, true, (5987/31250)⟩, ⟨179, true, (138467/1000000)⟩, ⟨38, true, (2272/15625)⟩, ⟨568, true, (316557/1000000)⟩, ⟨69, true, (316867/1000000)⟩, ⟨689, true, (333979/1000000)⟩, ⟨389, true, (386583/1000000)⟩, ⟨137, true, (319959/1000000)⟩, ⟨268, false, (315907/1000000)⟩, ⟨247, true, (63783/200000)⟩, ⟨237, true, (63739/200000)⟩, ⟨18, true, (334147/1000000)⟩, ⟨56, true, (166797/500000)⟩, ⟨48, true, (83469/250000)⟩, ⟨25, true, (12207/31250)⟩, ⟨279, true, (193249/1000000)⟩, ⟨278, false, (278443/500000)⟩, ⟨17, true, (78809/500000)⟩, ⟨678, true, (147979/1000000)⟩, ⟨67, true, (73797/500000)⟩, ⟨456, true, (105589/500000)⟩, ⟨56, false, (106187/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 38, 42, 43, 44, 45, 47, 50, 53, 54, 57, 59, 60, 62, 63, 65, 70, 71, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [46, 61, 44, 80, 82, 24], ⟨357, true, (193873/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [47, 62, 45, 81, 15, 46], ⟨457, true, (67813/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 63, 46, 82, 40, 67, 3], ⟨478, true, (39489/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [58, 31, 81, 40, 82, 65, 8], ⟨169, true, (217517/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [59, 32, 82, 41, 58, 10], ⟨689, false, (211601/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [16, 48, 83, 49, 89, 40, 82], ⟨236, true, (66471/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [60, 36, 35, 84, 61, 19], ⟨56, false, (1322/3125)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [61, 37, 36, 85, 21, 72, 71], ⟨456, true, (213619/1000000)⟩⟩]
def state74 : List Endpoint := [⟨456, true, (213619/1000000)⟩, ⟨56, false, (1322/3125)⟩, ⟨236, true, (66471/500000)⟩, ⟨689, false, (211601/500000)⟩, ⟨169, true, (217517/1000000)⟩, ⟨478, true, (39489/250000)⟩, ⟨457, true, (67813/500000)⟩, ⟨357, true, (193873/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [61, 17, 33, 84, 85, 79, 39], ⟨368, true, (124513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [62, 25, 49, 43, 86, 80, 40], ⟨378, true, (40213/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [62, 70, 27, 30, 44, 73, 7], ⟨467, true, (2083/15625)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [52, 54, 28, 84, 94, 53, 47], ⟨16, true, (148963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 20, 81, 36, 96, 51, 95], ⟨26, true, (25159/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 35, 45, 12, 97, 52, 96], ⟨27, true, (20583/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 36, 77, 12, 95, 51, 2], ⟨67, true, (37049/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 41, 31, 78, 53, 51, 25], ⟨78, true, (10137/25000)⟩⟩]
def state75 : List Endpoint := [⟨78, true, (10137/25000)⟩, ⟨67, true, (37049/250000)⟩, ⟨27, true, (20583/100000)⟩, ⟨26, true, (25159/200000)⟩, ⟨16, true, (148963/1000000)⟩, ⟨467, true, (2083/15625)⟩, ⟨378, true, (40213/200000)⟩, ⟨368, true, (124513/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 42, 32, 79, 17, 76, 46], ⟨678, true, (74293/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 75, 76, 0, 5, 53, 96], ⟨17, true, (15829/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 76, 77, 1, 96, 30], ⟨67, false, (459/2000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 77, 78, 2, 52, 70], ⟨278, false, (555033/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 78, 79, 3, 45, 92], ⟨279, true, (194609/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 79, 80, 4, 81, 69], ⟨178, false, (11447/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 80, 81, 5, 18, 27], ⟨179, true, (34959/250000)⟩⟩, ⟨.polynomial 0, [9, 103, 97], ⟨25, true, (39183/100000)⟩⟩]
def state76 : List Endpoint := [⟨25, true, (39183/100000)⟩, ⟨179, true, (34959/250000)⟩, ⟨178, false, (11447/31250)⟩, ⟨279, true, (194609/1000000)⟩, ⟨278, false, (555033/1000000)⟩, ⟨67, false, (459/2000)⟩, ⟨17, true, (15829/100000)⟩, ⟨678, true, (74293/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨25, true, (39183/100000)⟩, ⟨179, true, (34959/250000)⟩, ⟨178, false, (11447/31250)⟩, ⟨279, true, (194609/1000000)⟩, ⟨278, false, (555033/1000000)⟩, ⟨67, false, (459/2000)⟩, ⟨17, true, (15829/100000)⟩, ⟨678, true, (74293/500000)⟩, ⟨78, true, (10137/25000)⟩, ⟨67, true, (37049/250000)⟩, ⟨26, true, (25159/200000)⟩, ⟨16, true, (148963/1000000)⟩, ⟨467, true, (2083/15625)⟩, ⟨378, true, (40213/200000)⟩, ⟨368, true, (124513/1000000)⟩, ⟨456, true, (213619/1000000)⟩, ⟨56, false, (1322/3125)⟩, ⟨236, true, (66471/500000)⟩, ⟨689, false, (211601/500000)⟩, ⟨169, true, (217517/1000000)⟩, ⟨478, true, (39489/250000)⟩, ⟨457, true, (67813/500000)⟩, ⟨37, false, (110709/200000)⟩, ⟨468, true, (148793/1000000)⟩, ⟨167, true, (84/625)⟩, ⟨134, false, (64791/100000)⟩, ⟨569, true, (162519/500000)⟩, ⟨78, false, (262751/500000)⟩, ⟨69, false, (222961/500000)⟩, ⟨79, true, (254399/1000000)⟩, ⟨479, true, (2461/20000)⟩, ⟨178, true, (23419/125000)⟩, ⟨345, true, (78007/500000)⟩, ⟨578, true, (15893/62500)⟩, ⟨157, true, (124431/1000000)⟩, ⟨47, true, (45149/250000)⟩, ⟨356, true, (5983/31250)⟩, ⟨269, true, (5987/31250)⟩, ⟨38, true, (2272/15625)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 31, 35, 36, 39, 40, 42, 43, 45, 46, 47, 48, 49, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 101, [22, 9, 60], ⟨36, false, (312349/1000000)⟩⟩, ⟨.polynomial 102, [36, 73, 22], ⟨45, true, (204611/500000)⟩⟩, ⟨.polynomial 64, [75, 72, 25], ⟨48, true, (334793/1000000)⟩⟩, ⟨.polynomial 65, [75, 12, 56], ⟨56, true, (83549/250000)⟩⟩, ⟨.polynomial 1, [51, 0, 74], ⟨568, false, (89141/200000)⟩⟩, ⟨.polynomial 117, [77, 13, 38], ⟨58, true, (11762/15625)⟩⟩, ⟨.polynomial 66, [17, 76, 58], ⟨18, true, (334963/1000000)⟩⟩, ⟨.polynomial 103, [15, 36, 57], ⟨89, true, (752879/1000000)⟩⟩]
def state77 : List Endpoint := [⟨89, true, (752879/1000000)⟩, ⟨18, true, (334963/1000000)⟩, ⟨58, true, (11762/15625)⟩, ⟨568, false, (89141/200000)⟩, ⟨56, true, (83549/250000)⟩, ⟨48, true, (334793/1000000)⟩, ⟨45, true, (204611/500000)⟩, ⟨36, false, (312349/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 68, [25, 75, 44], ⟨235, true, (208699/500000)⟩⟩, ⟨.polynomial 69, [26, 74, 69], ⟨237, true, (159471/500000)⟩⟩, ⟨.polynomial 70, [27, 47, 69], ⟨239, true, (208763/500000)⟩⟩, ⟨.polynomial 72, [79, 76, 23], ⟨247, true, (19957/62500)⟩⟩, ⟨.polynomial 73, [16, 77, 19], ⟨268, false, (313447/1000000)⟩⟩, ⟨.polynomial 75, [74, 73, 37], ⟨137, true, (801/2500)⟩⟩, ⟨.polynomial 76, [75, 28, 66], ⟨138, true, (310513/1000000)⟩⟩, ⟨.polynomial 77, [28, 73, 65], ⟨389, true, (77413/200000)⟩⟩]
def state78 : List Endpoint := [⟨389, true, (77413/200000)⟩, ⟨138, true, (310513/1000000)⟩, ⟨137, true, (801/2500)⟩, ⟨268, false, (313447/1000000)⟩, ⟨247, true, (19957/62500)⟩, ⟨239, true, (208763/500000)⟩, ⟨237, true, (159471/500000)⟩, ⟨235, true, (208699/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 118, [28, 46, 67], ⟨469, true, (174681/500000)⟩⟩, ⟨.polynomial 79, [51, 70, 41], ⟨156, true, (351831/1000000)⟩⟩, ⟨.polynomial 104, [49, 19, 68], ⟨189, true, (105047/250000)⟩⟩, ⟨.polynomial 80, [26, 70, 69], ⟨689, true, (167293/500000)⟩⟩, ⟨.polynomial 6, [96, 14, 20, 58, 68], ⟨28, true, (2302/15625)⟩⟩, ⟨.polynomial 11, [53, 6, 84, 83, 46], ⟨358, true, (34877/200000)⟩⟩, ⟨.polynomial 124, [96, 75, 94, 58, 38], ⟨357, true, (6083/31250)⟩⟩, ⟨.polynomial 119, [21, 76, 95, 38, 39], ⟨457, true, (136923/1000000)⟩⟩]
def state79 : List Endpoint := [⟨457, true, (136923/1000000)⟩, ⟨357, true, (6083/31250)⟩, ⟨358, true, (34877/200000)⟩, ⟨28, true, (2302/15625)⟩, ⟨689, true, (167293/500000)⟩, ⟨189, true, (105047/250000)⟩, ⟨156, true, (351831/1000000)⟩, ⟨469, true, (174681/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 87, [20, 4, 94, 50, 19], ⟨69, true, (318699/1000000)⟩⟩, ⟨.polynomial 87, [21, 5, 95, 51, 53], ⟨568, true, (19909/62500)⟩⟩, ⟨.polynomial 88, [98, 77, 55, 79, 31], ⟨579, true, (17597/125000)⟩⟩, ⟨.polynomial 19, [6, 11, 19, 96, 70], ⟨38, true, (146633/1000000)⟩⟩, ⟨.polynomial 121, [47, 78, 9, 79, 46], ⟨179, true, (140137/1000000)⟩⟩, ⟨.polynomial 90, [98, 4, 13, 39, 18, 99, 72], ⟨36, true, (67613/500000)⟩⟩, ⟨.polynomial 91, [95, 22, 81, 9, 33, 100, 57], ⟨269, true, (193753/1000000)⟩⟩, ⟨.polynomial 92, [84, 3, 91, 25, 8, 101, 58], ⟨356, true, (193619/1000000)⟩⟩]
def state80 : List Endpoint := [⟨356, true, (193619/1000000)⟩, ⟨269, true, (193753/1000000)⟩, ⟨36, true, (67613/500000)⟩, ⟨179, true, (140137/1000000)⟩, ⟨38, true, (146633/1000000)⟩, ⟨579, true, (17597/125000)⟩, ⟨568, true, (19909/62500)⟩, ⟨69, true, (318699/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 122, [101, 15, 16, 100, 21, 55, 75], ⟨346, true, (150753/1000000)⟩⟩, ⟨.polynomial 32, [26, 63, 25, 88, 104, 53, 73], ⟨47, true, (182499/1000000)⟩⟩, ⟨.polynomial 110, [27, 7, 15, 106, 105, 67, 80], ⟨157, true, (3147/25000)⟩⟩, ⟨.polynomial 33, [105, 8, 15, 107, 27, 88, 63], ⟨578, true, (256157/1000000)⟩⟩, ⟨.polynomial 111, [112, 18, 27, 47, 36, 97, 84], ⟨126, true, (7619/50000)⟩⟩, ⟨.polynomial 96, [94, 23, 15, 92, 100, 2, 39], ⟨345, true, (157579/1000000)⟩⟩, ⟨.polynomial 96, [95, 24, 16, 93, 101, 3, 77], ⟨178, true, (188633/1000000)⟩⟩, ⟨.polynomial 112, [115, 13, 30, 109, 39, 53, 87], ⟨268, true, (136013/1000000)⟩⟩]
def state81 : List Endpoint := [⟨268, true, (136013/1000000)⟩, ⟨178, true, (188633/1000000)⟩, ⟨345, true, (157579/1000000)⟩, ⟨126, true, (7619/50000)⟩, ⟨578, true, (256157/1000000)⟩, ⟨157, true, (3147/25000)⟩, ⟨47, true, (182499/1000000)⟩, ⟨346, true, (150753/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨268, true, (136013/1000000)⟩, ⟨178, true, (188633/1000000)⟩, ⟨345, true, (157579/1000000)⟩, ⟨126, true, (7619/50000)⟩, ⟨578, true, (256157/1000000)⟩, ⟨157, true, (3147/25000)⟩, ⟨47, true, (182499/1000000)⟩, ⟨346, true, (150753/1000000)⟩, ⟨356, true, (193619/1000000)⟩, ⟨269, true, (193753/1000000)⟩, ⟨36, true, (67613/500000)⟩, ⟨179, true, (140137/1000000)⟩, ⟨38, true, (146633/1000000)⟩, ⟨579, true, (17597/125000)⟩, ⟨568, true, (19909/62500)⟩, ⟨69, true, (318699/1000000)⟩, ⟨457, true, (136923/1000000)⟩, ⟨689, true, (167293/500000)⟩, ⟨389, true, (77413/200000)⟩, ⟨137, true, (801/2500)⟩, ⟨268, false, (313447/1000000)⟩, ⟨247, true, (19957/62500)⟩, ⟨237, true, (159471/500000)⟩, ⟨18, true, (334963/1000000)⟩, ⟨58, true, (11762/15625)⟩, ⟨568, false, (89141/200000)⟩, ⟨56, true, (83549/250000)⟩, ⟨48, true, (334793/1000000)⟩, ⟨45, true, (204611/500000)⟩, ⟨36, false, (312349/1000000)⟩, ⟨25, true, (39183/100000)⟩, ⟨279, true, (194609/1000000)⟩, ⟨278, false, (555033/1000000)⟩, ⟨17, true, (15829/100000)⟩, ⟨678, true, (74293/500000)⟩, ⟨78, true, (10137/25000)⟩, ⟨67, true, (37049/250000)⟩, ⟨467, true, (2083/15625)⟩, ⟨456, true, (213619/1000000)⟩, ⟨56, false, (1322/3125)⟩, ⟨689, false, (211601/500000)⟩, ⟨478, true, (39489/250000)⟩, ⟨37, false, (110709/200000)⟩, ⟨167, true, (84/625)⟩, ⟨569, true, (162519/500000)⟩, ⟨79, true, (254399/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨128, false, (382267465243/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 24, 26, 27, 28, 30, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 46, 47, 48, 49, 52, 55, 56, 58, 60, 62, 64, 66, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 113, [28, 57, 64, 45, 27, 13, 54], ⟨479, true, (15587/125000)⟩⟩, ⟨.polynomial 38, [27, 58, 78, 14, 25, 59, 26], ⟨79, true, (128089/500000)⟩⟩, ⟨.polynomial 41, [8, 81, 18], ⟨45, true, (206211/500000)⟩⟩, ⟨.polynomial 125, [42, 18, 47], ⟨59, true, (220697/1000000)⟩⟩, ⟨.polynomial 97, [81, 57, 21], ⟨69, false, (89063/200000)⟩⟩, ⟨.polynomial 98, [3, 58, 62], ⟨78, false, (523723/1000000)⟩⟩, ⟨.polynomial 98, [41, 4, 63], ⟨89, true, (377329/500000)⟩⟩, ⟨.polynomial 53, [23, 69, 12], ⟨145, true, (355803/1000000)⟩⟩]
def state82 : List Endpoint := [⟨145, true, (355803/1000000)⟩, ⟨89, true, (377329/500000)⟩, ⟨78, false, (523723/1000000)⟩, ⟨69, false, (89063/200000)⟩, ⟨59, true, (220697/1000000)⟩, ⟨45, true, (206211/500000)⟩, ⟨79, true, (128089/500000)⟩, ⟨479, true, (15587/125000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 54, [45, 7, 66], ⟨469, true, (10969/31250)⟩⟩, ⟨.polynomial 55, [14, 69, 52], ⟨156, true, (1104/3125)⟩⟩, ⟨.polynomial 99, [70, 23, 68], ⟨569, true, (40847/125000)⟩⟩, ⟨.polynomial 123, [25, 0, 51], ⟨589, true, (111059/500000)⟩⟩, ⟨.polynomial 56, [13, 23, 69], ⟨189, true, (42177/100000)⟩⟩, ⟨.polynomial 62, [5], ⟨134, false, (644197/1000000)⟩⟩, ⟨.polynomial 63, [16], ⟨135, false, (842421/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [71, 22, 95, 25, 48, 34, 77], ⟨167, true, (134707/1000000)⟩⟩]
def state83 : List Endpoint := [⟨167, true, (134707/1000000)⟩, ⟨135, false, (842421/1000000)⟩, ⟨134, false, (644197/1000000)⟩, ⟨189, true, (42177/100000)⟩, ⟨589, true, (111059/500000)⟩, ⟨569, true, (40847/125000)⟩, ⟨156, true, (1104/3125)⟩, ⟨469, true, (10969/31250)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 83, 52, 26, 43, 86, 57], ⟨468, true, (149491/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [56, 77, 53, 96, 72, 46], ⟨37, false, (137903/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [57, 78, 54, 97, 99, 26], ⟨357, true, (195131/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [58, 79, 55, 98, 16, 57], ⟨457, true, (137627/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 80, 56, 99, 47, 84, 3], ⟨478, true, (158573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 35, 98, 47, 99, 82, 8], ⟨169, true, (218871/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [76, 36, 99, 48, 75, 10], ⟨689, false, (422041/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 57, 100, 59, 106, 45, 99], ⟨236, true, (133121/1000000)⟩⟩]
def state84 : List Endpoint := [⟨236, true, (133121/1000000)⟩, ⟨689, false, (422041/1000000)⟩, ⟨169, true, (218871/1000000)⟩, ⟨478, true, (158573/1000000)⟩, ⟨457, true, (137627/1000000)⟩, ⟨357, true, (195131/1000000)⟩, ⟨37, false, (137903/250000)⟩, ⟨468, true, (149491/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [77, 41, 39, 101, 78, 20], ⟨56, false, (210901/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [78, 42, 40, 102, 22, 89, 88], ⟨456, true, (43087/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 17, 35, 101, 102, 96, 44], ⟨368, true, (24913/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 26, 58, 48, 103, 97, 45], ⟨378, true, (201377/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [79, 87, 28, 31, 49, 90, 7], ⟨467, true, (66799/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [61, 63, 29, 101, 111, 62, 52], ⟨16, true, (74771/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [15, 20, 98, 38, 113, 60, 112], ⟨26, true, (125989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 36, 50, 12, 114, 61, 113], ⟨27, true, (103327/500000)⟩⟩]
def state85 : List Endpoint := [⟨27, true, (103327/500000)⟩, ⟨26, true, (125989/1000000)⟩, ⟨16, true, (74771/500000)⟩, ⟨467, true, (66799/500000)⟩, ⟨378, true, (201377/1000000)⟩, ⟨368, true, (24913/200000)⟩, ⟨456, true, (43087/200000)⟩, ⟨56, false, (210901/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨27, true, (103327/500000)⟩, ⟨26, true, (125989/1000000)⟩, ⟨16, true, (74771/500000)⟩, ⟨467, true, (66799/500000)⟩, ⟨378, true, (201377/1000000)⟩, ⟨368, true, (24913/200000)⟩, ⟨456, true, (43087/200000)⟩, ⟨56, false, (210901/500000)⟩, ⟨236, true, (133121/1000000)⟩, ⟨689, false, (422041/1000000)⟩, ⟨169, true, (218871/1000000)⟩, ⟨478, true, (158573/1000000)⟩, ⟨457, true, (137627/1000000)⟩, ⟨37, false, (137903/250000)⟩, ⟨468, true, (149491/1000000)⟩, ⟨167, true, (134707/1000000)⟩, ⟨134, false, (644197/1000000)⟩, ⟨189, true, (42177/100000)⟩, ⟨569, true, (40847/125000)⟩, ⟨89, true, (377329/500000)⟩, ⟨78, false, (523723/1000000)⟩, ⟨69, false, (89063/200000)⟩, ⟨79, true, (128089/500000)⟩, ⟨479, true, (15587/125000)⟩, ⟨178, true, (188633/1000000)⟩, ⟨345, true, (157579/1000000)⟩, ⟨578, true, (256157/1000000)⟩, ⟨157, true, (3147/25000)⟩, ⟨47, true, (182499/1000000)⟩, ⟨356, true, (193619/1000000)⟩, ⟨269, true, (193753/1000000)⟩, ⟨179, true, (140137/1000000)⟩, ⟨38, true, (146633/1000000)⟩, ⟨689, true, (167293/500000)⟩, ⟨268, false, (313447/1000000)⟩, ⟨18, true, (334963/1000000)⟩, ⟨56, true, (83549/250000)⟩, ⟨48, true, (334793/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨289, false, (866399/1000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 25, 26, 27, 30, 31, 33, 34, 36, 37, 38, 40, 41, 43, 44, 49, 52, 55, 58, 59, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 27, 53, 12, 71, 36, 2], ⟨67, true, (37163/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [41, 32, 24, 54, 38, 36, 20], ⟨78, true, (203427/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [42, 33, 25, 55, 16, 52, 35], ⟨678, true, (74521/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 51, 52, 0, 5, 38, 72], ⟨17, true, (158777/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [13, 52, 53, 1, 72, 25], ⟨67, false, (45713/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [14, 53, 54, 2, 39, 47], ⟨278, false, (110727/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [15, 54, 55, 3, 36, 68], ⟨279, true, (195623/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 55, 56, 4, 57, 46], ⟨178, false, (182707/500000)⟩⟩]
def state86 : List Endpoint := [⟨178, false, (182707/500000)⟩, ⟨279, true, (195623/1000000)⟩, ⟨278, false, (110727/200000)⟩, ⟨67, false, (45713/200000)⟩, ⟨17, true, (158777/1000000)⟩, ⟨678, true, (74521/500000)⟩, ⟨78, true, (203427/500000)⟩, ⟨67, true, (37163/250000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 56, 57, 5, 18, 25], ⟨179, true, (14117/100000)⟩⟩, ⟨.polynomial 0, [9, 79, 73], ⟨25, true, (196327/500000)⟩⟩, ⟨.polynomial 102, [38, 80, 22], ⟨45, true, (206563/500000)⟩⟩, ⟨.polynomial 64, [82, 79, 25], ⟨48, true, (335491/1000000)⟩⟩, ⟨.polynomial 65, [82, 11, 63], ⟨56, true, (83663/250000)⟩⟩, ⟨.polynomial 1, [58, 0, 81], ⟨568, false, (445249/1000000)⟩⟩, ⟨.polynomial 117, [84, 12, 40], ⟨58, true, (756011/1000000)⟩⟩, ⟨.polynomial 66, [17, 83, 65], ⟨18, true, (167771/500000)⟩⟩]
def state87 : List Endpoint := [⟨18, true, (167771/500000)⟩, ⟨58, true, (756011/1000000)⟩, ⟨568, false, (445249/1000000)⟩, ⟨56, true, (83663/250000)⟩, ⟨48, true, (335491/1000000)⟩, ⟨45, true, (206563/500000)⟩, ⟨25, true, (196327/500000)⟩, ⟨179, true, (14117/100000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 103, [14, 38, 64], ⟨89, true, (11813/15625)⟩⟩, ⟨.polynomial 68, [25, 82, 46], ⟨235, true, (20987/50000)⟩⟩, ⟨.polynomial 70, [26, 48, 75], ⟨239, true, (209937/500000)⟩⟩, ⟨.polynomial 72, [85, 82, 22], ⟨247, true, (159799/500000)⟩⟩, ⟨.polynomial 75, [79, 78, 35], ⟨137, true, (320707/1000000)⟩⟩, ⟨.polynomial 76, [80, 26, 71], ⟨138, true, (62113/200000)⟩⟩, ⟨.polynomial 77, [26, 78, 70], ⟨389, true, (387377/1000000)⟩⟩, ⟨.polynomial 118, [26, 46, 72], ⟨469, true, (175647/500000)⟩⟩]
def state88 : List Endpoint := [⟨469, true, (175647/500000)⟩, ⟨389, true, (387377/1000000)⟩, ⟨138, true, (62113/200000)⟩, ⟨137, true, (320707/1000000)⟩, ⟨247, true, (159799/500000)⟩, ⟨239, true, (209937/500000)⟩, ⟨235, true, (20987/50000)⟩, ⟨89, true, (11813/15625)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 104, [48, 15, 72], ⟨189, true, (422803/1000000)⟩⟩, ⟨.polynomial 80, [22, 74, 73], ⟨689, true, (167521/500000)⟩⟩, ⟨.polynomial 6, [100, 11, 16, 58, 72], ⟨28, true, (1187/8000)⟩⟩, ⟨.polynomial 11, [52, 5, 88, 87, 43], ⟨358, true, (88079/500000)⟩⟩, ⟨.polynomial 124, [100, 79, 98, 57, 35], ⟨357, true, (24463/125000)⟩⟩, ⟨.polynomial 119, [18, 80, 99, 35, 36], ⟨457, true, (69293/500000)⟩⟩, ⟨.polynomial 87, [17, 4, 98, 48, 16], ⟨69, true, (160037/500000)⟩⟩, ⟨.polynomial 87, [18, 5, 99, 49, 52], ⟨568, true, (160013/500000)⟩⟩]
def state89 : List Endpoint := [⟨568, true, (160013/500000)⟩, ⟨69, true, (160037/500000)⟩, ⟨457, true, (69293/500000)⟩, ⟨357, true, (24463/125000)⟩, ⟨358, true, (88079/500000)⟩, ⟨28, true, (1187/8000)⟩, ⟨689, true, (167521/500000)⟩, ⟨189, true, (422803/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 88, [102, 81, 54, 83, 27], ⟨579, true, (5683/40000)⟩⟩, ⟨.polynomial 19, [6, 10, 16, 100, 75], ⟨38, true, (147493/1000000)⟩⟩, ⟨.polynomial 121, [44, 82, 9, 83, 43], ⟨179, true, (141397/1000000)⟩⟩, ⟨.polynomial 90, [102, 4, 12, 36, 16, 103, 77], ⟨36, true, (135757/1000000)⟩⟩, ⟨.polynomial 91, [99, 19, 85, 9, 29, 104, 56], ⟨269, true, (195337/1000000)⟩⟩, ⟨.polynomial 92, [88, 3, 95, 22, 8, 105, 57], ⟨356, true, (195191/1000000)⟩⟩, ⟨.polynomial 122, [105, 14, 15, 104, 19, 52, 80], ⟨346, true, (30347/200000)⟩⟩, ⟨.polynomial 32, [23, 62, 22, 92, 108, 50, 78], ⟨47, true, (183911/1000000)⟩⟩]
def state90 : List Endpoint := [⟨47, true, (183911/1000000)⟩, ⟨346, true, (30347/200000)⟩, ⟨356, true, (195191/1000000)⟩, ⟨269, true, (195337/1000000)⟩, ⟨36, true, (135757/1000000)⟩, ⟨179, true, (141397/1000000)⟩, ⟨38, true, (147493/1000000)⟩, ⟨579, true, (5683/40000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨47, true, (183911/1000000)⟩, ⟨346, true, (30347/200000)⟩, ⟨356, true, (195191/1000000)⟩, ⟨269, true, (195337/1000000)⟩, ⟨36, true, (135757/1000000)⟩, ⟨179, true, (141397/1000000)⟩, ⟨579, true, (5683/40000)⟩, ⟨568, true, (160013/500000)⟩, ⟨69, true, (160037/500000)⟩, ⟨457, true, (69293/500000)⟩, ⟨358, true, (88079/500000)⟩, ⟨689, true, (167521/500000)⟩, ⟨189, true, (422803/1000000)⟩, ⟨389, true, (387377/1000000)⟩, ⟨137, true, (320707/1000000)⟩, ⟨247, true, (159799/500000)⟩, ⟨235, true, (20987/50000)⟩, ⟨89, true, (11813/15625)⟩, ⟨18, true, (167771/500000)⟩, ⟨58, true, (756011/1000000)⟩, ⟨568, false, (445249/1000000)⟩, ⟨56, true, (83663/250000)⟩, ⟨48, true, (335491/1000000)⟩, ⟨45, true, (206563/500000)⟩, ⟨25, true, (196327/500000)⟩, ⟨178, false, (182707/500000)⟩, ⟨279, true, (195623/1000000)⟩, ⟨278, false, (110727/200000)⟩, ⟨17, true, (158777/1000000)⟩, ⟨678, true, (74521/500000)⟩, ⟨78, true, (203427/500000)⟩, ⟨67, true, (37163/250000)⟩, ⟨368, true, (24913/200000)⟩, ⟨456, true, (43087/200000)⟩, ⟨56, false, (210901/500000)⟩, ⟨689, false, (422041/1000000)⟩, ⟨478, true, (158573/1000000)⟩, ⟨37, false, (137903/250000)⟩, ⟨569, true, (40847/125000)⟩, ⟨69, false, (89063/200000)⟩, ⟨79, true, (128089/500000)⟩, ⟨578, true, (256157/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨249, false, (866399/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨35, false, (430951/500000)⟩, ⟨34, false, (185763419757/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 15, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 45, 46, 47, 49, 51, 53, 58, 61, 62, 66, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 110, [18, 6, 12, 67, 66, 41, 46], ⟨157, true, (2539/20000)⟩⟩, ⟨.polynomial 33, [66, 7, 12, 68, 18, 54, 40], ⟨578, true, (257531/1000000)⟩⟩, ⟨.polynomial 96, [59, 16, 12, 57, 62, 1, 27], ⟨345, true, (39691/250000)⟩⟩, ⟨.polynomial 96, [60, 17, 13, 58, 63, 2, 45], ⟨178, true, (18959/100000)⟩⟩, ⟨.polynomial 112, [75, 11, 20, 69, 28, 36, 52], ⟨268, true, (136569/1000000)⟩⟩, ⟨.polynomial 113, [28, 55, 62, 45, 27, 11, 52], ⟨479, true, (125913/1000000)⟩⟩, ⟨.polynomial 38, [27, 56, 71, 12, 25, 57, 26], ⟨79, true, (64371/250000)⟩⟩, ⟨.polynomial 41, [7, 74, 16], ⟨45, true, (415497/1000000)⟩⟩]
def state91 : List Endpoint := [⟨45, true, (415497/1000000)⟩, ⟨79, true, (64371/250000)⟩, ⟨479, true, (125913/1000000)⟩, ⟨268, true, (136569/1000000)⟩, ⟨178, true, (18959/100000)⟩, ⟨345, true, (39691/250000)⟩, ⟨578, true, (257531/1000000)⟩, ⟨157, true, (2539/20000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 125, [42, 16, 46], ⟨59, true, (28131/125000)⟩⟩, ⟨.polynomial 97, [74, 55, 20], ⟨69, false, (444859/1000000)⟩⟩, ⟨.polynomial 98, [40, 3, 60], ⟨89, true, (378669/500000)⟩⟩, ⟨.polynomial 99, [64, 17, 62], ⟨569, true, (13123/40000)⟩⟩, ⟨.polynomial 123, [19, 0, 47], ⟨589, true, (11303/50000)⟩⟩, ⟨.polynomial 56, [9, 18, 63], ⟨189, true, (423987/1000000)⟩⟩, ⟨.polynomial 63, [11], ⟨135, false, (210309/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [64, 16, 83, 19, 43, 29, 70], ⟨167, true, (134931/1000000)⟩⟩]
def state92 : List Endpoint := [⟨167, true, (134931/1000000)⟩, ⟨135, false, (210309/250000)⟩, ⟨189, true, (423987/1000000)⟩, ⟨589, true, (11303/50000)⟩, ⟨569, true, (13123/40000)⟩, ⟨89, true, (378669/500000)⟩, ⟨69, false, (444859/1000000)⟩, ⟨59, true, (28131/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [53, 75, 47, 20, 38, 76, 52], ⟨468, true, (150021/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 70, 48, 84, 86, 19], ⟨357, true, (196051/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [52, 71, 49, 85, 10, 51], ⟨457, true, (139109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [66, 26, 84, 40, 85, 73, 5], ⟨169, true, (219893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [67, 27, 85, 41, 66, 7], ⟨689, false, (84233/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [67, 32, 29, 86, 68, 12], ⟨56, false, (420883/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [68, 33, 30, 87, 14, 79, 78], ⟨456, true, (108391/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 17, 49, 38, 87, 83, 36], ⟨378, true, (20159/100000)⟩⟩]
def state93 : List Endpoint := [⟨378, true, (20159/100000)⟩, ⟨456, true, (108391/500000)⟩, ⟨56, false, (420883/1000000)⟩, ⟨689, false, (84233/200000)⟩, ⟨169, true, (219893/1000000)⟩, ⟨457, true, (139109/1000000)⟩, ⟨357, true, (196051/1000000)⟩, ⟨468, true, (150021/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨378, true, (20159/100000)⟩, ⟨456, true, (108391/500000)⟩, ⟨56, false, (420883/1000000)⟩, ⟨689, false, (84233/200000)⟩, ⟨169, true, (219893/1000000)⟩, ⟨457, true, (139109/1000000)⟩, ⟨357, true, (196051/1000000)⟩, ⟨468, true, (150021/1000000)⟩, ⟨167, true, (134931/1000000)⟩, ⟨135, false, (210309/250000)⟩, ⟨189, true, (423987/1000000)⟩, ⟨569, true, (13123/40000)⟩, ⟨89, true, (378669/500000)⟩, ⟨69, false, (444859/1000000)⟩, ⟨79, true, (64371/250000)⟩, ⟨479, true, (125913/1000000)⟩, ⟨268, true, (136569/1000000)⟩, ⟨178, true, (18959/100000)⟩, ⟨578, true, (257531/1000000)⟩, ⟨157, true, (2539/20000)⟩, ⟨47, true, (183911/1000000)⟩, ⟨356, true, (195191/1000000)⟩, ⟨269, true, (195337/1000000)⟩, ⟨179, true, (141397/1000000)⟩, ⟨689, true, (167521/500000)⟩, ⟨137, true, (320707/1000000)⟩, ⟨18, true, (167771/500000)⟩, ⟨56, true, (83663/250000)⟩, ⟨48, true, (335491/1000000)⟩, ⟨25, true, (196327/500000)⟩, ⟨278, false, (110727/200000)⟩, ⟨17, true, (158777/1000000)⟩, ⟨678, true, (74521/500000)⟩, ⟨149, false, (271078114623/500000000000)⟩, ⟨145, false, (271443833241/500000000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 35, 38, 42, 45, 46, 48, 51, 52, 53, 67, 68, 70, 71, 74, 75, 76, 77, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [30, 32, 16, 46, 54, 31, 26], ⟨16, true, (9373/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 20, 26, 7, 56, 30, 55], ⟨27, true, (103619/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 21, 43, 7, 54, 29, 1], ⟨67, true, (148993/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [36, 26, 18, 44, 31, 29, 15], ⟨78, true, (81573/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [37, 27, 19, 45, 11, 43, 28], ⟨678, true, (14939/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [8, 42, 43, 0, 54, 18], ⟨67, false, (11393/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,9, true⟩, [9, 43, 44, 1, 28, 51], ⟨279, true, (196379/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [10, 44, 45, 2, 11, 17], ⟨179, true, (142179/1000000)⟩⟩]
def state94 : List Endpoint := [⟨179, true, (142179/1000000)⟩, ⟨279, true, (196379/1000000)⟩, ⟨67, false, (11393/50000)⟩, ⟨678, true, (14939/100000)⟩, ⟨78, true, (81573/200000)⟩, ⟨67, true, (148993/1000000)⟩, ⟨27, true, (103619/500000)⟩, ⟨16, true, (9373/62500)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 0, [6, 59, 55], ⟨25, true, (196619/500000)⟩⟩, ⟨.polynomial 102, [29, 60, 14], ⟨45, true, (20801/50000)⟩⟩, ⟨.polynomial 64, [62, 59, 17], ⟨48, true, (336021/1000000)⟩⟩, ⟨.polynomial 65, [62, 8, 51], ⟨56, true, (334993/1000000)⟩⟩, ⟨.polynomial 1, [48, 0, 61], ⟨568, false, (111227/250000)⟩⟩, ⟨.polynomial 117, [64, 9, 31], ⟨58, true, (189599/250000)⟩⟩, ⟨.polynomial 66, [13, 63, 53], ⟨18, true, (10499/31250)⟩⟩, ⟨.polynomial 103, [11, 29, 52], ⟨89, true, (758349/1000000)⟩⟩]
def state95 : List Endpoint := [⟨89, true, (758349/1000000)⟩, ⟨18, true, (10499/31250)⟩, ⟨58, true, (189599/250000)⟩, ⟨568, false, (111227/250000)⟩, ⟨56, true, (334993/1000000)⟩, ⟨48, true, (336021/1000000)⟩, ⟨45, true, (20801/50000)⟩, ⟨25, true, (196619/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 77, [16, 59, 53], ⟨389, true, (38759/100000)⟩⟩, ⟨.polynomial 104, [34, 9, 54], ⟨189, true, (424769/1000000)⟩⟩, ⟨.polynomial 80, [13, 56, 55], ⟨689, true, (33539/100000)⟩⟩, ⟨.polynomial 124, [72, 59, 70, 40, 21], ⟨357, true, (196479/1000000)⟩⟩, ⟨.polynomial 119, [10, 60, 71, 21, 22], ⟨457, true, (69913/500000)⟩⟩, ⟨.polynomial 87, [9, 2, 70, 32, 8], ⟨69, true, (321109/1000000)⟩⟩, ⟨.polynomial 87, [10, 3, 71, 33, 35], ⟨568, true, (64229/200000)⟩⟩, ⟨.polynomial 88, [74, 61, 37, 63, 17], ⟨579, true, (17881/125000)⟩⟩]
def state96 : List Endpoint := [⟨579, true, (17881/125000)⟩, ⟨568, true, (64229/200000)⟩, ⟨69, true, (321109/1000000)⟩, ⟨457, true, (69913/500000)⟩, ⟨357, true, (196479/1000000)⟩, ⟨689, true, (33539/100000)⟩, ⟨189, true, (424769/1000000)⟩, ⟨389, true, (38759/100000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨579, true, (17881/125000)⟩, ⟨568, true, (64229/200000)⟩, ⟨69, true, (321109/1000000)⟩, ⟨457, true, (69913/500000)⟩, ⟨357, true, (196479/1000000)⟩, ⟨689, true, (33539/100000)⟩, ⟨189, true, (424769/1000000)⟩, ⟨389, true, (38759/100000)⟩, ⟨89, true, (758349/1000000)⟩, ⟨18, true, (10499/31250)⟩, ⟨58, true, (189599/250000)⟩, ⟨568, false, (111227/250000)⟩, ⟨56, true, (334993/1000000)⟩, ⟨48, true, (336021/1000000)⟩, ⟨45, true, (20801/50000)⟩, ⟨25, true, (196619/500000)⟩, ⟨279, true, (196379/1000000)⟩, ⟨78, true, (81573/200000)⟩, ⟨689, false, (84233/200000)⟩, ⟨169, true, (219893/1000000)⟩, ⟨167, true, (134931/1000000)⟩, ⟨69, false, (444859/1000000)⟩, ⟨79, true, (64371/250000)⟩, ⟨578, true, (257531/1000000)⟩, ⟨89, false, (872901/1000000)⟩, ⟨58, false, (872901/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 27, 28, 32, 37, 38, 42, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 121, [19, 26, 6, 27, 18], ⟨179, true, (142351/1000000)⟩⟩, ⟨.polynomial 110, [10, 1, 7, 39, 38, 24, 25], ⟨157, true, (511/4000)⟩⟩, ⟨.polynomial 33, [38, 2, 7, 40, 10, 30, 23], ⟨578, true, (64639/250000)⟩⟩, ⟨.polynomial 113, [17, 29, 33, 25, 16, 3, 28], ⟨479, true, (126821/1000000)⟩⟩, ⟨.polynomial 38, [16, 30, 40, 4, 14, 31, 15], ⟨79, true, (129227/500000)⟩⟩, ⟨.polynomial 126, [43, 22, 2], ⟨58, true, (759421/1000000)⟩⟩, ⟨.polynomial 98, [23, 1, 32], ⟨89, true, (759319/1000000)⟩⟩, ⟨.polynomial 49, [41, 23, 7], ⟨259, true, (432427/1000000)⟩⟩]
def state97 : List Endpoint := [⟨259, true, (432427/1000000)⟩, ⟨89, true, (759319/1000000)⟩, ⟨58, true, (759421/1000000)⟩, ⟨79, true, (129227/500000)⟩, ⟨479, true, (126821/1000000)⟩, ⟨578, true, (64639/250000)⟩, ⟨157, true, (511/4000)⟩, ⟨179, true, (142351/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 51, [12, 39, 8], ⟨359, true, (432527/1000000)⟩⟩, ⟨.polynomial 53, [12, 38, 7], ⟨145, true, (5634/15625)⟩⟩, ⟨.polynomial 127, [39, 6, 9], ⟨149, true, (90543/250000)⟩⟩, ⟨.polynomial 55, [9, 39, 31], ⟨156, true, (355681/1000000)⟩⟩, ⟨.polynomial 62, [2], ⟨134, false, (9991/15625)⟩⟩]
def state98 : List Endpoint := [⟨134, false, (9991/15625)⟩, ⟨156, true, (355681/1000000)⟩, ⟨149, true, (90543/250000)⟩, ⟨145, true, (5634/15625)⟩, ⟨359, true, (432527/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-336021/1000000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-759421/1000000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-759319/1000000),[])]
def factor6 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-10499/31250),[])]
def factor7 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-432427/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-38759/100000),[])]
def factor13 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((9991/15625),[])]
def factor14 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-432527/1000000),[])]
def factor15 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-90543/250000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-355681/1000000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-17881/125000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-334993/1000000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-321109/1000000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-129227/500000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-64229/200000),[])]
def factor24 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-64639/250000),[])]
def factor25 : Polynomial := [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12]), ((-33539/100000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-196619/500000),[])]
def factor34 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (3,8,9,6) [7] false
end CoordinateRelation36
def factor36 : Polynomial := [(-1,[6, 13]), (1,[7, 12]), (-1,[2, 7]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (336021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((336021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (759421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((759421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (759319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((759319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (10499/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((10499/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (432427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((432427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (38759/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((38759/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (9991/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((9991/15625):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (432527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((432527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (90543/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((90543/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (355681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((355681/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (17881/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((17881/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (334993/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((334993/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (321109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((321109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (129227/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((129227/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (64229/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((64229/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (64639/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((64639/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (33539/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)
    change (((33539/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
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
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨25, true, (196619/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((196619/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel)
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

def terminalBox : Box := [((143991/1000000),(315303/1000000)), ((180273/1000000),(189247/500000)), ((312799/500000),(826143/1000000)), ((29617/62500),(369267/500000)), ((290579/500000),(826143/1000000)), ((29617/62500),(374433/500000)), ((395427/1000000),(121383/200000)), ((232357/1000000),(459103/1000000)), ((46723/125000),(617663/1000000)), ((283419/500000),(158391/200000)), ((440423/500000),1), ((143991/1000000),(157757/500000)), ((123/800),(403783/1000000)), ((89717/100000),1)]

def box0 : Box := [((63847/500000),(334937/1000000)), ((26743/200000),(414079/1000000)), ((589193/1000000),(430951/500000)), ((5789/12500),(200133/250000)), ((8494/15625),(430951/500000)), ((14333/31250),(823201/1000000)), ((180941/500000),(637359/1000000)), ((220001/1000000),(271387/500000)), ((344269/1000000),(130801/200000)), ((550479/1000000),(821601/1000000)), ((870163/1000000),1), ((127099/1000000),(6707/20000)), ((133601/1000000),(226753/500000)), ((430291/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63847/500000)⟩, ⟨1,1,true,(26743/200000)⟩, ⟨2,2,true,(589193/1000000)⟩, ⟨3,3,true,(5789/12500)⟩, ⟨4,10,true,(435001/500000)⟩, ⟨4,11,false,(6707/20000)⟩, ⟨5,0,false,(334937/1000000)⟩, ⟨5,10,true,(870163/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63847/500000),(334937/1000000)), ((26743/200000),(392927/1000000)), ((589193/1000000),(53861/62500)), ((5789/12500),(200133/250000)), ((283071/500000),(430951/500000)), ((231831/500000),(823201/1000000)), ((180941/500000),(637359/1000000)), ((220001/1000000),(271387/500000)), ((344269/1000000),(130801/200000)), ((550479/1000000),(821601/1000000)), ((870163/1000000),1), ((63857/500000),(6707/20000)), ((26743/200000),(17179/40000)), ((886743/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(886743/1000000)⟩, ⟨6,5,true,(231831/500000)⟩, ⟨7,12,true,(26743/200000)⟩, ⟨8,11,true,(63857/500000)⟩, ⟨9,1,false,(392927/1000000)⟩, ⟨10,4,true,(283071/500000)⟩, ⟨10,12,false,(17179/40000)⟩, ⟨11,2,false,(53861/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63847/500000),(334937/1000000)), ((26743/200000),(392927/1000000)), ((589193/1000000),(853937/1000000)), ((5789/12500),(190493/250000)), ((283071/500000),(430951/500000)), ((231831/500000),(76929/100000)), ((180941/500000),(637359/1000000)), ((220001/1000000),(518019/1000000)), ((344269/1000000),(130801/200000)), ((556307/1000000),(200889/250000)), ((870163/1000000),1), ((63857/500000),(6707/20000)), ((26743/200000),(687/1600)), ((886743/1000000),1)]
def cutGroup2 : List Cut := [⟨12,2,false,(853937/1000000)⟩, ⟨13,3,false,(190493/250000)⟩, ⟨14,12,false,(687/1600)⟩, ⟨15,5,false,(76929/100000)⟩, ⟨16,7,false,(263613/500000)⟩, ⟨17,9,false,(200889/250000)⟩, ⟨18,9,true,(556307/1000000)⟩, ⟨19,7,false,(518019/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64563/500000),(334937/1000000)), ((26743/200000),(392927/1000000)), ((589193/1000000),(853937/1000000)), ((5789/12500),(190493/250000)), ((283071/500000),(853937/1000000)), ((231831/500000),(76929/100000)), ((95593/250000),(308557/500000)), ((220701/1000000),(484093/1000000)), ((361989/1000000),(127147/200000)), ((556307/1000000),(200889/250000)), ((870163/1000000),1), ((63857/500000),(6707/20000)), ((26743/200000),(687/1600)), ((886743/1000000),1)]
def cutGroup3 : List Cut := [⟨20,7,true,(220701/1000000)⟩, ⟨21,6,true,(95593/250000)⟩, ⟨22,8,true,(361989/1000000)⟩, ⟨23,6,false,(308557/500000)⟩, ⟨24,8,false,(127147/200000)⟩, ⟨25,7,false,(484093/1000000)⟩, ⟨26,4,false,(853937/1000000)⟩, ⟨27,0,true,(64563/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((65699/500000),(334937/1000000)), ((161671/1000000),(392927/1000000)), ((306951/500000),(170609/200000)), ((5789/12500),(190493/250000)), ((283071/500000),(170609/200000)), ((231831/500000),(76929/100000)), ((95593/250000),(308557/500000)), ((220701/1000000),(484093/1000000)), ((361989/1000000),(127147/200000)), ((556307/1000000),(200889/250000)), ((870163/1000000),1), ((64563/500000),(6707/20000)), ((5811/40000),(687/1600)), ((886743/1000000),1)]
def cutGroup4 : List Cut := [⟨28,11,true,(64563/500000)⟩, ⟨29,2,false,(170609/200000)⟩, ⟨30,4,false,(170609/200000)⟩, ⟨31,12,true,(5811/40000)⟩, ⟨32,1,true,(5811/40000)⟩, ⟨0,0,true,(65699/500000)⟩, ⟨33,1,true,(161671/1000000)⟩, ⟨2,2,true,(306951/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((65699/500000),(324623/1000000)), ((161671/1000000),(392927/1000000)), ((306951/500000),(170609/200000)), ((465147/1000000),(190493/250000)), ((283071/500000),(170609/200000)), ((233683/500000),(76929/100000)), ((95593/250000),(308557/500000)), ((220701/1000000),(484093/1000000)), ((361989/1000000),(127147/200000)), ((556307/1000000),(200889/250000)), ((436531/500000),1), ((64563/500000),(324249/1000000)), ((2278/15625),(687/1600)), ((889741/1000000),1)]
def cutGroup5 : List Cut := [⟨3,3,true,(465147/1000000)⟩, ⟨4,10,true,(872071/1000000)⟩, ⟨4,11,false,(324249/1000000)⟩, ⟨5,0,false,(324623/1000000)⟩, ⟨5,10,true,(436531/500000)⟩, ⟨5,13,true,(889741/1000000)⟩, ⟨6,5,true,(233683/500000)⟩, ⟨7,12,true,(2278/15625)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((65699/500000),(324623/1000000)), ((161671/1000000),(191437/500000)), ((306951/500000),(83631/100000)), ((465147/1000000),(186909/250000)), ((578219/1000000),(170609/200000)), ((233683/500000),(76929/100000)), ((95593/250000),(308557/500000)), ((220701/1000000),(484093/1000000)), ((361989/1000000),(127147/200000)), ((556307/1000000),(200889/250000)), ((436531/500000),1), ((67257/500000),(324249/1000000)), ((2278/15625),(210259/500000)), ((889741/1000000),1)]
def cutGroup6 : List Cut := [⟨8,11,true,(67257/500000)⟩, ⟨9,1,false,(191437/500000)⟩, ⟨10,4,true,(578219/1000000)⟩, ⟨10,12,false,(210309/500000)⟩, ⟨11,2,false,(851783/1000000)⟩, ⟨12,2,false,(83631/100000)⟩, ⟨13,3,false,(186909/250000)⟩, ⟨14,12,false,(210259/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((65699/500000),(324623/1000000)), ((161671/1000000),(191437/500000)), ((306951/500000),(83631/100000)), ((465147/1000000),(186909/250000)), ((578219/1000000),(170609/200000)), ((233683/500000),(763139/1000000)), ((192747/500000),(613479/1000000)), ((225589/1000000),(119769/250000)), ((73863/200000),(127147/200000)), ((111791/200000),(398871/500000)), ((436531/500000),1), ((67257/500000),(324249/1000000)), ((2278/15625),(210259/500000)), ((889741/1000000),1)]
def cutGroup7 : List Cut := [⟨15,5,false,(763139/1000000)⟩, ⟨17,9,false,(398871/500000)⟩, ⟨18,9,true,(111791/200000)⟩, ⟨19,7,false,(119769/250000)⟩, ⟨20,7,true,(225589/1000000)⟩, ⟨21,6,true,(192747/500000)⟩, ⟨22,8,true,(73863/200000)⟩, ⟨23,6,false,(613479/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((137851/1000000),(324623/1000000)), ((180273/1000000),(191437/500000)), ((312799/500000),(83631/100000)), ((465147/1000000),(186909/250000)), ((578219/1000000),(83631/100000)), ((233683/500000),(763139/1000000)), ((192747/500000),(613479/1000000)), ((225589/1000000),(94707/200000)), ((73863/200000),(78649/125000)), ((111791/200000),(398871/500000)), ((436531/500000),1), ((137851/1000000),(324249/1000000)), ((148731/1000000),(210259/500000)), ((889741/1000000),1)]
def cutGroup8 : List Cut := [⟨24,8,false,(78649/125000)⟩, ⟨25,7,false,(94707/200000)⟩, ⟨26,4,false,(83631/100000)⟩, ⟨27,0,true,(137851/1000000)⟩, ⟨28,11,true,(137851/1000000)⟩, ⟨31,12,true,(148731/1000000)⟩, ⟨33,1,true,(180273/1000000)⟩, ⟨2,2,true,(312799/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((137851/1000000),(315303/1000000)), ((180273/1000000),(189247/500000)), ((312799/500000),(83631/100000)), ((29617/62500),(186909/250000)), ((578219/1000000),(83631/100000)), ((473819/1000000),(763139/1000000)), ((192747/500000),(613479/1000000)), ((225589/1000000),(94707/200000)), ((73863/200000),(78649/125000)), ((111791/200000),(398871/500000)), ((440423/500000),1), ((443/3125),(157757/500000)), ((148731/1000000),(210259/500000)), ((89717/100000),1)]
def cutGroup9 : List Cut := [⟨3,3,true,(29617/62500)⟩, ⟨4,10,true,(440423/500000)⟩, ⟨4,11,false,(157757/500000)⟩, ⟨5,0,false,(315303/1000000)⟩, ⟨5,13,true,(89717/100000)⟩, ⟨6,5,true,(473819/1000000)⟩, ⟨8,11,true,(443/3125)⟩, ⟨9,1,false,(189247/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((137851/1000000),(315303/1000000)), ((180273/1000000),(189247/500000)), ((312799/500000),(826143/1000000)), ((29617/62500),(369267/500000)), ((290579/500000),(83631/100000)), ((473819/1000000),(374433/500000)), ((192747/500000),(613479/1000000)), ((225589/1000000),(94707/200000)), ((73863/200000),(78649/125000)), ((283419/500000),(158391/200000)), ((440423/500000),1), ((443/3125),(157757/500000)), ((148731/1000000),(403783/1000000)), ((89717/100000),1)]
def cutGroup10 : List Cut := [⟨10,4,true,(290579/500000)⟩, ⟨10,12,false,(403883/1000000)⟩, ⟨12,2,false,(826143/1000000)⟩, ⟨13,3,false,(369267/500000)⟩, ⟨14,12,false,(403783/1000000)⟩, ⟨15,5,false,(374433/500000)⟩, ⟨17,9,false,(158391/200000)⟩, ⟨18,9,true,(283419/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((137851/1000000),(315303/1000000)), ((180273/1000000),(189247/500000)), ((312799/500000),(826143/1000000)), ((29617/62500),(369267/500000)), ((290579/500000),(83631/100000)), ((29617/62500),(374433/500000)), ((77751/200000),(608531/1000000)), ((232357/1000000),(459103/1000000)), ((46723/125000),(617663/1000000)), ((283419/500000),(158391/200000)), ((440423/500000),1), ((443/3125),(157757/500000)), ((148731/1000000),(403783/1000000)), ((89717/100000),1)]
def cutGroup11 : List Cut := [⟨19,7,false,(18861/40000)⟩, ⟨20,7,true,(232357/1000000)⟩, ⟨21,6,true,(77751/200000)⟩, ⟨22,8,true,(46723/125000)⟩, ⟨23,6,false,(608531/1000000)⟩, ⟨24,8,false,(617663/1000000)⟩, ⟨25,7,false,(459103/1000000)⟩, ⟨34,5,true,(29617/62500)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,4,false,(826143/1000000)⟩, ⟨27,0,true,(143991/1000000)⟩, ⟨28,11,true,(143991/1000000)⟩, ⟨31,12,true,(123/800)⟩, ⟨35,6,true,(395427/1000000)⟩, ⟨36,6,false,(121383/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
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
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  exact coordinate_bounds p hbox hs hstate98


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-56154062103/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-137607504741/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((9879129153/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-170590443737/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-221433271717/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-4972352881/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-70812513483/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-47984902467/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-96942515683/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-28171516573/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-20929103511/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-175197623203/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-140052116323/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6219996283/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((313249313/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((22797598103/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    change sarea (W 0) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,6) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((332148008901/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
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
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((64587/100000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((64587/100000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (3,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨139, false, (1956245069/3125000000)⟩, ⟨138, false, (29860115969/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨134, false, (92800290183/125000000000)⟩, ⟨345, false, (5090280637/12500000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨129, false, (198716036137/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨258, false, (152400633593/200000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨245, false, (7871985291/12500000000)⟩, ⟨239, false, (64587/100000)⟩, ⟨235, false, (64587/100000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨18, false, (4839/8000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨39, false, (19133174031/25000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨24, false, (237746697057/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (23652818049/50000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (151359397977/1000000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (98670794363/500000000000)⟩, ⟨134, true, (29617/62500)⟩, ⟨345, true, (173857/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (96942515683/500000000000)⟩, ⟨258, true, (180556236707/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29617/62500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (335047671967/1000000000000)⟩, ⟨38, true, (63416948193/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (153372745941/1000000000000)⟩, ⟨28, true, (63416948193/500000000000)⟩, ⟨27, true, (5201977167/40000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (659328339823/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((659328339823/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (798656878983/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((798656878983/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (32883/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((32883/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (32883/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((32883/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (32704790617/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((32704790617/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (1956245069/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((1956245069/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (29860115969/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((29860115969/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (4855293027/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((4855293027/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (826143/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((826143/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (92800290183/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((92800290183/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (5090280637/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((5090280637/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (414047688911/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((414047688911/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (198716036137/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((198716036137/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (83843041863/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((83843041863/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (152400633593/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((152400633593/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (419657568641/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((419657568641/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (7871985291/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((7871985291/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (64587/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((64587/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (64587/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((64587/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (856009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((856009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (4839/8000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((4839/8000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (856009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((856009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (644231837/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((644231837/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (332148008901/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((332148008901/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (19133174031/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((19133174031/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (315477316173/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((315477316173/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (826143/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((826143/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (664952328033/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((664952328033/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (386467697567/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((386467697567/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (157691431117/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((157691431117/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (519639072647/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((519639072647/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (237746697057/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((237746697057/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (23652818049/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-23652818049/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (151359397977/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-151359397977/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (98670794363/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-98670794363/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (29617/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-29617/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (173857/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-173857/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (96942515683/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-96942515683/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,5,8) false (180556236707/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-180556236707/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (29617/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-29617/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (335047671967/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-335047671967/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (63416948193/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-63416948193/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,9) true (153372745941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-153372745941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (63416948193/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-63416948193/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (5201977167/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-5201977167/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,3,1,7⟩
def clause : Clause := [[(-1,[23, 127]), (-1,[12, 237]), (1,[27, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 1 2 7 8 9
def clause : Clause := [[(-1,[278, 19]), (-1,[789, 12]), (1,[289, 17]), (-1,[279, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 1 8 9
def clause : Clause := [[(-1,[18, 479]), (1,[189, 47]), (-1,[89, 147]), (-1,[19, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 0 5 6 8
def clause : Clause := [[(-1,[56, 789]), (1,[568, 79]), (-1,[68, 579]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (1,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (-1,[379, 189]), (1,[389, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (-1,[679, 28]), (-1,[279, 68]), (1,[269, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 8 3 5 6 7
def clause : Clause := [[(1,[356, 78]), (-1,[567, 38]), (-1,[367, 58]), (-1,[357, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 4 6 2 3 8 9
def clause : Clause := [[(-1,[238, 469]), (-1,[389, 246]), (1,[289, 346]), (-1,[239, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(-1,[26, 679]), (1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(-1,[467, 789]), (-1,[478, 679]), (1,[479, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(-1,[269, 789]), (1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (1,[35, 126]), (-1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(-1,[45, 789]), (-1,[458, 79]), (1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(-1,[568]), (1,[589]), (-1,[569]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (1,[67, 279]), (-1,[79, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨9,1,6,7,8⟩
def clause : Clause := [[(-1,[169, 789]), (1,[179, 689]), (-1,[189, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(1,[368]), (-1,[389]), (-1,[369]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨0,4,1,8,9⟩
def clause : Clause := [[(1,[14, 89]), (-1,[48, 19]), (-1,[49, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨8,0,4,6,9⟩
def clause : Clause := [[(-1,[48, 689]), (-1,[68, 489]), (1,[89, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 2 6 0 1 8 9
def clause : Clause := [[(-1,[18, 269]), (-1,[189, 26]), (1,[89, 126]), (-1,[19, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 4 6 0 1 8 9
def clause : Clause := [[(-1,[18, 469]), (-1,[189, 46]), (1,[89, 146]), (-1,[19, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (-1,[78, 679]), (1,[79, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(1,[357, 678]), (-1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 2 7 0 6 8 9
def clause : Clause := [[(-1,[68, 279]), (-1,[689, 27]), (-1,[89, 267]), (1,[69, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 7 9 0 4 6 8
def clause : Clause := [[(-1,[46, 789]), (1,[468, 79]), (-1,[68, 479]), (-1,[48, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (1,[278, 479]), (-1,[279, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 6 4 1 7 8
def clause : Clause := [[(-1,[147, 68]), (-1,[178, 46]), (-1,[478, 16]), (1,[148, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 0 9 4 1 6 8
def clause : Clause := [[(1,[146, 89]), (-1,[168, 49]), (-1,[468, 19]), (-1,[148, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 9 1 6 7 8
def clause : Clause := [[(1,[167, 89]), (-1,[678, 19]), (-1,[178, 69]), (-1,[168, 79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 2 5 0 6 7 9
def clause : Clause := [[(1,[67, 259]), (-1,[679, 25]), (-1,[79, 256]), (-1,[69, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (-1,[478, 36]), (1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 5 7 0 1 6 8
def clause : Clause := [[(1,[16, 578]), (-1,[168, 57]), (-1,[68, 157]), (-1,[18, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 1 6 0 4 5 8
def clause : Clause := [[(-1,[45, 168]), (-1,[458, 16]), (1,[58, 146]), (-1,[48, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.affine (0,2,5,8)
def clause : Clause := [[(-1,[25]), (1,[58]), (1,[28]), (-1,[258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [94, 84, 67], ⟨25, true, (316049/1000000)⟩⟩, ⟨.polynomial 0, [31, 85, 68], ⟨27, false, (8341/25000)⟩⟩, ⟨.polynomial 1, [23, 87, 81], ⟨568, false, (484009/1000000)⟩⟩, ⟨.polynomial 2, [22, 82, 36], ⟨69, false, (484009/1000000)⟩⟩, ⟨.polynomial 3, [75, 72, 51], ⟨245, true, (337359/1000000)⟩⟩, ⟨.polynomial 4, [72, 70, 45], ⟨125, true, (75977/200000)⟩⟩, ⟨.polynomial 5, [65, 56, 47], ⟨349, true, (383341/1000000)⟩⟩, ⟨.polynomial 6, [11, 57, 39], ⟨378, false, (337277/1000000)⟩⟩]
def state0 : List Endpoint := [⟨378, false, (337277/1000000)⟩, ⟨349, true, (383341/1000000)⟩, ⟨125, true, (75977/200000)⟩, ⟨245, true, (337359/1000000)⟩, ⟨69, false, (484009/1000000)⟩, ⟨568, false, (484009/1000000)⟩, ⟨27, false, (8341/25000)⟩, ⟨25, true, (316049/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [104, 94, 103, 99, 38], ⟨13, true, (140849/1000000)⟩⟩, ⟨.polynomial 8, [100, 88, 99, 94, 30], ⟨36, true, (116737/1000000)⟩⟩, ⟨.polynomial 9, [93, 90, 92, 91, 29], ⟨15, true, (10571/100000)⟩⟩, ⟨.polynomial 10, [107, 76, 106, 86, 9], ⟨123, true, (131813/1000000)⟩⟩, ⟨.polynomial 11, [87, 70, 86, 71, 4], ⟨234, true, (26269/200000)⟩⟩, ⟨.polynomial 12, [74, 66, 71, 70, 22], ⟨358, true, (152273/1000000)⟩⟩, ⟨.polynomial 13, [74, 65, 7, 69, 19], ⟨346, true, (127349/1000000)⟩⟩, ⟨.polynomial 14, [2, 61, 10, 73, 25], ⟨248, true, (669/6250)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (669/6250)⟩, ⟨346, true, (127349/1000000)⟩, ⟨358, true, (152273/1000000)⟩, ⟨234, true, (26269/200000)⟩, ⟨123, true, (131813/1000000)⟩, ⟨15, true, (10571/100000)⟩, ⟨36, true, (116737/1000000)⟩, ⟨13, true, (140849/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [0, 61, 85, 62, 32], ⟨489, true, (59147/500000)⟩⟩, ⟨.polynomial 16, [77, 63, 75, 65, 27], ⟨148, true, (85969/500000)⟩⟩, ⟨.polynomial 17, [109, 85, 102, 95, 48], ⟨357, true, (87069/500000)⟩⟩, ⟨.polynomial 18, [108, 86, 103, 14, 49], ⟨457, true, (6017/50000)⟩⟩, ⟨.polynomial 19, [104, 86, 103, 87, 50], ⟨578, true, (188833/1000000)⟩⟩, ⟨.polynomial 20, [10, 2, 105, 78, 47], ⟨157, true, (50203/500000)⟩⟩, ⟨.polynomial 21, [117, 65, 102, 94, 34], ⟨14, true, (176173/1000000)⟩⟩, ⟨.polynomial 22, [14, 61, 103, 80, 28], ⟨15, true, (124027/1000000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (124027/1000000)⟩, ⟨14, true, (176173/1000000)⟩, ⟨157, true, (50203/500000)⟩, ⟨578, true, (188833/1000000)⟩, ⟨457, true, (6017/50000)⟩, ⟨357, true, (87069/500000)⟩, ⟨148, true, (85969/500000)⟩, ⟨489, true, (59147/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [68, 63, 6, 2, 27], ⟨178, true, (116431/1000000)⟩⟩, ⟨.polynomial 24, [6, 57, 75, 4, 17], ⟨579, true, (25021/250000)⟩⟩, ⟨.polynomial 25, [80, 58, 76, 1, 18], ⟨179, true, (21807/200000)⟩⟩, ⟨.polynomial 26, [114, 66, 108, 73, 48], ⟨148, true, (36899/200000)⟩⟩, ⟨.polynomial 27, [101, 60, 90, 78, 32], ⟨279, true, (172927/1000000)⟩⟩, ⟨.polynomial 28, [98, 61, 0, 12, 40], ⟨479, true, (102643/1000000)⟩⟩, ⟨.polynomial 29, [93, 110, 62, 125, 1, 111, 41], ⟨17, true, (100039/1000000)⟩⟩, ⟨.polynomial 30, [67, 121, 82, 114, 87, 110, 50], ⟨356, true, (147049/1000000)⟩⟩]
def state3 : List Endpoint := [⟨356, true, (147049/1000000)⟩, ⟨17, true, (100039/1000000)⟩, ⟨479, true, (102643/1000000)⟩, ⟨279, true, (172927/1000000)⟩, ⟨148, true, (36899/200000)⟩, ⟨179, true, (21807/200000)⟩, ⟨579, true, (25021/250000)⟩, ⟨178, true, (116431/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [67, 31, 111, 26, 113, 100, 46], ⟨16, true, (118987/1000000)⟩⟩, ⟨.polynomial 32, [88, 100, 85, 27, 87, 101, 51], ⟨167, true, (21653/200000)⟩⟩, ⟨.polynomial 33, [11, 2, 1, 95, 122, 91, 60], ⟨146, true, (67261/500000)⟩⟩, ⟨.polynomial 34, [123, 84, 114, 28, 122, 86, 59], ⟨468, true, (28597/250000)⟩⟩, ⟨.polynomial 35, [107, 86, 100, 29, 106, 87, 53], ⟨467, true, (54381/500000)⟩⟩, ⟨.polynomial 36, [36, 81, 104, 14, 121, 109, 40], ⟨27, true, (170769/1000000)⟩⟩, ⟨.polynomial 37, [70, 98, 87, 82, 88, 10, 40], ⟨378, true, (165691/1000000)⟩⟩, ⟨.polynomial 38, [71, 4, 72, 83, 73, 11, 41], ⟨678, true, (105707/1000000)⟩⟩]
def state4 : List Endpoint := [⟨678, true, (105707/1000000)⟩, ⟨378, true, (165691/1000000)⟩, ⟨27, true, (170769/1000000)⟩, ⟨467, true, (54381/500000)⟩, ⟨468, true, (28597/250000)⟩, ⟨146, true, (67261/500000)⟩, ⟨167, true, (21653/200000)⟩, ⟨16, true, (118987/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨678, true, (105707/1000000)⟩, ⟨378, true, (165691/1000000)⟩, ⟨27, true, (170769/1000000)⟩, ⟨467, true, (54381/500000)⟩, ⟨468, true, (28597/250000)⟩, ⟨167, true, (21653/200000)⟩, ⟨16, true, (118987/1000000)⟩, ⟨356, true, (147049/1000000)⟩, ⟨17, true, (100039/1000000)⟩, ⟨479, true, (102643/1000000)⟩, ⟨279, true, (172927/1000000)⟩, ⟨179, true, (21807/200000)⟩, ⟨579, true, (25021/250000)⟩, ⟨15, true, (124027/1000000)⟩, ⟨157, true, (50203/500000)⟩, ⟨457, true, (6017/50000)⟩, ⟨357, true, (87069/500000)⟩, ⟨346, true, (127349/1000000)⟩, ⟨358, true, (152273/1000000)⟩, ⟨123, true, (131813/1000000)⟩, ⟨36, true, (116737/1000000)⟩, ⟨245, true, (337359/1000000)⟩, ⟨69, false, (484009/1000000)⟩, ⟨568, false, (484009/1000000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨138, false, (29860115969/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨245, false, (7871985291/12500000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨18, false, (4839/8000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨39, false, (19133174031/25000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨24, false, (237746697057/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (98670794363/500000000000)⟩, ⟨134, true, (29617/62500)⟩, ⟨345, true, (173857/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (96942515683/500000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29617/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (63416948193/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (153372745941/1000000000000)⟩, ⟨28, true, (63416948193/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 25, 26, 28, 30, 35, 36, 37, 40, 41, 42, 43, 44, 46, 47, 48, 51, 53, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 82, 84, 85, 86, 90, 91, 92, 95, 97, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 111, 112, 114, 115, 116, 118, 119, 120, 121, 123, 124, 125, 127, 128, 130, 131, 132, 133, 135, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [82, 9, 79, 56, 81, 55, 24], ⟨47, true, (77221/500000)⟩⟩, ⟨.polynomial 40, [81, 13, 51, 85, 80, 54, 23], ⟨578, true, (206187/1000000)⟩⟩, ⟨.polynomial 41, [60, 10, 85, 58, 88, 16, 42], ⟨178, true, (153333/1000000)⟩⟩, ⟨.polynomial 42, [94, 54, 82, 72, 93, 3, 35], ⟨67, true, (55881/500000)⟩⟩, ⟨.polynomial 43, [22, 0, 87, 65, 92, 57, 47], ⟨678, true, (56501/500000)⟩⟩, ⟨.polynomial 44, [90, 54, 85, 17, 88, 56, 28], ⟨79, true, (206187/1000000)⟩⟩, ⟨.polynomial 45, [8, 90, 77], ⟨25, true, (356769/1000000)⟩⟩, ⟨.polynomial 46, [27, 3, 68], ⟨37, true, (321499/1000000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (321499/1000000)⟩, ⟨25, true, (356769/1000000)⟩, ⟨79, true, (206187/1000000)⟩, ⟨678, true, (56501/500000)⟩, ⟨67, true, (55881/500000)⟩, ⟨178, true, (153333/1000000)⟩, ⟨578, true, (206187/1000000)⟩, ⟨47, true, (77221/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [7, 92, 23], ⟨45, true, (183891/500000)⟩⟩, ⟨.polynomial 48, [96, 89, 13], ⟨48, true, (75097/250000)⟩⟩, ⟨.polynomial 49, [94, 6, 63], ⟨56, true, (148881/500000)⟩⟩, ⟨.polynomial 50, [17, 91, 63], ⟨18, true, (304987/1000000)⟩⟩, ⟨.polynomial 51, [8, 92, 7], ⟨78, true, (79441/250000)⟩⟩, ⟨.polynomial 52, [91, 85, 20], ⟨235, true, (333049/1000000)⟩⟩, ⟨.polynomial 53, [88, 83, 17], ⟨247, true, (147381/500000)⟩⟩, ⟨.polynomial 54, [86, 85, 29], ⟨125, true, (387291/1000000)⟩⟩]
def state6 : List Endpoint := [⟨125, true, (387291/1000000)⟩, ⟨247, true, (147381/500000)⟩, ⟨235, true, (333049/1000000)⟩, ⟨78, true, (79441/250000)⟩, ⟨18, true, (304987/1000000)⟩, ⟨56, true, (148881/500000)⟩, ⟨48, true, (75097/250000)⟩, ⟨45, true, (183891/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [87, 26, 28], ⟨259, true, (366011/1000000)⟩⟩, ⟨.polynomial 56, [82, 76, 26], ⟨349, true, (49123/125000)⟩⟩, ⟨.polynomial 57, [34, 77, 30], ⟨359, true, (183611/500000)⟩⟩, ⟨.polynomial 58, [81, 80, 24], ⟨137, true, (58853/200000)⟩⟩, ⟨.polynomial 59, [21, 79, 69], ⟨389, true, (351691/1000000)⟩⟩, ⟨.polynomial 60, [36, 77, 35], ⟨145, true, (156873/500000)⟩⟩, ⟨.polynomial 61, [78, 31, 33], ⟨149, true, (152339/500000)⟩⟩, ⟨.polynomial 62, [26, 32, 74], ⟨469, true, (60881/200000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (60881/200000)⟩, ⟨149, true, (152339/500000)⟩, ⟨145, true, (156873/500000)⟩, ⟨389, true, (351691/1000000)⟩, ⟨137, true, (58853/200000)⟩, ⟨359, true, (183611/500000)⟩, ⟨349, true, (49123/125000)⟩, ⟨259, true, (366011/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [38, 77, 29], ⟨156, true, (301671/1000000)⟩⟩, ⟨.polynomial 64, [78, 37, 76], ⟨569, true, (71521/250000)⟩⟩, ⟨.polynomial 65, [23, 37, 75], ⟨189, true, (44421/125000)⟩⟩, ⟨.polynomial 66, [22, 78, 76], ⟨689, true, (149501/500000)⟩⟩, ⟨.polynomial 67, [18, 76], ⟨248, true, (80383/500000)⟩⟩, ⟨.polynomial 68, [17, 58], ⟨13, true, (162551/1000000)⟩⟩, ⟨.polynomial 69, [15, 78], ⟨47, true, (31551/200000)⟩⟩, ⟨.polynomial 70, [14, 78], ⟨59, true, (180093/1000000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (180093/1000000)⟩, ⟨47, true, (31551/200000)⟩, ⟨13, true, (162551/1000000)⟩, ⟨248, true, (80383/500000)⟩, ⟨689, true, (149501/500000)⟩, ⟨189, true, (44421/125000)⟩, ⟨569, true, (71521/250000)⟩, ⟨156, true, (301671/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [13, 60], ⟨589, true, (179383/1000000)⟩⟩, ⟨.polynomial 72, [13, 62], ⟨178, true, (156837/1000000)⟩⟩, ⟨.polynomial 73, [12], ⟨134, false, (343127/500000)⟩⟩, ⟨.polynomial 74, [98], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [83, 107, 120, 38, 129, 79], ⟨37, false, (513789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [84, 108, 121, 39, 128, 75], ⟨78, false, (526909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [85, 109, 122, 40, 86, 73], ⟨247, false, (244721/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [86, 110, 123, 41, 128, 25], ⟨357, true, (183811/1000000)⟩⟩]
def state9 : List Endpoint := [⟨357, true, (183811/1000000)⟩, ⟨247, false, (244721/500000)⟩, ⟨78, false, (526909/1000000)⟩, ⟨37, false, (513789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (343127/500000)⟩, ⟨178, true, (156837/1000000)⟩, ⟨589, true, (179383/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [87, 111, 124, 42, 10, 59, 71], ⟨137, false, (477751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [88, 112, 125, 43, 32, 62], ⟨457, true, (126199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [89, 113, 126, 44, 32, 13, 100], ⟨478, true, (35561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [87, 60, 130, 63, 51, 23, 99], ⟨167, true, (1914/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [87, 4, 128, 36, 86, 74], ⟨378, false, (328469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [88, 5, 129, 37, 58, 108], ⟨157, true, (105719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [9, 107, 42, 66, 135, 6], ⟨356, true, (167383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [10, 108, 43, 67, 37, 111, 4], ⟨468, true, (141727/1000000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (141727/1000000)⟩, ⟨356, true, (167383/1000000)⟩, ⟨157, true, (105719/1000000)⟩, ⟨378, false, (328469/1000000)⟩, ⟨167, true, (1914/15625)⟩, ⟨478, true, (35561/250000)⟩, ⟨457, true, (126199/1000000)⟩, ⟨137, false, (477751/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨468, true, (141727/1000000)⟩, ⟨356, true, (167383/1000000)⟩, ⟨157, true, (105719/1000000)⟩, ⟨378, false, (328469/1000000)⟩, ⟨167, true, (1914/15625)⟩, ⟨478, true, (35561/250000)⟩, ⟨457, true, (126199/1000000)⟩, ⟨137, false, (477751/1000000)⟩, ⟨357, true, (183811/1000000)⟩, ⟨247, false, (244721/500000)⟩, ⟨78, false, (526909/1000000)⟩, ⟨37, false, (513789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (343127/500000)⟩, ⟨178, true, (156837/1000000)⟩, ⟨589, true, (179383/1000000)⟩, ⟨59, true, (180093/1000000)⟩, ⟨47, true, (31551/200000)⟩, ⟨13, true, (162551/1000000)⟩, ⟨689, true, (149501/500000)⟩, ⟨189, true, (44421/125000)⟩, ⟨569, true, (71521/250000)⟩, ⟨156, true, (301671/1000000)⟩, ⟨469, true, (60881/200000)⟩, ⟨149, true, (152339/500000)⟩, ⟨389, true, (351691/1000000)⟩, ⟨137, true, (58853/200000)⟩, ⟨349, true, (49123/125000)⟩, ⟨125, true, (387291/1000000)⟩, ⟨247, true, (147381/500000)⟩, ⟨78, true, (79441/250000)⟩, ⟨18, true, (304987/1000000)⟩, ⟨56, true, (148881/500000)⟩, ⟨45, true, (183891/500000)⟩, ⟨25, true, (356769/1000000)⟩, ⟨79, true, (206187/1000000)⟩, ⟨678, true, (56501/500000)⟩, ⟨67, true, (55881/500000)⟩, ⟨578, true, (206187/1000000)⟩, ⟨479, true, (102643/1000000)⟩, ⟨279, true, (172927/1000000)⟩, ⟨579, true, (25021/250000)⟩, ⟨15, true, (124027/1000000)⟩, ⟨358, true, (152273/1000000)⟩, ⟨36, true, (116737/1000000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨245, false, (7871985291/12500000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨18, false, (4839/8000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨39, false, (19133174031/25000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨24, false, (237746697057/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (29617/62500)⟩, ⟨345, true, (173857/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29617/62500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (63416948193/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (63416948193/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 33, 35, 36, 37, 39, 41, 42, 43, 44, 46, 57, 58, 60, 61, 66, 68, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 131, 132, 135, 136, 137, 139, 140, 141] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [11, 79, 37, 44, 97, 43, 38], ⟨568, true, (262579/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [61, 7, 99, 18, 97, 25, 74], ⟨179, true, (61317/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [60, 1, 97, 34, 44, 33], ⟨16, true, (29891/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [61, 2, 98, 35, 19, 97], ⟨69, true, (260973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [62, 3, 99, 36, 100, 77, 24], ⟨169, true, (23033/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [63, 4, 100, 37, 61, 20], ⟨689, false, (445759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,7, false⟩, [63, 77, 101, 3, 23, 80, 11], ⟨467, true, (11269/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 43, 102, 44, 111, 100, 99], ⟨236, true, (125829/1000000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (125829/1000000)⟩, ⟨467, true, (11269/100000)⟩, ⟨689, false, (445759/1000000)⟩, ⟨169, true, (23033/125000)⟩, ⟨69, true, (260973/1000000)⟩, ⟨16, true, (29891/250000)⟩, ⟨179, true, (61317/500000)⟩, ⟨568, true, (262579/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [64, 27, 4, 103, 66, 24], ⟨56, false, (222221/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [65, 28, 5, 104, 111, 94], ⟨268, true, (119701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 29, 6, 105, 43, 86, 85], ⟨456, true, (9449/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 0,2, true⟩, [67, 80, 46, 41, 77, 76], ⟨27, false, (327359/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [67, 1, 100, 102, 103, 40], ⟨126, true, (31793/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [22, 6, 99, 103, 102, 53], ⟨269, true, (82363/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 37, 0, 104, 106, 96, 39], ⟨368, true, (1901/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 54, 55, 44, 107, 97, 40], ⟨378, true, (3677/20000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (3677/20000)⟩, ⟨368, true, (1901/15625)⟩, ⟨269, true, (82363/500000)⟩, ⟨126, true, (31793/250000)⟩, ⟨27, false, (327359/1000000)⟩, ⟨456, true, (9449/50000)⟩, ⟨268, true, (119701/1000000)⟩, ⟨56, false, (222221/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [69, 87, 6, 3, 45, 90, 21], ⟨467, true, (130311/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [69, 36, 3, 7, 120, 48, 113], ⟨16, true, (2112/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [69, 40, 98, 19, 122, 52, 121], ⟨26, true, (30673/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [70, 21, 45, 27, 123, 53, 122], ⟨27, true, (23369/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [27, 24, 99, 100, 101, 28], ⟨356, true, (42719/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [70, 90, 98, 5, 113, 73], ⟨278, false, (517219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [70, 24, 96, 28, 121, 54, 4], ⟨67, true, (34827/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [70, 21, 62, 97, 23, 94, 42], ⟨678, true, (140771/1000000)⟩⟩]
def state13 : List Endpoint := [⟨678, true, (140771/1000000)⟩, ⟨67, true, (34827/250000)⟩, ⟨278, false, (517219/1000000)⟩, ⟨356, true, (42719/250000)⟩, ⟨27, true, (23369/125000)⟩, ⟨26, true, (30673/250000)⟩, ⟨16, true, (2112/15625)⟩, ⟨467, true, (130311/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨678, true, (140771/1000000)⟩, ⟨67, true, (34827/250000)⟩, ⟨278, false, (517219/1000000)⟩, ⟨356, true, (42719/250000)⟩, ⟨27, true, (23369/125000)⟩, ⟨26, true, (30673/250000)⟩, ⟨16, true, (2112/15625)⟩, ⟨467, true, (130311/1000000)⟩, ⟨378, true, (3677/20000)⟩, ⟨368, true, (1901/15625)⟩, ⟨269, true, (82363/500000)⟩, ⟨27, false, (327359/1000000)⟩, ⟨456, true, (9449/50000)⟩, ⟨268, true, (119701/1000000)⟩, ⟨56, false, (222221/500000)⟩, ⟨236, true, (125829/1000000)⟩, ⟨689, false, (445759/1000000)⟩, ⟨169, true, (23033/125000)⟩, ⟨179, true, (61317/500000)⟩, ⟨568, true, (262579/1000000)⟩, ⟨468, true, (141727/1000000)⟩, ⟨157, true, (105719/1000000)⟩, ⟨378, false, (328469/1000000)⟩, ⟨167, true, (1914/15625)⟩, ⟨478, true, (35561/250000)⟩, ⟨457, true, (126199/1000000)⟩, ⟨357, true, (183811/1000000)⟩, ⟨78, false, (526909/1000000)⟩, ⟨37, false, (513789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (343127/500000)⟩, ⟨178, true, (156837/1000000)⟩, ⟨59, true, (180093/1000000)⟩, ⟨47, true, (31551/200000)⟩, ⟨13, true, (162551/1000000)⟩, ⟨569, true, (71521/250000)⟩, ⟨349, true, (49123/125000)⟩, ⟨18, true, (304987/1000000)⟩, ⟨479, true, (102643/1000000)⟩, ⟨579, true, (25021/250000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨39, false, (19133174031/25000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨24, false, (237746697057/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (29617/62500)⟩, ⟨345, true, (173857/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (63416948193/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 40, 41, 42, 45, 51, 55, 63, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [16, 62, 63, 0, 6, 37, 87], ⟨17, true, (5841/40000)⟩⟩, ⟨.polynomial 0, [5, 90, 81], ⟨25, true, (46619/125000)⟩⟩, ⟨.polynomial 75, [92, 88, 22], ⟨48, true, (327727/1000000)⟩⟩, ⟨.polynomial 76, [92, 4, 68], ⟨56, true, (81327/250000)⟩⟩, ⟨.polynomial 1, [55, 0, 90], ⟨568, false, (437701/1000000)⟩⟩, ⟨.polynomial 77, [11, 91, 69], ⟨18, true, (20073/62500)⟩⟩, ⟨.polynomial 78, [21, 87, 9], ⟨235, true, (77941/200000)⟩⟩, ⟨.polynomial 79, [22, 86, 79], ⟨237, true, (311829/1000000)⟩⟩]
def state14 : List Endpoint := [⟨237, true, (311829/1000000)⟩, ⟨235, true, (77941/200000)⟩, ⟨18, true, (20073/62500)⟩, ⟨568, false, (437701/1000000)⟩, ⟨56, true, (81327/250000)⟩, ⟨48, true, (327727/1000000)⟩, ⟨25, true, (46619/125000)⟩, ⟨17, true, (5841/40000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [23, 18, 79], ⟨239, true, (76711/200000)⟩⟩, ⟨.polynomial 3, [92, 90, 21], ⟨245, true, (18749/50000)⟩⟩, ⟨.polynomial 81, [93, 89, 17], ⟨247, true, (316311/1000000)⟩⟩, ⟨.polynomial 82, [92, 24, 30], ⟨258, true, (5941/12500)⟩⟩, ⟨.polynomial 83, [38, 82, 51], ⟨359, true, (75379/200000)⟩⟩, ⟨.polynomial 84, [86, 85, 36], ⟨137, true, (19281/62500)⟩⟩, ⟨.polynomial 85, [87, 23, 78], ⟨138, true, (19229/62500)⟩⟩, ⟨.polynomial 86, [88, 86, 32], ⟨139, true, (46283/125000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (46283/125000)⟩, ⟨138, true, (19229/62500)⟩, ⟨137, true, (19281/62500)⟩, ⟨359, true, (75379/200000)⟩, ⟨258, true, (5941/12500)⟩, ⟨247, true, (316311/1000000)⟩, ⟨245, true, (18749/50000)⟩, ⟨239, true, (76711/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [24, 86, 78], ⟨389, true, (7397/20000)⟩⟩, ⟨.polynomial 87, [42, 84, 38], ⟨145, true, (162459/500000)⟩⟩, ⟨.polynomial 88, [25, 56, 81], ⟨469, true, (162977/500000)⟩⟩, ⟨.polynomial 89, [40, 84, 42], ⟨156, true, (64243/200000)⟩⟩, ⟨.polynomial 90, [51, 38, 82], ⟨189, true, (372471/1000000)⟩⟩, ⟨.polynomial 91, [21, 84, 83], ⟨689, true, (326771/1000000)⟩⟩, ⟨.polynomial 92, [116, 110, 20, 113, 78], ⟨28, true, (67691/500000)⟩⟩, ⟨.polynomial 9, [111, 110, 55, 17, 73], ⟨15, true, (17871/125000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (17871/125000)⟩, ⟨28, true, (67691/500000)⟩, ⟨689, true, (326771/1000000)⟩, ⟨189, true, (372471/1000000)⟩, ⟨156, true, (64243/200000)⟩, ⟨469, true, (162977/500000)⟩, ⟨145, true, (162459/500000)⟩, ⟨389, true, (7397/20000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 12, [101, 9, 99, 98, 54], ⟨358, true, (171993/1000000)⟩⟩, ⟨.polynomial 16, [101, 94, 100, 7, 54], ⟨148, true, (242769/1000000)⟩⟩, ⟨.polynomial 93, [101, 94, 62, 95, 55], ⟨489, true, (147701/1000000)⟩⟩, ⟨.polynomial 17, [119, 107, 116, 20, 87], ⟨357, true, (193951/1000000)⟩⟩, ⟨.polynomial 19, [117, 16, 116, 108, 88], ⟨578, true, (104633/500000)⟩⟩, ⟨.polynomial 20, [5, 1, 118, 103, 85], ⟨157, true, (13961/125000)⟩⟩, ⟨.polynomial 94, [26, 94, 116, 10, 25], ⟨16, true, (137369/1000000)⟩⟩, ⟨.polynomial 95, [27, 9, 117, 66, 26], ⟨69, true, (303647/1000000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (303647/1000000)⟩, ⟨16, true, (137369/1000000)⟩, ⟨157, true, (13961/125000)⟩, ⟨578, true, (104633/500000)⟩, ⟨357, true, (193951/1000000)⟩, ⟨489, true, (147701/1000000)⟩, ⟨148, true, (242769/1000000)⟩, ⟨358, true, (171993/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 96, [65, 112, 121, 21, 43], ⟨457, true, (67339/500000)⟩⟩, ⟨.polynomial 24, [5, 95, 103, 4, 55], ⟨579, true, (114163/1000000)⟩⟩, ⟨.polynomial 97, [11, 17, 119, 118, 81], ⟨38, true, (27681/200000)⟩⟩, ⟨.polynomial 27, [26, 97, 113, 105, 79], ⟨279, true, (191509/1000000)⟩⟩, ⟨.polynomial 28, [118, 98, 0, 9, 83], ⟨479, true, (56049/500000)⟩⟩, ⟨.polynomial 98, [21, 99, 107, 16, 81], ⟨179, true, (132003/1000000)⟩⟩, ⟨.polynomial 99, [122, 6, 21, 43, 29, 124, 85], ⟨36, true, (65987/500000)⟩⟩, ⟨.polynomial 100, [118, 124, 102, 16, 3, 125, 66], ⟨269, true, (45047/250000)⟩⟩]
def state18 : List Endpoint := [⟨269, true, (45047/250000)⟩, ⟨36, true, (65987/500000)⟩, ⟨179, true, (132003/1000000)⟩, ⟨479, true, (56049/500000)⟩, ⟨279, true, (191509/1000000)⟩, ⟨38, true, (27681/200000)⟩, ⟨579, true, (114163/1000000)⟩, ⟨457, true, (67339/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨269, true, (45047/250000)⟩, ⟨36, true, (65987/500000)⟩, ⟨179, true, (132003/1000000)⟩, ⟨479, true, (56049/500000)⟩, ⟨279, true, (191509/1000000)⟩, ⟨38, true, (27681/200000)⟩, ⟨579, true, (114163/1000000)⟩, ⟨457, true, (67339/500000)⟩, ⟨69, true, (303647/1000000)⟩, ⟨16, true, (137369/1000000)⟩, ⟨157, true, (13961/125000)⟩, ⟨357, true, (193951/1000000)⟩, ⟨148, true, (242769/1000000)⟩, ⟨358, true, (171993/1000000)⟩, ⟨15, true, (17871/125000)⟩, ⟨689, true, (326771/1000000)⟩, ⟨469, true, (162977/500000)⟩, ⟨389, true, (7397/20000)⟩, ⟨139, true, (46283/125000)⟩, ⟨137, true, (19281/62500)⟩, ⟨359, true, (75379/200000)⟩, ⟨247, true, (316311/1000000)⟩, ⟨245, true, (18749/50000)⟩, ⟨239, true, (76711/200000)⟩, ⟨237, true, (311829/1000000)⟩, ⟨235, true, (77941/200000)⟩, ⟨18, true, (20073/62500)⟩, ⟨568, false, (437701/1000000)⟩, ⟨56, true, (81327/250000)⟩, ⟨48, true, (327727/1000000)⟩, ⟨25, true, (46619/125000)⟩, ⟨17, true, (5841/40000)⟩, ⟨678, true, (140771/1000000)⟩, ⟨67, true, (34827/250000)⟩, ⟨278, false, (517219/1000000)⟩, ⟨27, true, (23369/125000)⟩, ⟨26, true, (30673/250000)⟩, ⟨467, true, (130311/1000000)⟩, ⟨368, true, (1901/15625)⟩, ⟨56, false, (222221/500000)⟩, ⟨236, true, (125829/1000000)⟩, ⟨468, true, (141727/1000000)⟩, ⟨167, true, (1914/15625)⟩, ⟨478, true, (35561/250000)⟩, ⟨78, false, (526909/1000000)⟩, ⟨37, false, (513789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (162551/1000000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨39, false, (19133174031/25000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨24, false, (237746697057/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (29617/62500)⟩, ⟨345, true, (173857/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 21, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 49, 54, 55, 60, 63, 64, 67, 68, 69, 74, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [73, 5, 80, 95, 11, 93, 44], ⟨356, true, (5661/31250)⟩⟩, ⟨.polynomial 102, [83, 37, 15, 41, 48, 90, 65], ⟨126, true, (143141/1000000)⟩⟩, ⟨.polynomial 103, [30, 19, 95, 22, 97, 81, 64], ⟨568, true, (287339/1000000)⟩⟩, ⟨.polynomial 37, [73, 87, 20, 78, 81, 15, 53], ⟨378, true, (192051/1000000)⟩⟩, ⟨.polynomial 104, [95, 20, 21, 94, 27, 45, 59], ⟨346, true, (143787/1000000)⟩⟩, ⟨.polynomial 39, [31, 8, 97, 80, 99, 48, 53], ⟨47, true, (86279/500000)⟩⟩, ⟨.polynomial 105, [83, 25, 19, 81, 89, 16, 52], ⟨178, true, (7199/40000)⟩⟩, ⟨.polynomial 106, [107, 4, 32, 100, 37, 45, 71], ⟨268, true, (131139/1000000)⟩⟩]
def state19 : List Endpoint := [⟨268, true, (131139/1000000)⟩, ⟨178, true, (7199/40000)⟩, ⟨47, true, (86279/500000)⟩, ⟨346, true, (143787/1000000)⟩, ⟨378, true, (192051/1000000)⟩, ⟨568, true, (287339/1000000)⟩, ⟨126, true, (143141/1000000)⟩, ⟨356, true, (5661/31250)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [36, 78, 101, 14, 103, 79, 35], ⟨79, true, (3763/15625)⟩⟩, ⟨.polynomial 46, [10, 42, 89], ⟨37, true, (182141/500000)⟩⟩, ⟨.polynomial 47, [4, 106, 17], ⟨45, true, (100059/250000)⟩⟩, ⟨.polynomial 107, [39, 104, 8], ⟨58, true, (705647/1000000)⟩⟩, ⟨.polynomial 50, [21, 105, 84], ⟨18, true, (323369/1000000)⟩⟩, ⟨.polynomial 108, [106, 21, 28], ⟨89, true, (361709/500000)⟩⟩, ⟨.polynomial 108, [107, 72, 29], ⟨69, false, (218119/500000)⟩⟩, ⟨.polynomial 109, [6, 73, 85], ⟨78, false, (522177/1000000)⟩⟩]
def state20 : List Endpoint := [⟨78, false, (522177/1000000)⟩, ⟨69, false, (218119/500000)⟩, ⟨89, true, (361709/500000)⟩, ⟨18, true, (323369/1000000)⟩, ⟨58, true, (705647/1000000)⟩, ⟨45, true, (100059/250000)⟩, ⟨37, true, (182141/500000)⟩, ⟨79, true, (3763/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 52, [56, 105, 15], ⟨235, true, (399981/1000000)⟩⟩, ⟨.polynomial 55, [105, 21, 23], ⟨259, true, (24917/62500)⟩⟩, ⟨.polynomial 57, [29, 96, 24], ⟨359, true, (200557/500000)⟩⟩, ⟨.polynomial 59, [15, 97, 89], ⟨389, true, (378051/1000000)⟩⟩, ⟨.polynomial 60, [27, 95, 30], ⟨145, true, (169683/500000)⟩⟩, ⟨.polynomial 62, [58, 24, 92], ⟨469, true, (335409/1000000)⟩⟩, ⟨.polynomial 63, [32, 95, 64], ⟨156, true, (20449/62500)⟩⟩, ⟨.polynomial 64, [96, 29, 94], ⟨569, true, (300163/1000000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (300163/1000000)⟩, ⟨156, true, (20449/62500)⟩, ⟨469, true, (335409/1000000)⟩, ⟨145, true, (169683/500000)⟩, ⟨389, true, (378051/1000000)⟩, ⟨359, true, (200557/500000)⟩, ⟨259, true, (24917/62500)⟩, ⟨235, true, (399981/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [17, 26, 94], ⟨189, true, (202489/500000)⟩⟩, ⟨.polynomial 67, [54, 94], ⟨248, true, (87699/500000)⟩⟩, ⟨.polynomial 70, [8, 94], ⟨59, true, (49041/250000)⟩⟩, ⟨.polynomial 71, [8, 79], ⟨589, true, (195939/1000000)⟩⟩, ⟨.polynomial 73, [7], ⟨134, false, (330317/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [97, 117, 125, 64, 127, 12], ⟨357, true, (19579/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [98, 118, 126, 65, 19, 52], ⟨457, true, (6937/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [99, 119, 127, 66, 60, 5, 108], ⟨478, true, (29951/200000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (29951/200000)⟩, ⟨457, true, (6937/50000)⟩, ⟨357, true, (19579/100000)⟩, ⟨134, false, (330317/500000)⟩, ⟨589, true, (195939/1000000)⟩, ⟨59, true, (49041/250000)⟩, ⟨248, true, (87699/500000)⟩, ⟨189, true, (202489/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨478, true, (29951/200000)⟩, ⟨457, true, (6937/50000)⟩, ⟨357, true, (19579/100000)⟩, ⟨134, false, (330317/500000)⟩, ⟨589, true, (195939/1000000)⟩, ⟨59, true, (49041/250000)⟩, ⟨189, true, (202489/500000)⟩, ⟨569, true, (300163/1000000)⟩, ⟨156, true, (20449/62500)⟩, ⟨469, true, (335409/1000000)⟩, ⟨389, true, (378051/1000000)⟩, ⟨78, false, (522177/1000000)⟩, ⟨69, false, (218119/500000)⟩, ⟨89, true, (361709/500000)⟩, ⟨18, true, (323369/1000000)⟩, ⟨58, true, (705647/1000000)⟩, ⟨45, true, (100059/250000)⟩, ⟨37, true, (182141/500000)⟩, ⟨79, true, (3763/15625)⟩, ⟨268, true, (131139/1000000)⟩, ⟨178, true, (7199/40000)⟩, ⟨47, true, (86279/500000)⟩, ⟨346, true, (143787/1000000)⟩, ⟨568, true, (287339/1000000)⟩, ⟨126, true, (143141/1000000)⟩, ⟨356, true, (5661/31250)⟩, ⟨269, true, (45047/250000)⟩, ⟨36, true, (65987/500000)⟩, ⟨479, true, (56049/500000)⟩, ⟨279, true, (191509/1000000)⟩, ⟨38, true, (27681/200000)⟩, ⟨69, true, (303647/1000000)⟩, ⟨15, true, (17871/125000)⟩, ⟨689, true, (326771/1000000)⟩, ⟨139, true, (46283/125000)⟩, ⟨137, true, (19281/62500)⟩, ⟨247, true, (316311/1000000)⟩, ⟨237, true, (311829/1000000)⟩, ⟨56, true, (81327/250000)⟩, ⟨48, true, (327727/1000000)⟩, ⟨25, true, (46619/125000)⟩, ⟨17, true, (5841/40000)⟩, ⟨678, true, (140771/1000000)⟩, ⟨67, true, (34827/250000)⟩, ⟨278, false, (517219/1000000)⟩, ⟨56, false, (222221/500000)⟩, ⟨37, false, (513789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (173857/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 37, 40, 46, 47, 50, 51, 53, 56, 60, 61, 62, 63, 64, 65, 66, 71, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 125, 126, 128, 129, 130, 131, 132] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [64, 22, 92, 27, 41, 35, 73], ⟨167, true, (26921/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 3, 92, 18, 33, 81], ⟨157, true, (56003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [48, 80, 45, 29, 41, 83, 2], ⟨468, true, (30013/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 74, 46, 94, 42, 78, 0], ⟨478, true, (154057/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [63, 27, 93, 42, 94, 76, 10], ⟨169, true, (5289/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [64, 28, 94, 43, 63, 9], ⟨689, false, (208207/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 48, 95, 49, 101, 43, 94], ⟨236, true, (131973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [65, 40, 38, 96, 66, 12], ⟨56, false, (414927/1000000)⟩⟩]
def state23 : List Endpoint := [⟨56, false, (414927/1000000)⟩, ⟨236, true, (131973/1000000)⟩, ⟨689, false, (208207/500000)⟩, ⟨169, true, (5289/25000)⟩, ⟨478, true, (154057/1000000)⟩, ⟨468, true, (30013/200000)⟩, ⟨157, true, (56003/500000)⟩, ⟨167, true, (26921/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [66, 41, 39, 97, 24, 83, 82], ⟨456, true, (210283/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [67, 42, 40, 98, 24, 13], ⟨568, true, (290659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 19, 36, 97, 98, 91, 20], ⟨368, true, (15573/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 39, 40, 47, 99, 92, 21], ⟨378, true, (100213/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [68, 82, 31, 36, 48, 85, 8], ⟨467, true, (4281/31250)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [57, 55, 32, 97, 107, 54, 27], ⟨16, true, (73933/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [68, 22, 93, 39, 109, 54, 108], ⟨26, true, (62257/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [69, 13, 50, 17, 110, 55, 109], ⟨27, true, (98769/500000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (98769/500000)⟩, ⟨26, true, (62257/500000)⟩, ⟨16, true, (73933/500000)⟩, ⟨467, true, (4281/31250)⟩, ⟨378, true, (100213/500000)⟩, ⟨368, true, (15573/125000)⟩, ⟨568, true, (290659/1000000)⟩, ⟨456, true, (210283/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [68, 84, 92, 4, 50, 22], ⟨179, true, (6889/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 15, 90, 18, 109, 55, 3], ⟨67, true, (148531/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 1, 46, 91, 57, 32, 31], ⟨78, true, (49403/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 2, 47, 92, 16, 89, 52], ⟨678, true, (74633/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [14, 88, 89, 0, 6, 34, 110], ⟨17, true, (156703/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [15, 89, 90, 1, 110, 33], ⟨67, false, (110307/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [16, 90, 91, 2, 16], ⟨678, false, (115207/500000)⟩⟩, ⟨.polynomial 0, [7, 114, 108], ⟨25, true, (191769/500000)⟩⟩]
def state25 : List Endpoint := [⟨25, true, (191769/500000)⟩, ⟨678, false, (115207/500000)⟩, ⟨67, false, (110307/500000)⟩, ⟨17, true, (156703/1000000)⟩, ⟨678, true, (74633/500000)⟩, ⟨78, true, (49403/125000)⟩, ⟨67, true, (148531/1000000)⟩, ⟨179, true, (6889/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 110, [45, 115, 25], ⟨45, true, (202149/500000)⟩⟩, ⟨.polynomial 75, [117, 114, 22], ⟨48, true, (67213/200000)⟩⟩, ⟨.polynomial 76, [117, 8, 97], ⟨56, true, (334531/1000000)⟩⟩, ⟨.polynomial 76, [19, 9, 98], ⟨57, false, (43349/250000)⟩⟩, ⟨.polynomial 1, [1, 117, 18], ⟨58, true, (71819/100000)⟩⟩, ⟨.polynomial 1, [88, 2, 118], ⟨568, false, (214239/500000)⟩⟩, ⟨.polynomial 77, [16, 119, 100], ⟨18, true, (166933/500000)⟩⟩, ⟨.polynomial 111, [12, 49, 99], ⟨89, true, (22783/31250)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (22783/31250)⟩, ⟨18, true, (166933/500000)⟩, ⟨568, false, (214239/500000)⟩, ⟨58, true, (71819/100000)⟩, ⟨57, false, (43349/250000)⟩, ⟨56, true, (334531/1000000)⟩, ⟨48, true, (67213/200000)⟩, ⟨45, true, (202149/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨89, true, (22783/31250)⟩, ⟨18, true, (166933/500000)⟩, ⟨568, false, (214239/500000)⟩, ⟨58, true, (71819/100000)⟩, ⟨57, false, (43349/250000)⟩, ⟨56, true, (334531/1000000)⟩, ⟨48, true, (67213/200000)⟩, ⟨45, true, (202149/500000)⟩, ⟨25, true, (191769/500000)⟩, ⟨678, false, (115207/500000)⟩, ⟨67, false, (110307/500000)⟩, ⟨17, true, (156703/1000000)⟩, ⟨678, true, (74633/500000)⟩, ⟨78, true, (49403/125000)⟩, ⟨67, true, (148531/1000000)⟩, ⟨179, true, (6889/50000)⟩, ⟨27, true, (98769/500000)⟩, ⟨26, true, (62257/500000)⟩, ⟨16, true, (73933/500000)⟩, ⟨467, true, (4281/31250)⟩, ⟨378, true, (100213/500000)⟩, ⟨368, true, (15573/125000)⟩, ⟨456, true, (210283/1000000)⟩, ⟨56, false, (414927/1000000)⟩, ⟨236, true, (131973/1000000)⟩, ⟨689, false, (208207/500000)⟩, ⟨169, true, (5289/25000)⟩, ⟨478, true, (154057/1000000)⟩, ⟨468, true, (30013/200000)⟩, ⟨157, true, (56003/500000)⟩, ⟨167, true, (26921/200000)⟩, ⟨134, false, (330317/500000)⟩, ⟨59, true, (49041/250000)⟩, ⟨569, true, (300163/1000000)⟩, ⟨78, false, (522177/1000000)⟩, ⟨69, false, (218119/500000)⟩, ⟨79, true, (3763/15625)⟩, ⟨178, true, (7199/40000)⟩, ⟨356, true, (5661/31250)⟩, ⟨269, true, (45047/250000)⟩, ⟨36, true, (65987/500000)⟩, ⟨479, true, (56049/500000)⟩, ⟨38, true, (27681/200000)⟩, ⟨278, false, (517219/1000000)⟩, ⟨37, false, (513789/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (173857/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 37, 39, 43, 44, 50, 52, 57, 58, 59, 60, 62, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 78, [24, 84, 38], ⟨235, true, (3249/8000)⟩⟩, ⟨.polynomial 79, [25, 83, 77], ⟨237, true, (317973/1000000)⟩⟩, ⟨.polynomial 80, [26, 41, 77], ⟨239, true, (405161/1000000)⟩⟩, ⟨.polynomial 3, [88, 87, 25], ⟨245, true, (396283/1000000)⟩⟩, ⟨.polynomial 81, [89, 86, 23], ⟨247, true, (20187/62500)⟩⟩, ⟨.polynomial 84, [82, 81, 35], ⟨137, true, (64121/200000)⟩⟩, ⟨.polynomial 85, [83, 27, 74], ⟨138, true, (38823/125000)⟩⟩, ⟨.polynomial 86, [84, 82, 33], ⟨139, true, (9939/25000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (9939/25000)⟩, ⟨138, true, (38823/125000)⟩, ⟨137, true, (64121/200000)⟩, ⟨247, true, (20187/62500)⟩, ⟨245, true, (396283/1000000)⟩, ⟨239, true, (405161/1000000)⟩, ⟨237, true, (317973/1000000)⟩, ⟨235, true, (3249/8000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [28, 82, 74], ⟨389, true, (193213/500000)⟩⟩, ⟨.polynomial 88, [28, 50, 76], ⟨469, true, (34209/100000)⟩⟩, ⟨.polynomial 89, [39, 79, 40], ⟨156, true, (339611/1000000)⟩⟩, ⟨.polynomial 90, [48, 26, 77], ⟨189, true, (82151/200000)⟩⟩, ⟨.polynomial 91, [24, 79, 78], ⟨689, true, (167633/500000)⟩⟩, ⟨.polynomial 92, [106, 16, 21, 55, 74], ⟨28, true, (72551/500000)⟩⟩, ⟨.polynomial 112, [19, 14, 46, 101, 71], ⟨69, true, (306229/1000000)⟩⟩, ⟨.polynomial 12, [95, 8, 94, 93, 46], ⟨358, true, (22429/125000)⟩⟩]
def state28 : List Endpoint := [⟨358, true, (22429/125000)⟩, ⟨69, true, (306229/1000000)⟩, ⟨28, true, (72551/500000)⟩, ⟨689, true, (167633/500000)⟩, ⟨189, true, (82151/200000)⟩, ⟨156, true, (339611/1000000)⟩, ⟨469, true, (34209/100000)⟩, ⟨389, true, (193213/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 18, [23, 99, 105, 12, 81], ⟨457, true, (1791/12500)⟩⟩, ⟨.polynomial 113, [34, 84, 2, 99, 27], ⟨269, true, (9079/50000)⟩⟩, ⟨.polynomial 114, [35, 5, 105, 0, 53], ⟨268, true, (33601/250000)⟩⟩, ⟨.polynomial 115, [59, 88, 24, 95, 29], ⟨356, true, (39331/200000)⟩⟩, ⟨.polynomial 95, [25, 7, 107, 53, 22], ⟨69, true, (163453/500000)⟩⟩, ⟨.polynomial 95, [26, 8, 108, 54, 56], ⟨568, true, (32109/100000)⟩⟩, ⟨.polynomial 116, [104, 9, 3, 89, 31], ⟨269, true, (2962/15625)⟩⟩, ⟨.polynomial 117, [112, 35, 36, 92, 33], ⟨578, true, (22953/100000)⟩⟩]
def state29 : List Endpoint := [⟨578, true, (22953/100000)⟩, ⟨269, true, (2962/15625)⟩, ⟨568, true, (32109/100000)⟩, ⟨69, true, (163453/500000)⟩, ⟨356, true, (39331/200000)⟩, ⟨268, true, (33601/250000)⟩, ⟨269, true, (9079/50000)⟩, ⟨457, true, (1791/12500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 118, [113, 91, 60, 93, 34], ⟨579, true, (140727/1000000)⟩⟩, ⟨.polynomial 119, [44, 91, 52, 92, 34], ⟨479, true, (117473/1000000)⟩⟩, ⟨.polynomial 97, [12, 17, 26, 112, 79], ⟨38, true, (37397/250000)⟩⟩, ⟨.polynomial 120, [4, 93, 108, 94, 52], ⟨279, true, (49333/250000)⟩⟩, ⟨.polynomial 98, [20, 94, 102, 16, 78], ⟨179, true, (71829/500000)⟩⟩, ⟨.polynomial 99, [115, 8, 20, 46, 26, 116, 82], ⟨36, true, (140319/1000000)⟩⟩, ⟨.polynomial 100, [112, 30, 97, 16, 2, 117, 64], ⟨269, true, (11927/62500)⟩⟩, ⟨.polynomial 104, [117, 21, 22, 116, 28, 59, 84], ⟨346, true, (77619/500000)⟩⟩]
def state30 : List Endpoint := [⟨346, true, (77619/500000)⟩, ⟨269, true, (11927/62500)⟩, ⟨36, true, (140319/1000000)⟩, ⟨179, true, (71829/500000)⟩, ⟨279, true, (49333/250000)⟩, ⟨38, true, (37397/250000)⟩, ⟨479, true, (117473/1000000)⟩, ⟨579, true, (140727/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 39, [33, 6, 32, 103, 120, 59, 78], ⟨47, true, (3681/20000)⟩⟩, ⟨.polynomial 121, [34, 8, 21, 122, 121, 9, 89], ⟨157, true, (2489/20000)⟩⟩, ⟨.polynomial 40, [121, 9, 21, 123, 34, 103, 69], ⟨578, true, (2569/10000)⟩⟩, ⟨.polynomial 122, [128, 24, 34, 53, 43, 112, 96], ⟨126, true, (30819/200000)⟩⟩, ⟨.polynomial 105, [109, 30, 20, 107, 115, 2, 81], ⟨178, true, (37959/200000)⟩⟩, ⟨.polynomial 106, [130, 15, 36, 124, 45, 58, 98], ⟨268, true, (139701/1000000)⟩⟩, ⟨.polynomial 123, [45, 104, 111, 74, 44, 13, 95], ⟨479, true, (62669/500000)⟩⟩, ⟨.polynomial 44, [44, 105, 126, 14, 42, 106, 41], ⟨79, true, (129517/500000)⟩⟩]
def state31 : List Endpoint := [⟨79, true, (129517/500000)⟩, ⟨479, true, (62669/500000)⟩, ⟨268, true, (139701/1000000)⟩, ⟨178, true, (37959/200000)⟩, ⟨126, true, (30819/200000)⟩, ⟨578, true, (2569/10000)⟩, ⟨157, true, (2489/20000)⟩, ⟨47, true, (3681/20000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨79, true, (129517/500000)⟩, ⟨479, true, (62669/500000)⟩, ⟨268, true, (139701/1000000)⟩, ⟨178, true, (37959/200000)⟩, ⟨126, true, (30819/200000)⟩, ⟨578, true, (2569/10000)⟩, ⟨157, true, (2489/20000)⟩, ⟨47, true, (3681/20000)⟩, ⟨346, true, (77619/500000)⟩, ⟨269, true, (11927/62500)⟩, ⟨36, true, (140319/1000000)⟩, ⟨179, true, (71829/500000)⟩, ⟨279, true, (49333/250000)⟩, ⟨38, true, (37397/250000)⟩, ⟨579, true, (140727/1000000)⟩, ⟨568, true, (32109/100000)⟩, ⟨69, true, (163453/500000)⟩, ⟨356, true, (39331/200000)⟩, ⟨457, true, (1791/12500)⟩, ⟨689, true, (167633/500000)⟩, ⟨389, true, (193213/500000)⟩, ⟨139, true, (9939/25000)⟩, ⟨137, true, (64121/200000)⟩, ⟨247, true, (20187/62500)⟩, ⟨245, true, (396283/1000000)⟩, ⟨237, true, (317973/1000000)⟩, ⟨18, true, (166933/500000)⟩, ⟨568, false, (214239/500000)⟩, ⟨57, false, (43349/250000)⟩, ⟨56, true, (334531/1000000)⟩, ⟨48, true, (67213/200000)⟩, ⟨25, true, (191769/500000)⟩, ⟨17, true, (156703/1000000)⟩, ⟨678, true, (74633/500000)⟩, ⟨67, true, (148531/1000000)⟩, ⟨27, true, (98769/500000)⟩, ⟨467, true, (4281/31250)⟩, ⟨56, false, (414927/1000000)⟩, ⟨236, true, (131973/1000000)⟩, ⟨689, false, (208207/500000)⟩, ⟨478, true, (154057/1000000)⟩, ⟨167, true, (26921/200000)⟩, ⟨278, false, (517219/1000000)⟩, ⟨37, false, (513789/1000000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨358, false, (4855293027/12500000000)⟩, ⟨135, false, (826143/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨29, false, (386467697567/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨25, false, (519639072647/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (173857/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 20, 23, 27, 31, 32, 34, 35, 36, 38, 41, 42, 44, 45, 46, 48, 51, 52, 54, 56, 59, 63, 64, 65, 67, 70, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [7, 86, 18], ⟨45, true, (42033/100000)⟩⟩, ⟨.polynomial 124, [29, 1, 15], ⟨59, true, (45273/200000)⟩⟩, ⟨.polynomial 108, [86, 18, 21], ⟨89, true, (188793/250000)⟩⟩, ⟨.polynomial 108, [87, 57, 22], ⟨69, false, (427743/1000000)⟩⟩, ⟨.polynomial 109, [4, 58, 68], ⟨78, false, (20159/40000)⟩⟩, ⟨.polynomial 52, [43, 86, 22], ⟨235, true, (105407/250000)⟩⟩, ⟨.polynomial 60, [24, 75, 12], ⟨145, true, (36073/100000)⟩⟩, ⟨.polynomial 62, [43, 8, 72], ⟨469, true, (35533/100000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (35533/100000)⟩, ⟨145, true, (36073/100000)⟩, ⟨235, true, (105407/250000)⟩, ⟨78, false, (20159/40000)⟩, ⟨69, false, (427743/1000000)⟩, ⟨89, true, (188793/250000)⟩, ⟨59, true, (45273/200000)⟩, ⟨45, true, (42033/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [14, 75, 49], ⟨156, true, (70411/200000)⟩⟩, ⟨.polynomial 64, [76, 23, 74], ⟨569, true, (326727/1000000)⟩⟩, ⟨.polynomial 125, [25, 0, 49], ⟨589, true, (231403/1000000)⟩⟩, ⟨.polynomial 65, [14, 22, 75], ⟨189, true, (426453/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨134, false, (63927/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 93, 99, 48, 101, 7], ⟨357, true, (12479/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [77, 94, 100, 49, 13, 38], ⟨457, true, (146149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [75, 23, 102, 25, 47, 37, 84], ⟨167, true, (17463/125000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (17463/125000)⟩, ⟨457, true, (146149/1000000)⟩, ⟨357, true, (12479/62500)⟩, ⟨134, false, (63927/100000)⟩, ⟨189, true, (426453/1000000)⟩, ⟨589, true, (231403/1000000)⟩, ⟨569, true, (326727/1000000)⟩, ⟨156, true, (70411/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [59, 90, 50, 26, 46, 93, 56], ⟨468, true, (153671/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 84, 51, 103, 47, 88, 0], ⟨478, true, (80539/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [55, 85, 52, 104, 102, 45], ⟨678, false, (215559/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,8, true⟩, [74, 34, 103, 48, 77, 68], ⟨368, false, (41853/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [75, 35, 104, 49, 105, 88, 8], ⟨169, true, (111657/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [76, 36, 105, 50, 75, 10], ⟨689, false, (201669/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [17, 55, 106, 56, 112, 47, 105], ⟨236, true, (67257/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,2, true⟩, [77, 42, 39, 107, 85, 84], ⟨26, false, (207957/1000000)⟩⟩]
def state34 : List Endpoint := [⟨26, false, (207957/1000000)⟩, ⟨236, true, (67257/500000)⟩, ⟨689, false, (201669/500000)⟩, ⟨169, true, (111657/500000)⟩, ⟨368, false, (41853/200000)⟩, ⟨678, false, (215559/1000000)⟩, ⟨478, true, (80539/500000)⟩, ⟨468, true, (153671/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [78, 43, 40, 108, 79, 22], ⟨56, false, (8063/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [79, 44, 41, 109, 24, 96, 95], ⟨456, true, (110601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [79, 18, 35, 108, 109, 103, 46], ⟨368, true, (15689/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [80, 28, 39, 50, 110, 104, 47], ⟨378, true, (102959/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [80, 94, 30, 32, 51, 97, 10], ⟨467, true, (8783/62500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [71, 62, 31, 108, 118, 61, 55], ⟨16, true, (30703/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [80, 21, 105, 47, 120, 61, 119], ⟨26, true, (62853/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [81, 37, 53, 17, 121, 62, 120], ⟨27, true, (823/4000)⟩⟩]
def state35 : List Endpoint := [⟨27, true, (823/4000)⟩, ⟨26, true, (62853/500000)⟩, ⟨16, true, (30703/200000)⟩, ⟨467, true, (8783/62500)⟩, ⟨378, true, (102959/500000)⟩, ⟨368, true, (15689/125000)⟩, ⟨456, true, (110601/500000)⟩, ⟨56, false, (8063/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨27, true, (823/4000)⟩, ⟨26, true, (62853/500000)⟩, ⟨16, true, (30703/200000)⟩, ⟨467, true, (8783/62500)⟩, ⟨378, true, (102959/500000)⟩, ⟨368, true, (15689/125000)⟩, ⟨456, true, (110601/500000)⟩, ⟨56, false, (8063/20000)⟩, ⟨26, false, (207957/1000000)⟩, ⟨236, true, (67257/500000)⟩, ⟨689, false, (201669/500000)⟩, ⟨169, true, (111657/500000)⟩, ⟨368, false, (41853/200000)⟩, ⟨678, false, (215559/1000000)⟩, ⟨478, true, (80539/500000)⟩, ⟨468, true, (153671/1000000)⟩, ⟨167, true, (17463/125000)⟩, ⟨457, true, (146149/1000000)⟩, ⟨134, false, (63927/100000)⟩, ⟨189, true, (426453/1000000)⟩, ⟨569, true, (326727/1000000)⟩, ⟨69, false, (427743/1000000)⟩, ⟨89, true, (188793/250000)⟩, ⟨79, true, (129517/500000)⟩, ⟨479, true, (62669/500000)⟩, ⟨268, true, (139701/1000000)⟩, ⟨178, true, (37959/200000)⟩, ⟨578, true, (2569/10000)⟩, ⟨157, true, (2489/20000)⟩, ⟨47, true, (3681/20000)⟩, ⟨36, true, (140319/1000000)⟩, ⟨38, true, (37397/250000)⟩, ⟨69, true, (163453/500000)⟩, ⟨356, true, (39331/200000)⟩, ⟨689, true, (167633/500000)⟩, ⟨139, true, (9939/25000)⟩, ⟨18, true, (166933/500000)⟩, ⟨56, true, (334531/1000000)⟩, ⟨48, true, (67213/200000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨389, false, (32704790617/62500000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (173857/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 28, 29, 32, 33, 34, 35, 37, 38, 39, 42, 45, 48, 49, 51, 53, 58, 61, 62, 76, 77, 78, 79, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [43, 55, 63, 4, 35, 19], ⟨179, true, (9153/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 29, 61, 18, 79, 38, 3], ⟨67, true, (152503/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 1, 26, 62, 40, 38, 24], ⟨78, true, (408949/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 2, 27, 63, 18, 60, 37], ⟨678, true, (152711/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [14, 59, 60, 0, 6, 40, 80], ⟨17, true, (162491/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [15, 60, 61, 1, 80, 26], ⟨67, false, (104523/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 61, 62, 2, 63, 45], ⟨178, false, (66767/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 62, 63, 3, 18, 26], ⟨179, true, (7491/50000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (7491/50000)⟩, ⟨178, false, (66767/200000)⟩, ⟨67, false, (104523/500000)⟩, ⟨17, true, (162491/1000000)⟩, ⟨678, true, (152711/1000000)⟩, ⟨78, true, (408949/1000000)⟩, ⟨67, true, (152503/1000000)⟩, ⟨179, true, (9153/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 0, [8, 85, 79], ⟨25, true, (1567/4000)⟩⟩, ⟨.polynomial 126, [39, 7, 74], ⟨37, true, (192911/500000)⟩⟩, ⟨.polynomial 110, [39, 87, 27], ⟨45, true, (423199/1000000)⟩⟩, ⟨.polynomial 75, [89, 86, 26], ⟨48, true, (339671/1000000)⟩⟩, ⟨.polynomial 76, [89, 10, 70], ⟨56, true, (338503/1000000)⟩⟩, ⟨.polynomial 76, [20, 11, 71], ⟨57, false, (157647/1000000)⟩⟩, ⟨.polynomial 1, [62, 1, 89], ⟨568, false, (212253/500000)⟩⟩, ⟨.polynomial 127, [92, 12, 42], ⟨58, true, (758849/1000000)⟩⟩]
def state37 : List Endpoint := [⟨58, true, (758849/1000000)⟩, ⟨568, false, (212253/500000)⟩, ⟨57, false, (157647/1000000)⟩, ⟨56, true, (338503/1000000)⟩, ⟨48, true, (339671/1000000)⟩, ⟨45, true, (423199/1000000)⟩, ⟨37, true, (192911/500000)⟩, ⟨25, true, (1567/4000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 127, [64, 93, 13], ⟨578, false, (17703/50000)⟩⟩, ⟨.polynomial 77, [19, 92, 74], ⟨18, true, (67903/200000)⟩⟩, ⟨.polynomial 111, [15, 41, 73], ⟨89, true, (760983/1000000)⟩⟩, ⟨.polynomial 111, [66, 16, 74], ⟨79, false, (17703/50000)⟩⟩, ⟨.polynomial 78, [29, 92, 53], ⟨235, true, (424169/1000000)⟩⟩, ⟨.polynomial 79, [30, 91, 86], ⟨237, true, (160257/500000)⟩⟩, ⟨.polynomial 81, [95, 92, 25], ⟨247, true, (5102/15625)⟩⟩, ⟨.polynomial 128, [93, 48, 19], ⟨278, true, (96353/250000)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (96353/250000)⟩, ⟨247, true, (5102/15625)⟩, ⟨237, true, (160257/500000)⟩, ⟨235, true, (424169/1000000)⟩, ⟨79, false, (17703/50000)⟩, ⟨89, true, (760983/1000000)⟩, ⟨18, true, (67903/200000)⟩, ⟨578, false, (17703/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 84, [90, 89, 40], ⟨137, true, (40713/125000)⟩⟩, ⟨.polynomial 85, [91, 30, 82], ⟨138, true, (38939/125000)⟩⟩, ⟨.polynomial 86, [92, 90, 37], ⟨139, true, (204657/500000)⟩⟩, ⟨.polynomial 6, [31, 90, 82], ⟨389, true, (195959/500000)⟩⟩, ⟨.polynomial 89, [56, 86, 44], ⟨156, true, (178577/500000)⟩⟩, ⟨.polynomial 90, [55, 21, 84], ⟨189, true, (86523/200000)⟩⟩, ⟨.polynomial 91, [26, 86, 85], ⟨689, true, (338711/1000000)⟩⟩, ⟨.polynomial 92, [111, 15, 22, 62, 83], ⟨28, true, (156357/1000000)⟩⟩]
def state39 : List Endpoint := [⟨28, true, (156357/1000000)⟩, ⟨689, true, (338711/1000000)⟩, ⟨189, true, (86523/200000)⟩, ⟨156, true, (178577/500000)⟩, ⟨389, true, (195959/500000)⟩, ⟨139, true, (204657/500000)⟩, ⟨138, true, (38939/125000)⟩, ⟨137, true, (40713/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 12, [101, 6, 100, 99, 50], ⟨358, true, (185681/1000000)⟩⟩, ⟨.polynomial 129, [22, 91, 110, 39, 40], ⟨457, true, (37163/250000)⟩⟩, ⟨.polynomial 113, [35, 90, 66, 104, 28], ⟨269, true, (201357/1000000)⟩⟩, ⟨.polynomial 114, [36, 4, 110, 0, 56], ⟨268, true, (3583/25000)⟩⟩, ⟨.polynomial 115, [66, 94, 23, 101, 30], ⟨356, true, (213017/1000000)⟩⟩, ⟨.polynomial 130, [24, 42, 112, 0, 22], ⟨36, true, (146751/1000000)⟩⟩, ⟨.polynomial 95, [25, 7, 113, 58, 23], ⟨69, true, (85417/250000)⟩⟩, ⟨.polynomial 95, [26, 8, 114, 59, 60], ⟨568, true, (169541/500000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (169541/500000)⟩, ⟨69, true, (85417/250000)⟩, ⟨36, true, (146751/1000000)⟩, ⟨356, true, (213017/1000000)⟩, ⟨268, true, (3583/25000)⟩, ⟨269, true, (201357/1000000)⟩, ⟨457, true, (37163/250000)⟩, ⟨358, true, (185681/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 116, [110, 9, 4, 96, 53], ⟨269, true, (41593/200000)⟩⟩, ⟨.polynomial 131, [118, 17, 38, 112, 24], ⟨27, true, (52163/250000)⟩⟩, ⟨.polynomial 132, [0, 98, 65, 112, 36], ⟨279, true, (208063/1000000)⟩⟩, ⟨.polynomial 133, [33, 101, 120, 108, 37], ⟨357, true, (213017/1000000)⟩⟩, ⟨.polynomial 134, [34, 99, 41, 107, 24], ⟨378, true, (5219/25000)⟩⟩, ⟨.polynomial 118, [122, 101, 68, 103, 39], ⟨579, true, (39153/250000)⟩⟩, ⟨.polynomial 119, [49, 101, 60, 102, 59], ⟨479, true, (130123/1000000)⟩⟩, ⟨.polynomial 97, [15, 19, 28, 121, 91], ⟨38, true, (79731/500000)⟩⟩]
def state41 : List Endpoint := [⟨38, true, (79731/500000)⟩, ⟨479, true, (130123/1000000)⟩, ⟨579, true, (39153/250000)⟩, ⟨378, true, (5219/25000)⟩, ⟨357, true, (213017/1000000)⟩, ⟨279, true, (208063/1000000)⟩, ⟨27, true, (52163/250000)⟩, ⟨269, true, (41593/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨38, true, (79731/500000)⟩, ⟨479, true, (130123/1000000)⟩, ⟨579, true, (39153/250000)⟩, ⟨378, true, (5219/25000)⟩, ⟨357, true, (213017/1000000)⟩, ⟨279, true, (208063/1000000)⟩, ⟨27, true, (52163/250000)⟩, ⟨269, true, (41593/200000)⟩, ⟨568, true, (169541/500000)⟩, ⟨69, true, (85417/250000)⟩, ⟨36, true, (146751/1000000)⟩, ⟨356, true, (213017/1000000)⟩, ⟨457, true, (37163/250000)⟩, ⟨358, true, (185681/1000000)⟩, ⟨689, true, (338711/1000000)⟩, ⟨189, true, (86523/200000)⟩, ⟨156, true, (178577/500000)⟩, ⟨139, true, (204657/500000)⟩, ⟨137, true, (40713/125000)⟩, ⟨247, true, (5102/15625)⟩, ⟨237, true, (160257/500000)⟩, ⟨235, true, (424169/1000000)⟩, ⟨89, true, (760983/1000000)⟩, ⟨18, true, (67903/200000)⟩, ⟨58, true, (758849/1000000)⟩, ⟨568, false, (212253/500000)⟩, ⟨57, false, (157647/1000000)⟩, ⟨56, true, (338503/1000000)⟩, ⟨48, true, (339671/1000000)⟩, ⟨45, true, (423199/1000000)⟩, ⟨25, true, (1567/4000)⟩, ⟨178, false, (66767/200000)⟩, ⟨17, true, (162491/1000000)⟩, ⟨678, true, (152711/1000000)⟩, ⟨78, true, (408949/1000000)⟩, ⟨67, true, (152503/1000000)⟩, ⟨16, true, (30703/200000)⟩, ⟨467, true, (8783/62500)⟩, ⟨368, true, (15689/125000)⟩, ⟨456, true, (110601/500000)⟩, ⟨56, false, (8063/20000)⟩, ⟨26, false, (207957/1000000)⟩, ⟨689, false, (201669/500000)⟩, ⟨169, true, (111657/500000)⟩, ⟨368, false, (41853/200000)⟩, ⟨478, true, (80539/500000)⟩, ⟨167, true, (17463/125000)⟩, ⟨69, false, (427743/1000000)⟩, ⟨79, true, (129517/500000)⟩, ⟨578, true, (2569/10000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 19, 21, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 41, 43, 44, 45, 46, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 64, 69, 71, 75, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 135, [43, 65, 15, 66, 42], ⟨179, true, (151241/1000000)⟩⟩, ⟨.polynomial 136, [30, 39, 73, 11, 29, 12, 59], ⟨346, true, (162521/1000000)⟩⟩, ⟨.polynomial 39, [25, 3, 24, 72, 87, 47, 52], ⟨47, true, (24633/125000)⟩⟩, ⟨.polynomial 121, [26, 5, 18, 89, 88, 52, 60], ⟨157, true, (137027/1000000)⟩⟩, ⟨.polynomial 40, [88, 6, 18, 90, 26, 72, 51], ⟨578, true, (136573/500000)⟩⟩, ⟨.polynomial 122, [94, 21, 26, 41, 35, 81, 67], ⟨126, true, (40781/250000)⟩⟩, ⟨.polynomial 41, [78, 38, 30, 76, 34, 2, 66], ⟨178, true, (3981/20000)⟩⟩, ⟨.polynomial 105, [79, 25, 20, 77, 85, 3, 38], ⟨345, true, (36127/200000)⟩⟩]
def state42 : List Endpoint := [⟨345, true, (36127/200000)⟩, ⟨178, true, (3981/20000)⟩, ⟨126, true, (40781/250000)⟩, ⟨578, true, (136573/500000)⟩, ⟨157, true, (137027/1000000)⟩, ⟨47, true, (24633/125000)⟩, ⟨346, true, (162521/1000000)⟩, ⟨179, true, (151241/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 106, [97, 16, 29, 92, 38, 46, 70], ⟨268, true, (36359/250000)⟩⟩, ⟨.polynomial 123, [38, 74, 81, 57, 37, 11, 67], ⟨479, true, (27253/200000)⟩⟩, ⟨.polynomial 44, [37, 75, 94, 12, 34, 76, 35], ⟨79, true, (68679/250000)⟩⟩, ⟨.polynomial 137, [52, 51, 92], ⟨25, false, (518107/1000000)⟩⟩, ⟨.polynomial 45, [18, 98, 92], ⟨25, true, (98663/250000)⟩⟩, ⟨.polynomial 47, [10, 99, 25], ⟨45, true, (109679/250000)⟩⟩, ⟨.polynomial 138, [11, 3, 4], ⟨49, true, (121609/200000)⟩⟩, ⟨.polynomial 124, [41, 4, 17], ⟨59, true, (273681/1000000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (273681/1000000)⟩, ⟨49, true, (121609/200000)⟩, ⟨45, true, (109679/250000)⟩, ⟨25, true, (98663/250000)⟩, ⟨25, false, (518107/1000000)⟩, ⟨79, true, (68679/250000)⟩, ⟨479, true, (27253/200000)⟩, ⟨268, true, (36359/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 108, [100, 73, 30], ⟨69, false, (212149/500000)⟩⟩, ⟨.polynomial 109, [6, 74, 82], ⟨78, false, (488293/1000000)⟩⟩, ⟨.polynomial 109, [52, 7, 83], ⟨89, true, (155333/200000)⟩⟩, ⟨.polynomial 139, [63, 93, 61], ⟨389, false, (519603/1000000)⟩⟩, ⟨.polynomial 59, [23, 93, 85], ⟨389, true, (9869/25000)⟩⟩, ⟨.polynomial 60, [33, 91, 17], ⟨145, true, (378679/1000000)⟩⟩, ⟨.polynomial 62, [59, 12, 88], ⟨469, true, (369793/1000000)⟩⟩, ⟨.polynomial 63, [19, 91, 69], ⟨156, true, (369731/1000000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (369731/1000000)⟩, ⟨469, true, (369793/1000000)⟩, ⟨145, true, (378679/1000000)⟩, ⟨389, true, (9869/25000)⟩, ⟨389, false, (519603/1000000)⟩, ⟨89, true, (155333/200000)⟩, ⟨78, false, (488293/1000000)⟩, ⟨69, false, (212149/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 64, [92, 26, 90], ⟨569, true, (85653/250000)⟩⟩, ⟨.polynomial 125, [33, 0, 67], ⟨589, true, (69589/250000)⟩⟩, ⟨.polynomial 65, [19, 25, 91], ⟨189, true, (443291/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨134, false, (621321/1000000)⟩⟩, ⟨.polynomial 74, [20], ⟨135, false, (163873/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [17, 109, 115, 35, 118, 91], ⟨37, false, (102573/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [93, 28, 117, 40, 62, 48, 100], ⟨167, true, (14253/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [1, 106, 66, 41, 59, 109, 76], ⟨468, true, (157209/1000000)⟩⟩]
def state45 : List Endpoint := [⟨468, true, (157209/1000000)⟩, ⟨167, true, (14253/100000)⟩, ⟨37, false, (102573/200000)⟩, ⟨135, false, (163873/200000)⟩, ⟨134, false, (621321/1000000)⟩, ⟨189, true, (443291/1000000)⟩, ⟨589, true, (69589/250000)⟩, ⟨569, true, (85653/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨468, true, (157209/1000000)⟩, ⟨167, true, (14253/100000)⟩, ⟨135, false, (163873/200000)⟩, ⟨134, false, (621321/1000000)⟩, ⟨189, true, (443291/1000000)⟩, ⟨589, true, (69589/250000)⟩, ⟨569, true, (85653/250000)⟩, ⟨156, true, (369731/1000000)⟩, ⟨469, true, (369793/1000000)⟩, ⟨389, true, (9869/25000)⟩, ⟨389, false, (519603/1000000)⟩, ⟨89, true, (155333/200000)⟩, ⟨78, false, (488293/1000000)⟩, ⟨69, false, (212149/500000)⟩, ⟨59, true, (273681/1000000)⟩, ⟨49, true, (121609/200000)⟩, ⟨45, true, (109679/250000)⟩, ⟨25, true, (98663/250000)⟩, ⟨79, true, (68679/250000)⟩, ⟨479, true, (27253/200000)⟩, ⟨268, true, (36359/250000)⟩, ⟨345, true, (36127/200000)⟩, ⟨178, true, (3981/20000)⟩, ⟨126, true, (40781/250000)⟩, ⟨578, true, (136573/500000)⟩, ⟨157, true, (137027/1000000)⟩, ⟨47, true, (24633/125000)⟩, ⟨38, true, (79731/500000)⟩, ⟨357, true, (213017/1000000)⟩, ⟨279, true, (208063/1000000)⟩, ⟨269, true, (41593/200000)⟩, ⟨568, true, (169541/500000)⟩, ⟨69, true, (85417/250000)⟩, ⟨36, true, (146751/1000000)⟩, ⟨356, true, (213017/1000000)⟩, ⟨689, true, (338711/1000000)⟩, ⟨139, true, (204657/500000)⟩, ⟨137, true, (40713/125000)⟩, ⟨247, true, (5102/15625)⟩, ⟨237, true, (160257/500000)⟩, ⟨18, true, (67903/200000)⟩, ⟨56, true, (338503/1000000)⟩, ⟨48, true, (339671/1000000)⟩, ⟨17, true, (162491/1000000)⟩, ⟨678, true, (152711/1000000)⟩, ⟨78, true, (408949/1000000)⟩, ⟨67, true, (152503/1000000)⟩, ⟨456, true, (110601/500000)⟩, ⟨56, false, (8063/20000)⟩, ⟨189, false, (659328339823/1000000000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨149, false, (32883/62500)⟩, ⟨145, false, (32883/62500)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 36, 37, 39, 40, 41, 42, 43, 46, 49, 50, 51, 52, 55, 59, 60, 64, 65, 66, 67, 71, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [48, 67, 46, 84, 16, 47], ⟨457, true, (19029/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 68, 47, 85, 43, 72, 1], ⟨478, true, (82357/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [59, 33, 84, 43, 85, 70, 6], ⟨169, true, (1447/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [60, 34, 85, 44, 59, 8], ⟨689, false, (78853/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [16, 48, 86, 50, 91, 43, 85], ⟨236, true, (34083/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [61, 40, 37, 87, 62, 19], ⟨56, false, (78913/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [62, 41, 38, 88, 22, 77, 76], ⟨456, true, (45959/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,8, true⟩, [63, 71, 25, 52, 70, 60], ⟨278, false, (101327/200000)⟩⟩]
def state46 : List Endpoint := [⟨278, false, (101327/200000)⟩, ⟨456, true, (45959/200000)⟩, ⟨56, false, (78913/200000)⟩, ⟨236, true, (34083/250000)⟩, ⟨689, false, (78853/200000)⟩, ⟨169, true, (1447/6250)⟩, ⟨478, true, (82357/500000)⟩, ⟨457, true, (19029/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 16, 38, 88, 89, 84, 17], ⟨368, true, (31609/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 28, 38, 47, 90, 85, 18], ⟨378, true, (210397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [64, 76, 30, 33, 48, 79, 8], ⟨467, true, (142819/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [3, 55, 31, 88, 97, 54, 51], ⟨16, true, (158199/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 19, 86, 46, 99, 29, 98], ⟨26, true, (63619/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 38, 50, 41, 100, 30, 99], ⟨27, true, (212909/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [24, 78, 86, 4, 50, 18], ⟨179, true, (152601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 40, 84, 14, 100, 56, 3], ⟨67, true, (7763/50000)⟩⟩]
def state47 : List Endpoint := [⟨67, true, (7763/50000)⟩, ⟨179, true, (152601/1000000)⟩, ⟨27, true, (212909/1000000)⟩, ⟨26, true, (63619/500000)⟩, ⟨16, true, (158199/1000000)⟩, ⟨467, true, (142819/1000000)⟩, ⟨378, true, (210397/1000000)⟩, ⟨368, true, (31609/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 1, 35, 85, 58, 56, 27], ⟨78, true, (6513/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 2, 36, 86, 17, 83, 52], ⟨678, true, (9691/62500)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [14, 82, 83, 0, 6, 58, 101], ⟨17, true, (166527/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [15, 83, 84, 1, 101, 32], ⟨67, false, (202193/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [16, 84, 85, 2, 86, 69], ⟨178, false, (40793/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [17, 85, 86, 3, 18, 25], ⟨179, true, (6367/40000)⟩⟩, ⟨.polynomial 0, [8, 106, 100], ⟨25, true, (398909/1000000)⟩⟩, ⟨.polynomial 126, [56, 7, 96], ⟨37, true, (395011/1000000)⟩⟩]
def state48 : List Endpoint := [⟨37, true, (395011/1000000)⟩, ⟨25, true, (398909/1000000)⟩, ⟨179, true, (6367/40000)⟩, ⟨178, false, (40793/125000)⟩, ⟨67, false, (202193/1000000)⟩, ⟨17, true, (166527/1000000)⟩, ⟨678, true, (9691/62500)⟩, ⟨78, true, (6513/15625)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨37, true, (395011/1000000)⟩, ⟨25, true, (398909/1000000)⟩, ⟨179, true, (6367/40000)⟩, ⟨178, false, (40793/125000)⟩, ⟨67, false, (202193/1000000)⟩, ⟨17, true, (166527/1000000)⟩, ⟨678, true, (9691/62500)⟩, ⟨78, true, (6513/15625)⟩, ⟨67, true, (7763/50000)⟩, ⟨26, true, (63619/500000)⟩, ⟨16, true, (158199/1000000)⟩, ⟨467, true, (142819/1000000)⟩, ⟨378, true, (210397/1000000)⟩, ⟨368, true, (31609/250000)⟩, ⟨456, true, (45959/200000)⟩, ⟨56, false, (78913/200000)⟩, ⟨236, true, (34083/250000)⟩, ⟨689, false, (78853/200000)⟩, ⟨169, true, (1447/6250)⟩, ⟨457, true, (19029/125000)⟩, ⟨468, true, (157209/1000000)⟩, ⟨167, true, (14253/100000)⟩, ⟨134, false, (621321/1000000)⟩, ⟨589, true, (69589/250000)⟩, ⟨569, true, (85653/250000)⟩, ⟨78, false, (488293/1000000)⟩, ⟨69, false, (212149/500000)⟩, ⟨59, true, (273681/1000000)⟩, ⟨49, true, (121609/200000)⟩, ⟨79, true, (68679/250000)⟩, ⟨479, true, (27253/200000)⟩, ⟨268, true, (36359/250000)⟩, ⟨345, true, (36127/200000)⟩, ⟨178, true, (3981/20000)⟩, ⟨578, true, (136573/500000)⟩, ⟨47, true, (24633/125000)⟩, ⟨38, true, (79731/500000)⟩, ⟨36, true, (146751/1000000)⟩, ⟨356, true, (213017/1000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 30, 36, 37, 38, 39, 42, 43, 44, 45, 46, 48, 50, 51, 57, 58, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 110, [35, 71, 19], ⟨45, true, (55287/125000)⟩⟩, ⟨.polynomial 75, [73, 70, 21], ⟨48, true, (343209/1000000)⟩⟩, ⟨.polynomial 76, [73, 10, 56], ⟨56, true, (17063/50000)⟩⟩, ⟨.polynomial 76, [18, 11, 57], ⟨57, false, (29261/200000)⟩⟩, ⟨.polynomial 1, [48, 1, 73], ⟨568, false, (421749/1000000)⟩⟩, ⟨.polynomial 127, [76, 12, 39], ⟨58, true, (391489/500000)⟩⟩, ⟨.polynomial 127, [50, 77, 13], ⟨578, false, (346177/1000000)⟩⟩, ⟨.polynomial 77, [17, 76, 60], ⟨18, true, (344199/1000000)⟩⟩]
def state49 : List Endpoint := [⟨18, true, (344199/1000000)⟩, ⟨578, false, (346177/1000000)⟩, ⟨58, true, (391489/500000)⟩, ⟨568, false, (421749/1000000)⟩, ⟨57, false, (29261/200000)⟩, ⟨56, true, (17063/50000)⟩, ⟨48, true, (343209/1000000)⟩, ⟨45, true, (55287/125000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 111, [15, 37, 59], ⟨89, true, (196137/250000)⟩⟩, ⟨.polynomial 111, [52, 16, 60], ⟨79, false, (346177/1000000)⟩⟩, ⟨.polynomial 78, [26, 76, 48], ⟨235, true, (442349/1000000)⟩⟩, ⟨.polynomial 81, [78, 75, 22], ⟨247, true, (328819/1000000)⟩⟩, ⟨.polynomial 128, [76, 43, 18], ⟨278, true, (98373/250000)⟩⟩, ⟨.polynomial 84, [74, 73, 34], ⟨137, true, (32853/100000)⟩⟩, ⟨.polynomial 85, [75, 27, 67], ⟨138, true, (78109/250000)⟩⟩, ⟨.polynomial 6, [27, 74, 66], ⟨389, true, (396397/1000000)⟩⟩]
def state50 : List Endpoint := [⟨389, true, (396397/1000000)⟩, ⟨138, true, (78109/250000)⟩, ⟨137, true, (32853/100000)⟩, ⟨278, true, (98373/250000)⟩, ⟨247, true, (328819/1000000)⟩, ⟨235, true, (442349/1000000)⟩, ⟨79, false, (346177/1000000)⟩, ⟨89, true, (196137/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 88, [27, 46, 68], ⟨469, true, (93021/250000)⟩⟩, ⟨.polynomial 90, [50, 19, 68], ⟨189, true, (18049/40000)⟩⟩, ⟨.polynomial 91, [24, 70, 69], ⟨689, true, (5329/15625)⟩⟩, ⟨.polynomial 92, [93, 13, 20, 55, 67], ⟨28, true, (82569/500000)⟩⟩, ⟨.polynomial 140, [18, 90, 48, 12, 63], ⟨14, true, (14089/50000)⟩⟩, ⟨.polynomial 112, [18, 12, 48, 90, 65], ⟨69, true, (42813/125000)⟩⟩, ⟨.polynomial 12, [54, 7, 85, 84, 44], ⟨358, true, (24339/125000)⟩⟩, ⟨.polynomial 129, [22, 77, 94, 37, 38], ⟨457, true, (158413/1000000)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (158413/1000000)⟩, ⟨358, true, (24339/125000)⟩, ⟨69, true, (42813/125000)⟩, ⟨14, true, (14089/50000)⟩, ⟨28, true, (82569/500000)⟩, ⟨689, true, (5329/15625)⟩, ⟨189, true, (18049/40000)⟩, ⟨469, true, (93021/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 113, [33, 76, 2, 88, 28], ⟨269, true, (10803/50000)⟩⟩, ⟨.polynomial 114, [34, 6, 94, 0, 51], ⟨268, true, (2338/15625)⟩⟩, ⟨.polynomial 115, [63, 80, 23, 86, 30], ⟨356, true, (224463/1000000)⟩⟩, ⟨.polynomial 130, [24, 40, 96, 0, 22], ⟨36, true, (75901/500000)⟩⟩, ⟨.polynomial 95, [25, 9, 97, 52, 23], ⟨69, true, (87879/250000)⟩⟩, ⟨.polynomial 95, [26, 10, 98, 53, 55], ⟨568, true, (87351/250000)⟩⟩, ⟨.polynomial 131, [101, 17, 37, 95, 23], ⟨27, true, (54423/250000)⟩⟩, ⟨.polynomial 132, [0, 83, 60, 95, 35], ⟨279, true, (113243/500000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (113243/500000)⟩, ⟨27, true, (54423/250000)⟩, ⟨568, true, (87351/250000)⟩, ⟨69, true, (87879/250000)⟩, ⟨36, true, (75901/500000)⟩, ⟨356, true, (224463/1000000)⟩, ⟨268, true, (2338/15625)⟩, ⟨269, true, (10803/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 133, [32, 86, 103, 92, 36], ⟨357, true, (224463/1000000)⟩⟩, ⟨.polynomial 134, [33, 84, 40, 92, 23], ⟨378, true, (2181/10000)⟩⟩, ⟨.polynomial 118, [105, 86, 63, 88, 38], ⟨579, true, (169133/1000000)⟩⟩, ⟨.polynomial 97, [15, 19, 26, 103, 75], ⟨38, true, (83579/500000)⟩⟩, ⟨.polynomial 141, [34, 59, 27, 94, 80], ⟨489, true, (4921/25000)⟩⟩, ⟨.polynomial 142, [35, 18, 106, 0, 80], ⟨468, true, (9883/62500)⟩⟩, ⟨.polynomial 135, [56, 89, 20, 90, 55], ⟨179, true, (161047/1000000)⟩⟩, ⟨.polynomial 100, [103, 30, 91, 19, 7, 108, 64], ⟨269, true, (224013/1000000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (224013/1000000)⟩, ⟨179, true, (161047/1000000)⟩, ⟨468, true, (9883/62500)⟩, ⟨489, true, (4921/25000)⟩, ⟨38, true, (83579/500000)⟩, ⟨579, true, (169133/1000000)⟩, ⟨378, true, (2181/10000)⟩, ⟨357, true, (224463/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨269, true, (224013/1000000)⟩, ⟨179, true, (161047/1000000)⟩, ⟨468, true, (9883/62500)⟩, ⟨38, true, (83579/500000)⟩, ⟨579, true, (169133/1000000)⟩, ⟨378, true, (2181/10000)⟩, ⟨357, true, (224463/1000000)⟩, ⟨27, true, (54423/250000)⟩, ⟨568, true, (87351/250000)⟩, ⟨69, true, (87879/250000)⟩, ⟨36, true, (75901/500000)⟩, ⟨356, true, (224463/1000000)⟩, ⟨268, true, (2338/15625)⟩, ⟨457, true, (158413/1000000)⟩, ⟨358, true, (24339/125000)⟩, ⟨14, true, (14089/50000)⟩, ⟨689, true, (5329/15625)⟩, ⟨189, true, (18049/40000)⟩, ⟨469, true, (93021/250000)⟩, ⟨137, true, (32853/100000)⟩, ⟨247, true, (328819/1000000)⟩, ⟨235, true, (442349/1000000)⟩, ⟨89, true, (196137/250000)⟩, ⟨18, true, (344199/1000000)⟩, ⟨58, true, (391489/500000)⟩, ⟨568, false, (421749/1000000)⟩, ⟨57, false, (29261/200000)⟩, ⟨56, true, (17063/50000)⟩, ⟨48, true, (343209/1000000)⟩, ⟨45, true, (55287/125000)⟩, ⟨25, true, (398909/1000000)⟩, ⟨178, false, (40793/125000)⟩, ⟨17, true, (166527/1000000)⟩, ⟨678, true, (9691/62500)⟩, ⟨78, true, (6513/15625)⟩, ⟨67, true, (7763/50000)⟩, ⟨26, true, (63619/500000)⟩, ⟨467, true, (142819/1000000)⟩, ⟨368, true, (31609/250000)⟩, ⟨56, false, (78913/200000)⟩, ⟨689, false, (78853/200000)⟩, ⟨167, true, (14253/100000)⟩, ⟨69, false, (212149/500000)⟩, ⟨79, true, (68679/250000)⟩, ⟨578, true, (136573/500000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨45, false, (332148008901/500000000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 23, 26, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 41, 43, 45, 46, 47, 48, 49, 51, 53, 55, 57, 61, 66, 69, 74, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 143, [23, 0, 17, 36, 75, 12, 49], ⟨126, true, (86701/500000)⟩⟩, ⟨.polynomial 136, [30, 39, 65, 11, 29, 12, 51], ⟨346, true, (171817/1000000)⟩⟩, ⟨.polynomial 144, [25, 20, 19, 79, 77, 4, 51], ⟨146, true, (26977/125000)⟩⟩, ⟨.polynomial 121, [26, 7, 20, 79, 78, 47, 52], ⟨157, true, (73353/500000)⟩⟩, ⟨.polynomial 40, [78, 8, 20, 80, 26, 64, 46], ⟨578, true, (283787/1000000)⟩⟩, ⟨.polynomial 145, [20, 0, 67, 29, 37, 69, 50], ⟨47, true, (21069/100000)⟩⟩, ⟨.polynomial 41, [70, 38, 30, 68, 34, 2, 58], ⟨178, true, (52181/250000)⟩⟩, ⟨.polynomial 105, [71, 26, 21, 69, 75, 3, 38], ⟨345, true, (95459/500000)⟩⟩]
def state54 : List Endpoint := [⟨345, true, (95459/500000)⟩, ⟨178, true, (52181/250000)⟩, ⟨47, true, (21069/100000)⟩, ⟨578, true, (283787/1000000)⟩, ⟨157, true, (73353/500000)⟩, ⟨146, true, (26977/125000)⟩, ⟨346, true, (171817/1000000)⟩, ⟨126, true, (86701/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 106, [87, 16, 29, 82, 38, 46, 62], ⟨268, true, (150179/1000000)⟩⟩, ⟨.polynomial 123, [38, 66, 73, 52, 37, 13, 59], ⟨479, true, (145711/1000000)⟩⟩, ⟨.polynomial 44, [37, 67, 84, 14, 34, 68, 35], ⟨79, true, (285201/1000000)⟩⟩, ⟨.polynomial 45, [18, 87, 81], ⟨25, true, (100923/250000)⟩⟩, ⟨.polynomial 47, [6, 88, 25], ⟨45, true, (462103/1000000)⟩⟩, ⟨.polynomial 48, [90, 87, 15], ⟨48, true, (5377/15625)⟩⟩, ⟨.polynomial 138, [8, 3, 4], ⟨49, true, (320801/500000)⟩⟩, ⟨.polynomial 146, [91, 49, 10], ⟨58, true, (793619/1000000)⟩⟩]
def state55 : List Endpoint := [⟨58, true, (793619/1000000)⟩, ⟨49, true, (320801/500000)⟩, ⟨48, true, (5377/15625)⟩, ⟨45, true, (462103/1000000)⟩, ⟨25, true, (100923/250000)⟩, ⟨79, true, (285201/1000000)⟩, ⟨479, true, (145711/1000000)⟩, ⟨268, true, (150179/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 124, [42, 5, 20], ⟨59, true, (308029/1000000)⟩⟩, ⟨.polynomial 108, [91, 66, 33], ⟨69, false, (421953/1000000)⟩⟩, ⟨.polynomial 109, [7, 67, 75], ⟨78, false, (29863/62500)⟩⟩, ⟨.polynomial 147, [17, 86, 16], ⟨134, true, (480633/1000000)⟩⟩, ⟨.polynomial 148, [26, 39, 16], ⟨135, true, (699699/1000000)⟩⟩, ⟨.polynomial 59, [26, 86, 78], ⟨389, true, (4041/10000)⟩⟩, ⟨.polynomial 60, [35, 84, 18], ⟨145, true, (398119/1000000)⟩⟩, ⟨.polynomial 62, [60, 13, 81], ⟨469, true, (38153/100000)⟩⟩]
def state56 : List Endpoint := [⟨469, true, (38153/100000)⟩, ⟨145, true, (398119/1000000)⟩, ⟨389, true, (4041/10000)⟩, ⟨135, true, (699699/1000000)⟩, ⟨134, true, (480633/1000000)⟩, ⟨78, false, (29863/62500)⟩, ⟨69, false, (421953/1000000)⟩, ⟨59, true, (308029/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 63, [20, 84, 65], ⟨156, true, (95559/250000)⟩⟩, ⟨.polynomial 64, [85, 29, 83], ⟨569, true, (355133/1000000)⟩⟩, ⟨.polynomial 125, [34, 0, 66], ⟨589, true, (4848/15625)⟩⟩, ⟨.polynomial 65, [20, 28, 84], ⟨189, true, (462771/1000000)⟩⟩, ⟨.polynomial 73, [5], ⟨134, false, (601881/1000000)⟩⟩, ⟨.polynomial 73, [9], ⟨145, false, (519367/1000000)⟩⟩, ⟨.polynomial 74, [22], ⟨135, false, (404541/500000)⟩⟩, ⟨.polynomial 74, [10], ⟨345, false, (300301/1000000)⟩⟩]
def state57 : List Endpoint := [⟨345, false, (300301/1000000)⟩, ⟨135, false, (404541/500000)⟩, ⟨145, false, (519367/1000000)⟩, ⟨134, false, (601881/1000000)⟩, ⟨189, true, (462771/1000000)⟩, ⟨589, true, (4848/15625)⟩, ⟨569, true, (355133/1000000)⟩, ⟨156, true, (95559/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨345, false, (300301/1000000)⟩, ⟨135, false, (404541/500000)⟩, ⟨145, false, (519367/1000000)⟩, ⟨134, false, (601881/1000000)⟩, ⟨189, true, (462771/1000000)⟩, ⟨589, true, (4848/15625)⟩, ⟨156, true, (95559/250000)⟩, ⟨469, true, (38153/100000)⟩, ⟨389, true, (4041/10000)⟩, ⟨135, true, (699699/1000000)⟩, ⟨78, false, (29863/62500)⟩, ⟨69, false, (421953/1000000)⟩, ⟨59, true, (308029/1000000)⟩, ⟨58, true, (793619/1000000)⟩, ⟨49, true, (320801/500000)⟩, ⟨48, true, (5377/15625)⟩, ⟨45, true, (462103/1000000)⟩, ⟨25, true, (100923/250000)⟩, ⟨79, true, (285201/1000000)⟩, ⟨479, true, (145711/1000000)⟩, ⟨268, true, (150179/1000000)⟩, ⟨345, true, (95459/500000)⟩, ⟨178, true, (52181/250000)⟩, ⟨47, true, (21069/100000)⟩, ⟨578, true, (283787/1000000)⟩, ⟨157, true, (73353/500000)⟩, ⟨346, true, (171817/1000000)⟩, ⟨126, true, (86701/500000)⟩, ⟨269, true, (224013/1000000)⟩, ⟨38, true, (83579/500000)⟩, ⟨357, true, (224463/1000000)⟩, ⟨568, true, (87351/250000)⟩, ⟨69, true, (87879/250000)⟩, ⟨36, true, (75901/500000)⟩, ⟨356, true, (224463/1000000)⟩, ⟨689, true, (5329/15625)⟩, ⟨137, true, (32853/100000)⟩, ⟨247, true, (328819/1000000)⟩, ⟨18, true, (344199/1000000)⟩, ⟨568, false, (421749/1000000)⟩, ⟨56, true, (17063/50000)⟩, ⟨17, true, (166527/1000000)⟩, ⟨678, true, (9691/62500)⟩, ⟨78, true, (6513/15625)⟩, ⟨67, true, (7763/50000)⟩, ⟨56, false, (78913/200000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨38, false, (315477316173/1000000000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨34, false, (664952328033/1000000000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 38, 40, 41, 42, 43, 48, 51, 52, 55, 57, 59, 64, 65, 66, 67, 71, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [55, 26, 77, 33, 41, 36, 62], ⟨167, true, (144939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 35, 41, 34, 16, 69, 65], ⟨468, true, (161231/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [47, 62, 46, 78, 17, 66, 0], ⟨478, true, (168273/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [48, 63, 47, 79, 41, 49, 62], ⟨178, false, (319117/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [49, 64, 48, 80, 78, 43], ⟨678, false, (100507/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [56, 36, 79, 45, 80, 66, 9], ⟨169, true, (120207/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [57, 37, 80, 46, 56, 11], ⟨689, false, (9701/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, true⟩, [58, 31, 50, 83, 61, 60], ⟨37, false, (496777/1000000)⟩⟩]
def state58 : List Endpoint := [⟨37, false, (496777/1000000)⟩, ⟨689, false, (9701/25000)⟩, ⟨169, true, (120207/500000)⟩, ⟨678, false, (100507/500000)⟩, ⟨178, false, (319117/1000000)⟩, ⟨478, true, (168273/1000000)⟩, ⟨468, true, (161231/1000000)⟩, ⟨167, true, (144939/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [59, 32, 51, 84, 24, 72], ⟨457, true, (163301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [59, 44, 41, 83, 60, 21], ⟨56, false, (48561/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [60, 45, 42, 84, 26, 74, 73], ⟨456, true, (12003/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [61, 46, 43, 85, 24, 16], ⟨568, true, (349907/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,8, true⟩, [62, 69, 30, 55, 68, 59], ⟨278, false, (124123/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [62, 20, 41, 85, 86, 81, 21], ⟨368, true, (127471/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [62, 73, 34, 41, 51, 76, 11], ⟨467, true, (36289/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [2, 57, 35, 84, 93, 56, 53], ⟨16, true, (162293/1000000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (162293/1000000)⟩, ⟨467, true, (36289/250000)⟩, ⟨368, true, (127471/1000000)⟩, ⟨278, false, (124123/250000)⟩, ⟨568, true, (349907/1000000)⟩, ⟨456, true, (12003/50000)⟩, ⟨56, false, (48561/125000)⟩, ⟨457, true, (163301/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [17, 22, 83, 50, 95, 33, 94], ⟨26, true, (16089/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 42, 53, 47, 96, 34, 95], ⟨27, true, (219157/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [19, 43, 54, 48, 18, 21], ⟨347, false, (370289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 44, 81, 10, 96, 59, 3], ⟨67, true, (159241/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 45, 82, 11, 35, 33, 58], ⟨78, true, (212319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [23, 46, 83, 12, 19, 9, 80], ⟨678, true, (39569/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [15, 79, 80, 0, 6, 60, 97], ⟨17, true, (169811/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [16, 80, 81, 1, 97, 34], ⟨67, false, (197409/1000000)⟩⟩]
def state60 : List Endpoint := [⟨67, false, (197409/1000000)⟩, ⟨17, true, (169811/1000000)⟩, ⟨678, true, (39569/250000)⟩, ⟨78, true, (212319/500000)⟩, ⟨67, true, (159241/1000000)⟩, ⟨347, false, (370289/1000000)⟩, ⟨27, true, (219157/1000000)⟩, ⟨26, true, (16089/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨67, false, (197409/1000000)⟩, ⟨17, true, (169811/1000000)⟩, ⟨678, true, (39569/250000)⟩, ⟨78, true, (212319/500000)⟩, ⟨67, true, (159241/1000000)⟩, ⟨347, false, (370289/1000000)⟩, ⟨27, true, (219157/1000000)⟩, ⟨26, true, (16089/125000)⟩, ⟨16, true, (162293/1000000)⟩, ⟨467, true, (36289/250000)⟩, ⟨368, true, (127471/1000000)⟩, ⟨456, true, (12003/50000)⟩, ⟨56, false, (48561/125000)⟩, ⟨457, true, (163301/1000000)⟩, ⟨37, false, (496777/1000000)⟩, ⟨689, false, (9701/25000)⟩, ⟨169, true, (120207/500000)⟩, ⟨678, false, (100507/500000)⟩, ⟨178, false, (319117/1000000)⟩, ⟨468, true, (161231/1000000)⟩, ⟨167, true, (144939/1000000)⟩, ⟨134, false, (601881/1000000)⟩, ⟨189, true, (462771/1000000)⟩, ⟨589, true, (4848/15625)⟩, ⟨389, true, (4041/10000)⟩, ⟨135, true, (699699/1000000)⟩, ⟨78, false, (29863/62500)⟩, ⟨69, false, (421953/1000000)⟩, ⟨59, true, (308029/1000000)⟩, ⟨49, true, (320801/500000)⟩, ⟨79, true, (285201/1000000)⟩, ⟨479, true, (145711/1000000)⟩, ⟨268, true, (150179/1000000)⟩, ⟨345, true, (95459/500000)⟩, ⟨178, true, (52181/250000)⟩, ⟨47, true, (21069/100000)⟩, ⟨578, true, (283787/1000000)⟩, ⟨157, true, (73353/500000)⟩, ⟨38, true, (83579/500000)⟩, ⟨36, true, (75901/500000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 27, 28, 29, 32, 33, 34, 35, 36, 38, 42, 43, 44, 45, 46, 47, 48, 49, 53, 57, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,9, true⟩, [15, 49, 50, 2, 16, 22], ⟨179, true, (168529/1000000)⟩⟩, ⟨.polynomial 0, [7, 67, 61], ⟨25, true, (405157/1000000)⟩⟩, ⟨.polynomial 126, [41, 6, 58], ⟨37, true, (404043/1000000)⟩⟩, ⟨.polynomial 110, [38, 69, 16], ⟨45, true, (466991/1000000)⟩⟩, ⟨.polynomial 75, [71, 68, 23], ⟨48, true, (347231/1000000)⟩⟩, ⟨.polynomial 76, [71, 9, 57], ⟨56, true, (345241/1000000)⟩⟩, ⟨.polynomial 1, [51, 0, 70], ⟨568, false, (52221/125000)⟩⟩, ⟨.polynomial 127, [73, 10, 43], ⟨58, true, (32057/40000)⟩⟩]
def state61 : List Endpoint := [⟨58, true, (32057/40000)⟩, ⟨568, false, (52221/125000)⟩, ⟨56, true, (345241/1000000)⟩, ⟨48, true, (347231/1000000)⟩, ⟨45, true, (466991/1000000)⟩, ⟨37, true, (404043/1000000)⟩, ⟨25, true, (405157/1000000)⟩, ⟨179, true, (168529/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 127, [53, 74, 11], ⟨578, false, (338371/1000000)⟩⟩, ⟨.polynomial 77, [17, 73, 60], ⟨18, true, (348293/1000000)⟩⟩, ⟨.polynomial 111, [13, 40, 59], ⟨89, true, (802839/1000000)⟩⟩, ⟨.polynomial 111, [55, 14, 60], ⟨79, false, (338371/1000000)⟩⟩, ⟨.polynomial 81, [74, 71, 21], ⟨247, true, (82789/250000)⟩⟩, ⟨.polynomial 128, [72, 45, 15], ⟨278, true, (80291/200000)⟩⟩, ⟨.polynomial 84, [71, 70, 34], ⟨137, true, (330939/1000000)⟩⟩, ⟨.polynomial 85, [72, 25, 66], ⟨138, true, (313471/1000000)⟩⟩]
def state62 : List Endpoint := [⟨138, true, (313471/1000000)⟩, ⟨137, true, (330939/1000000)⟩, ⟨278, true, (80291/200000)⟩, ⟨247, true, (82789/250000)⟩, ⟨79, false, (338371/1000000)⟩, ⟨89, true, (802839/1000000)⟩, ⟨18, true, (348293/1000000)⟩, ⟨578, false, (338371/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 88, [25, 47, 66], ⟨469, true, (383867/1000000)⟩⟩, ⟨.polynomial 89, [54, 69, 37], ⟨156, true, (76929/200000)⟩⟩, ⟨.polynomial 90, [52, 17, 67], ⟨189, true, (470253/1000000)⟩⟩, ⟨.polynomial 91, [21, 69, 68], ⟨689, true, (86069/250000)⟩⟩, ⟨.polynomial 92, [89, 12, 18, 58, 67], ⟨28, true, (34439/200000)⟩⟩, ⟨.polynomial 140, [16, 86, 50, 11, 65], ⟨14, true, (298779/1000000)⟩⟩, ⟨.polynomial 112, [16, 11, 50, 86, 67], ⟨69, true, (178631/500000)⟩⟩, ⟨.polynomial 12, [56, 7, 81, 48, 44], ⟨358, true, (51887/250000)⟩⟩]
def state63 : List Endpoint := [⟨358, true, (51887/250000)⟩, ⟨69, true, (178631/500000)⟩, ⟨14, true, (298779/1000000)⟩, ⟨28, true, (34439/200000)⟩, ⟨689, true, (86069/250000)⟩, ⟨189, true, (470253/1000000)⟩, ⟨156, true, (76929/200000)⟩, ⟨469, true, (383867/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 129, [20, 76, 90, 35, 36], ⟨457, true, (8463/50000)⟩⟩, ⟨.polynomial 113, [32, 75, 2, 84, 25], ⟨269, true, (228943/1000000)⟩⟩, ⟨.polynomial 114, [33, 6, 90, 0, 53], ⟨268, true, (155477/1000000)⟩⟩, ⟨.polynomial 115, [66, 79, 21, 83, 27], ⟨356, true, (117079/500000)⟩⟩, ⟨.polynomial 130, [22, 38, 92, 0, 21], ⟨36, true, (157467/1000000)⟩⟩, ⟨.polynomial 94, [23, 80, 93, 11, 22], ⟨16, true, (162481/1000000)⟩⟩, ⟨.polynomial 131, [96, 16, 33, 90, 21], ⟨27, true, (28381/125000)⟩⟩, ⟨.polynomial 132, [0, 81, 61, 90, 31], ⟨279, true, (120661/500000)⟩⟩]
def state64 : List Endpoint := [⟨279, true, (120661/500000)⟩, ⟨27, true, (28381/125000)⟩, ⟨16, true, (162481/1000000)⟩, ⟨36, true, (157467/1000000)⟩, ⟨356, true, (117079/500000)⟩, ⟨268, true, (155477/1000000)⟩, ⟨269, true, (228943/1000000)⟩, ⟨457, true, (8463/50000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 134, [29, 81, 35, 87, 20], ⟨378, true, (227759/1000000)⟩⟩, ⟨.polynomial 117, [99, 35, 36, 85, 24], ⟨67, true, (160211/1000000)⟩⟩, ⟨.polynomial 118, [100, 84, 64, 86, 34], ⟨579, true, (178171/1000000)⟩⟩, ⟨.polynomial 149, [1, 84, 38, 85, 23], ⟨678, true, (160743/1000000)⟩⟩, ⟨.polynomial 150, [92, 72, 3, 88, 53], ⟨357, true, (59167/250000)⟩⟩, ⟨.polynomial 97, [16, 61, 26, 100, 78], ⟨38, true, (10887/62500)⟩⟩, ⟨.polynomial 141, [33, 61, 27, 92, 83], ⟨489, true, (213081/1000000)⟩⟩, ⟨.polynomial 142, [34, 19, 103, 0, 83], ⟨468, true, (162801/1000000)⟩⟩]
def state65 : List Endpoint := [⟨468, true, (162801/1000000)⟩, ⟨489, true, (213081/1000000)⟩, ⟨38, true, (10887/62500)⟩, ⟨357, true, (59167/250000)⟩, ⟨678, true, (160743/1000000)⟩, ⟨579, true, (178171/1000000)⟩, ⟨67, true, (160211/1000000)⟩, ⟨378, true, (227759/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨468, true, (162801/1000000)⟩, ⟨38, true, (10887/62500)⟩, ⟨357, true, (59167/250000)⟩, ⟨678, true, (160743/1000000)⟩, ⟨579, true, (178171/1000000)⟩, ⟨67, true, (160211/1000000)⟩, ⟨378, true, (227759/1000000)⟩, ⟨279, true, (120661/500000)⟩, ⟨27, true, (28381/125000)⟩, ⟨16, true, (162481/1000000)⟩, ⟨36, true, (157467/1000000)⟩, ⟨268, true, (155477/1000000)⟩, ⟨457, true, (8463/50000)⟩, ⟨358, true, (51887/250000)⟩, ⟨14, true, (298779/1000000)⟩, ⟨28, true, (34439/200000)⟩, ⟨689, true, (86069/250000)⟩, ⟨189, true, (470253/1000000)⟩, ⟨469, true, (383867/1000000)⟩, ⟨137, true, (330939/1000000)⟩, ⟨247, true, (82789/250000)⟩, ⟨79, false, (338371/1000000)⟩, ⟨89, true, (802839/1000000)⟩, ⟨18, true, (348293/1000000)⟩, ⟨58, true, (32057/40000)⟩, ⟨568, false, (52221/125000)⟩, ⟨56, true, (345241/1000000)⟩, ⟨48, true, (347231/1000000)⟩, ⟨45, true, (466991/1000000)⟩, ⟨17, true, (169811/1000000)⟩, ⟨78, true, (212319/500000)⟩, ⟨347, false, (370289/1000000)⟩, ⟨26, true, (16089/125000)⟩, ⟨467, true, (36289/250000)⟩, ⟨368, true, (127471/1000000)⟩, ⟨56, false, (48561/125000)⟩, ⟨37, false, (496777/1000000)⟩, ⟨689, false, (9701/25000)⟩, ⟨178, false, (319117/1000000)⟩, ⟨78, false, (29863/62500)⟩, ⟨69, false, (421953/1000000)⟩, ⟨79, true, (285201/1000000)⟩, ⟨578, true, (283787/1000000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 20, 21, 23, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 41, 43, 45, 47, 49, 50, 52, 54, 55, 58, 66, 67, 70, 76, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 100, [62, 22, 53, 15, 7, 67, 39], ⟨269, true, (947/4000)⟩⟩, ⟨.polynomial 101, [56, 2, 60, 25, 3, 68, 40], ⟨356, true, (235957/1000000)⟩⟩, ⟨.polynomial 143, [25, 1, 19, 34, 70, 13, 49], ⟨126, true, (183929/1000000)⟩⟩, ⟨.polynomial 151, [70, 10, 19, 11, 25, 65, 43], ⟨278, true, (415387/1000000)⟩⟩, ⟨.polynomial 136, [32, 38, 61, 14, 31, 2, 52], ⟨346, true, (91181/500000)⟩⟩, ⟨.polynomial 152, [31, 11, 72, 7, 29, 64, 30], ⟨37, true, (41931/100000)⟩⟩, ⟨.polynomial 144, [29, 24, 23, 76, 74, 6, 53], ⟨146, true, (44993/200000)⟩⟩, ⟨.polynomial 121, [30, 11, 24, 76, 75, 49, 54], ⟨157, true, (30883/200000)⟩⟩]
def state66 : List Endpoint := [⟨157, true, (30883/200000)⟩, ⟨146, true, (44993/200000)⟩, ⟨37, true, (41931/100000)⟩, ⟨346, true, (91181/500000)⟩, ⟨278, true, (415387/1000000)⟩, ⟨126, true, (183929/1000000)⟩, ⟨356, true, (235957/1000000)⟩, ⟨269, true, (947/4000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 40, [75, 12, 24, 77, 30, 63, 48], ⟨578, true, (292097/1000000)⟩⟩, ⟨.polynomial 145, [23, 0, 65, 33, 38, 66, 52], ⟨47, true, (22237/100000)⟩⟩, ⟨.polynomial 105, [67, 29, 23, 66, 71, 2, 48], ⟨345, true, (201931/1000000)⟩⟩, ⟨.polynomial 123, [39, 63, 68, 52, 38, 15, 59], ⟨479, true, (76997/500000)⟩⟩, ⟨.polynomial 153, [82, 64, 79, 0, 39, 65, 33], ⟨468, true, (4083/25000)⟩⟩, ⟨.polynomial 44, [39, 65, 80, 17, 37, 66, 34], ⟨568, true, (182063/500000)⟩⟩, ⟨.polynomial 44, [40, 66, 81, 18, 38, 67, 39], ⟨79, true, (73731/250000)⟩⟩, ⟨.polynomial 45, [23, 84, 78], ⟨25, true, (51631/125000)⟩⟩]
def state67 : List Endpoint := [⟨25, true, (51631/125000)⟩, ⟨79, true, (73731/250000)⟩, ⟨568, true, (182063/500000)⟩, ⟨468, true, (4083/25000)⟩, ⟨479, true, (76997/500000)⟩, ⟨345, true, (201931/1000000)⟩, ⟨47, true, (22237/100000)⟩, ⟨578, true, (292097/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 154, [52, 6, 47], ⟨34, false, (80587/125000)⟩⟩, ⟨.polynomial 155, [11, 86, 19], ⟨35, true, (374489/500000)⟩⟩, ⟨.polynomial 47, [8, 87, 30], ⟨45, true, (48463/100000)⟩⟩, ⟨.polynomial 48, [89, 86, 6], ⟨48, true, (8733/25000)⟩⟩, ⟨.polynomial 138, [10, 5, 8], ⟨49, true, (83911/125000)⟩⟩, ⟨.polynomial 49, [90, 26, 76], ⟨56, true, (346211/1000000)⟩⟩, ⟨.polynomial 49, [57, 27, 77], ⟨57, false, (135277/1000000)⟩⟩, ⟨.polynomial 146, [92, 53, 14], ⟨58, true, (161947/200000)⟩⟩]
def state68 : List Endpoint := [⟨58, true, (161947/200000)⟩, ⟨57, false, (135277/1000000)⟩, ⟨56, true, (346211/1000000)⟩, ⟨49, true, (83911/125000)⟩, ⟨48, true, (8733/25000)⟩, ⟨45, true, (48463/100000)⟩, ⟨35, true, (374489/500000)⟩, ⟨34, false, (80587/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 124, [1, 9, 28], ⟨59, true, (168909/500000)⟩⟩, ⟨.polynomial 50, [34, 92, 79], ⟨18, true, (348481/1000000)⟩⟩, ⟨.polynomial 109, [11, 73, 78], ⟨78, false, (93617/200000)⟩⟩, ⟨.polynomial 109, [57, 12, 79], ⟨89, true, (406281/500000)⟩⟩, ⟨.polynomial 147, [23, 88, 21], ⟨134, true, (500327/1000000)⟩⟩, ⟨.polynomial 148, [31, 48, 21], ⟨135, true, (361011/500000)⟩⟩, ⟨.polynomial 59, [36, 88, 82], ⟨389, true, (413759/1000000)⟩⟩, ⟨.polynomial 60, [43, 87, 23], ⟨145, true, (16667/40000)⟩⟩]
def state69 : List Endpoint := [⟨145, true, (16667/40000)⟩, ⟨389, true, (413759/1000000)⟩, ⟨135, true, (361011/500000)⟩, ⟨134, true, (500327/1000000)⟩, ⟨89, true, (406281/500000)⟩, ⟨78, false, (93617/200000)⟩, ⟨18, true, (348481/1000000)⟩, ⟨59, true, (168909/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨145, true, (16667/40000)⟩, ⟨389, true, (413759/1000000)⟩, ⟨135, true, (361011/500000)⟩, ⟨134, true, (500327/1000000)⟩, ⟨89, true, (406281/500000)⟩, ⟨78, false, (93617/200000)⟩, ⟨18, true, (348481/1000000)⟩, ⟨59, true, (168909/500000)⟩, ⟨58, true, (161947/200000)⟩, ⟨56, true, (346211/1000000)⟩, ⟨49, true, (83911/125000)⟩, ⟨48, true, (8733/25000)⟩, ⟨45, true, (48463/100000)⟩, ⟨35, true, (374489/500000)⟩, ⟨34, false, (80587/125000)⟩, ⟨25, true, (51631/125000)⟩, ⟨79, true, (73731/250000)⟩, ⟨568, true, (182063/500000)⟩, ⟨479, true, (76997/500000)⟩, ⟨345, true, (201931/1000000)⟩, ⟨47, true, (22237/100000)⟩, ⟨578, true, (292097/1000000)⟩, ⟨157, true, (30883/200000)⟩, ⟨37, true, (41931/100000)⟩, ⟨346, true, (91181/500000)⟩, ⟨278, true, (415387/1000000)⟩, ⟨126, true, (183929/1000000)⟩, ⟨356, true, (235957/1000000)⟩, ⟨269, true, (947/4000)⟩, ⟨38, true, (10887/62500)⟩, ⟨357, true, (59167/250000)⟩, ⟨678, true, (160743/1000000)⟩, ⟨579, true, (178171/1000000)⟩, ⟨67, true, (160211/1000000)⟩, ⟨36, true, (157467/1000000)⟩, ⟨268, true, (155477/1000000)⟩, ⟨137, true, (330939/1000000)⟩, ⟨247, true, (82789/250000)⟩, ⟨17, true, (169811/1000000)⟩, ⟨78, true, (212319/500000)⟩, ⟨467, true, (36289/250000)⟩, ⟨56, false, (48561/125000)⟩, ⟨689, false, (9701/25000)⟩, ⟨158, false, (798656878983/1000000000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨128, false, (83843041863/125000000000)⟩, ⟨249, false, (419657568641/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨28, false, (157691431117/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 42, 43, 51, 52, 61, 62, 65, 67, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 62, [40, 18, 53], ⟨469, true, (7843/20000)⟩⟩, ⟨.polynomial 64, [56, 33, 54], ⟨569, true, (364171/1000000)⟩⟩, ⟨.polynomial 125, [19, 0, 44], ⟨589, true, (340257/1000000)⟩⟩, ⟨.polynomial 66, [34, 56, 55], ⟨689, true, (346743/1000000)⟩⟩, ⟨.polynomial 73, [4], ⟨134, false, (23333/40000)⟩⟩, ⟨.polynomial 73, [8], ⟨145, false, (499673/1000000)⟩⟩, ⟨.polynomial 74, [25], ⟨135, false, (798069/1000000)⟩⟩, ⟨.polynomial 74, [9], ⟨345, false, (138989/500000)⟩⟩]
def state70 : List Endpoint := [⟨345, false, (138989/500000)⟩, ⟨135, false, (798069/1000000)⟩, ⟨145, false, (499673/1000000)⟩, ⟨134, false, (23333/40000)⟩, ⟨689, true, (346743/1000000)⟩, ⟨589, true, (340257/1000000)⟩, ⟨569, true, (364171/1000000)⟩, ⟨469, true, (7843/20000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [22, 32, 78, 42, 46, 44, 64], ⟨167, true, (2981/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 36, 18, 43, 20, 70, 66], ⟨468, true, (2597/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [51, 65, 43, 79, 21, 67, 0], ⟨478, true, (34377/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [52, 66, 44, 80, 17, 54, 65], ⟨178, false, (310591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [60, 29, 79, 21, 19, 16], ⟨69, true, (18267/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [61, 30, 80, 22, 60, 10], ⟨689, false, (47479/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 4,5, false⟩, [62, 35, 53, 83, 26, 71], ⟨457, true, (87737/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [62, 11, 2, 82, 63, 22], ⟨56, false, (75913/200000)⟩⟩]
def state71 : List Endpoint := [⟨56, false, (75913/200000)⟩, ⟨457, true, (87737/500000)⟩, ⟨689, false, (47479/125000)⟩, ⟨69, true, (18267/50000)⟩, ⟨178, false, (310591/1000000)⟩, ⟨478, true, (34377/200000)⟩, ⟨468, true, (2597/15625)⟩, ⟨167, true, (2981/20000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,9, false⟩, [63, 12, 3, 83, 63], ⟨69, false, (208133/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [64, 13, 4, 84, 25, 14], ⟨568, true, (72993/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,8, true⟩, [65, 70, 34, 57, 69, 62], ⟨278, false, (243543/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 18, 47, 84, 85, 80, 20], ⟨368, true, (128541/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,7, false⟩, [65, 74, 55, 46, 57, 76, 9], ⟨467, true, (36913/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 0,1, true⟩, [2, 52, 56, 83, 92, 59, 27], ⟨16, true, (166297/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 53, 57, 84, 3], ⟨268, false, (233343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [16, 45, 59, 53, 15, 18], ⟨347, false, (343841/1000000)⟩⟩]
def state72 : List Endpoint := [⟨347, false, (343841/1000000)⟩, ⟨268, false, (233343/1000000)⟩, ⟨16, true, (166297/1000000)⟩, ⟨467, true, (36913/250000)⟩, ⟨368, true, (128541/1000000)⟩, ⟨278, false, (243543/500000)⟩, ⟨568, true, (72993/200000)⟩, ⟨69, false, (208133/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨347, false, (343841/1000000)⟩, ⟨268, false, (233343/1000000)⟩, ⟨16, true, (166297/1000000)⟩, ⟨467, true, (36913/250000)⟩, ⟨368, true, (128541/1000000)⟩, ⟨568, true, (72993/200000)⟩, ⟨69, false, (208133/500000)⟩, ⟨56, false, (75913/200000)⟩, ⟨457, true, (87737/500000)⟩, ⟨689, false, (47479/125000)⟩, ⟨178, false, (310591/1000000)⟩, ⟨478, true, (34377/200000)⟩, ⟨468, true, (2597/15625)⟩, ⟨167, true, (2981/20000)⟩, ⟨135, false, (798069/1000000)⟩, ⟨145, false, (499673/1000000)⟩, ⟨134, false, (23333/40000)⟩, ⟨589, true, (340257/1000000)⟩, ⟨569, true, (364171/1000000)⟩, ⟨389, true, (413759/1000000)⟩, ⟨135, true, (361011/500000)⟩, ⟨78, false, (93617/200000)⟩, ⟨18, true, (348481/1000000)⟩, ⟨58, true, (161947/200000)⟩, ⟨56, true, (346211/1000000)⟩, ⟨49, true, (83911/125000)⟩, ⟨48, true, (8733/25000)⟩, ⟨35, true, (374489/500000)⟩, ⟨25, true, (51631/125000)⟩, ⟨79, true, (73731/250000)⟩, ⟨345, true, (201931/1000000)⟩, ⟨47, true, (22237/100000)⟩, ⟨578, true, (292097/1000000)⟩, ⟨157, true, (30883/200000)⟩, ⟨37, true, (41931/100000)⟩, ⟨278, true, (415387/1000000)⟩, ⟨38, true, (10887/62500)⟩, ⟨36, true, (157467/1000000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨49, false, (644231837/800000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 25, 26, 29, 30, 32, 33, 34, 35, 37, 39, 40, 43, 44, 45, 46, 47, 49, 53, 58, 68, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [15, 33, 47, 8, 61, 24, 2], ⟨67, true, (41467/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [16, 34, 48, 9, 27, 24, 23], ⟨78, true, (434589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [17, 35, 49, 10, 14, 7, 47], ⟨678, true, (83121/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [12, 46, 47, 0, 64, 29, 44], ⟨47, false, (37831/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [13, 47, 48, 1, 6, 26, 63], ⟨17, true, (173499/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,6, true⟩, [14, 48, 49, 2, 63, 11], ⟨67, false, (37931/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 2,8, true⟩, [15, 49, 50, 3, 7, 44], ⟨278, false, (479719/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [16, 50, 51, 4, 16], ⟨678, false, (24229/125000)⟩⟩]
def state73 : List Endpoint := [⟨678, false, (24229/125000)⟩, ⟨278, false, (479719/1000000)⟩, ⟨67, false, (37931/200000)⟩, ⟨17, true, (173499/1000000)⟩, ⟨47, false, (37831/125000)⟩, ⟨678, true, (83121/500000)⟩, ⟨78, true, (434589/1000000)⟩, ⟨67, true, (41467/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 110, [39, 68, 16], ⟨45, true, (122711/250000)⟩⟩, ⟨.polynomial 75, [70, 67, 21], ⟨48, true, (22013/62500)⟩⟩, ⟨.polynomial 76, [70, 9, 56], ⟨56, true, (87967/250000)⟩⟩, ⟨.polynomial 1, [51, 0, 69], ⟨568, false, (411141/1000000)⟩⟩, ⟨.polynomial 127, [72, 10, 44], ⟨58, true, (409843/500000)⟩⟩, ⟨.polynomial 127, [53, 73, 11], ⟨578, false, (16421/50000)⟩⟩, ⟨.polynomial 77, [16, 72, 59], ⟨18, true, (352297/1000000)⟩⟩, ⟨.polynomial 111, [13, 44, 58], ⟨89, true, (822513/1000000)⟩⟩]
def state74 : List Endpoint := [⟨89, true, (822513/1000000)⟩, ⟨18, true, (352297/1000000)⟩, ⟨578, false, (16421/50000)⟩, ⟨58, true, (409843/500000)⟩, ⟨568, false, (411141/1000000)⟩, ⟨56, true, (87967/250000)⟩, ⟨48, true, (22013/62500)⟩, ⟨45, true, (122711/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 111, [55, 14, 59], ⟨79, false, (16421/50000)⟩⟩, ⟨.polynomial 81, [73, 70, 20], ⟨247, true, (83413/250000)⟩⟩, ⟨.polynomial 84, [69, 68, 31], ⟨137, true, (6701/20000)⟩⟩, ⟨.polynomial 85, [70, 23, 64], ⟨138, true, (314541/1000000)⟩⟩, ⟨.polynomial 89, [53, 66, 33], ⟨156, true, (79293/200000)⟩⟩, ⟨.polynomial 91, [18, 65, 64], ⟨689, true, (176121/500000)⟩⟩, ⟨.polynomial 92, [84, 9, 50, 58, 64], ⟨28, true, (44841/250000)⟩⟩, ⟨.polynomial 140, [13, 82, 48, 8, 62], ⟨14, true, (157269/500000)⟩⟩]
def state75 : List Endpoint := [⟨14, true, (157269/500000)⟩, ⟨28, true, (44841/250000)⟩, ⟨689, true, (176121/500000)⟩, ⟨156, true, (79293/200000)⟩, ⟨138, true, (314541/1000000)⟩, ⟨137, true, (6701/20000)⟩, ⟨247, true, (83413/250000)⟩, ⟨79, false, (16421/50000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 12, [54, 4, 76, 44, 40], ⟨358, true, (223997/1000000)⟩⟩, ⟨.polynomial 115, [62, 71, 14, 75, 19], ⟨356, true, (249759/1000000)⟩⟩, ⟨.polynomial 130, [15, 30, 84, 0, 14], ⟨36, true, (33301/200000)⟩⟩, ⟨.polynomial 94, [16, 72, 85, 6, 15], ⟨16, true, (21159/125000)⟩⟩, ⟨.polynomial 95, [17, 6, 86, 46, 16], ⟨69, true, (76767/200000)⟩⟩, ⟨.polynomial 131, [89, 64, 27, 83, 15], ⟨27, true, (240691/1000000)⟩⟩, ⟨.polynomial 132, [0, 74, 59, 83, 24], ⟨279, true, (131323/500000)⟩⟩, ⟨.polynomial 134, [65, 74, 29, 80, 14], ⟨378, true, (241801/1000000)⟩⟩]
def state76 : List Endpoint := [⟨378, true, (241801/1000000)⟩, ⟨279, true, (131323/500000)⟩, ⟨27, true, (240691/1000000)⟩, ⟨69, true, (76767/200000)⟩, ⟨16, true, (21159/125000)⟩, ⟨36, true, (33301/200000)⟩, ⟨356, true, (249759/1000000)⟩, ⟨358, true, (223997/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 156, [27, 43, 30, 79, 42], ⟨47, true, (45229/200000)⟩⟩, ⟨.polynomial 157, [93, 46, 28, 79, 27], ⟨157, true, (79083/500000)⟩⟩, ⟨.polynomial 117, [94, 31, 32, 80, 20], ⟨67, true, (170139/1000000)⟩⟩, ⟨.polynomial 117, [95, 32, 33, 81, 29], ⟨578, true, (2357/8000)⟩⟩, ⟨.polynomial 118, [96, 80, 65, 82, 30], ⟨579, true, (190223/1000000)⟩⟩, ⟨.polynomial 149, [2, 80, 35, 81, 20], ⟨678, true, (171243/1000000)⟩⟩, ⟨.polynomial 158, [20, 81, 7, 49, 31], ⟨479, true, (158789/1000000)⟩⟩, ⟨.polynomial 159, [20, 50, 7, 86, 39], ⟨178, true, (232891/1000000)⟩⟩]
def state77 : List Endpoint := [⟨178, true, (232891/1000000)⟩, ⟨479, true, (158789/1000000)⟩, ⟨678, true, (171243/1000000)⟩, ⟨579, true, (190223/1000000)⟩, ⟨578, true, (2357/8000)⟩, ⟨67, true, (170139/1000000)⟩, ⟨157, true, (79083/500000)⟩, ⟨47, true, (45229/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨178, true, (232891/1000000)⟩, ⟨479, true, (158789/1000000)⟩, ⟨678, true, (171243/1000000)⟩, ⟨579, true, (190223/1000000)⟩, ⟨578, true, (2357/8000)⟩, ⟨67, true, (170139/1000000)⟩, ⟨157, true, (79083/500000)⟩, ⟨47, true, (45229/200000)⟩, ⟨378, true, (241801/1000000)⟩, ⟨279, true, (131323/500000)⟩, ⟨27, true, (240691/1000000)⟩, ⟨69, true, (76767/200000)⟩, ⟨16, true, (21159/125000)⟩, ⟨36, true, (33301/200000)⟩, ⟨358, true, (223997/1000000)⟩, ⟨14, true, (157269/500000)⟩, ⟨28, true, (44841/250000)⟩, ⟨689, true, (176121/500000)⟩, ⟨156, true, (79293/200000)⟩, ⟨137, true, (6701/20000)⟩, ⟨79, false, (16421/50000)⟩, ⟨89, true, (822513/1000000)⟩, ⟨18, true, (352297/1000000)⟩, ⟨578, false, (16421/50000)⟩, ⟨58, true, (409843/500000)⟩, ⟨568, false, (411141/1000000)⟩, ⟨56, true, (87967/250000)⟩, ⟨48, true, (22013/62500)⟩, ⟨45, true, (122711/250000)⟩, ⟨678, false, (24229/125000)⟩, ⟨67, false, (37931/200000)⟩, ⟨17, true, (173499/1000000)⟩, ⟨47, false, (37831/125000)⟩, ⟨78, true, (434589/1000000)⟩, ⟨368, true, (128541/1000000)⟩, ⟨69, false, (208133/500000)⟩, ⟨56, false, (75913/200000)⟩, ⟨689, false, (47479/125000)⟩, ⟨178, false, (310591/1000000)⟩, ⟨478, true, (34377/200000)⟩, ⟨135, false, (798069/1000000)⟩, ⟨589, true, (340257/1000000)⟩, ⟨389, true, (413759/1000000)⟩, ⟨78, false, (93617/200000)⟩, ⟨49, true, (83911/125000)⟩, ⟨35, true, (374489/500000)⟩, ⟨25, true, (51631/125000)⟩, ⟨37, true, (41931/100000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 44, 46, 47, 49, 50, 51, 54, 57, 59, 61, 65, 67, 68, 74, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 150, [59, 4, 8, 55, 29], ⟨357, true, (2059/8000)⟩⟩, ⟨.polynomial 97, [17, 43, 22, 66, 49], ⟨38, true, (22749/125000)⟩⟩, ⟨.polynomial 141, [29, 43, 23, 59, 52], ⟨489, true, (2867/12500)⟩⟩, ⟨.polynomial 142, [30, 20, 69, 0, 52], ⟨468, true, (169849/1000000)⟩⟩, ⟨.polynomial 160, [15, 56, 25, 57, 41], ⟨79, true, (36921/125000)⟩⟩, ⟨.polynomial 161, [61, 71, 5, 74, 44, 17, 35], ⟨148, true, (313217/1000000)⟩⟩, ⟨.polynomial 162, [63, 53, 20, 13, 67, 74, 49], ⟨345, true, (42001/200000)⟩⟩, ⟨.polynomial 101, [62, 5, 66, 31, 6, 73, 50], ⟨356, true, (5003/20000)⟩⟩]
def state78 : List Endpoint := [⟨356, true, (5003/20000)⟩, ⟨345, true, (42001/200000)⟩, ⟨148, true, (313217/1000000)⟩, ⟨79, true, (36921/125000)⟩, ⟨468, true, (169849/1000000)⟩, ⟨489, true, (2867/12500)⟩, ⟨38, true, (22749/125000)⟩, ⟨357, true, (2059/8000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 163, [62, 52, 4, 75, 2, 19, 57], ⟨146, true, (23183/100000)⟩⟩, ⟨.polynomial 164, [11, 76, 9, 20, 63, 4, 58], ⟨167, true, (77561/500000)⟩⟩, ⟨.polynomial 165, [63, 56, 5, 74, 21, 73, 40], ⟨259, true, (1339/2500)⟩⟩, ⟨.polynomial 166, [77, 0, 28, 57, 32, 75, 46], ⟨258, true, (652941/1000000)⟩⟩, ⟨.polynomial 151, [78, 21, 29, 22, 33, 74, 47], ⟨278, true, (13941/31250)⟩⟩, ⟨.polynomial 167, [28, 12, 69, 58, 44, 6, 53], ⟨47, true, (234371/1000000)⟩⟩, ⟨.polynomial 168, [0, 48, 53, 27, 41, 73, 57], ⟨346, true, (4887/25000)⟩⟩, ⟨.polynomial 152, [41, 23, 81, 14, 39, 74, 40], ⟨37, true, (112643/250000)⟩⟩]
def state79 : List Endpoint := [⟨37, true, (112643/250000)⟩, ⟨346, true, (4887/25000)⟩, ⟨47, true, (234371/1000000)⟩, ⟨278, true, (13941/31250)⟩, ⟨258, true, (652941/1000000)⟩, ⟨259, true, (1339/2500)⟩, ⟨167, true, (77561/500000)⟩, ⟨146, true, (23183/100000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 169, [42, 72, 71, 31, 84, 7, 46], ⟨145, true, (220231/500000)⟩⟩, ⟨.polynomial 39, [39, 18, 38, 73, 84, 56, 49], ⟨189, true, (122601/250000)⟩⟩, ⟨.polynomial 170, [72, 86, 84, 24, 40, 73, 41], ⟨16, true, (34177/200000)⟩⟩, ⟨.polynomial 121, [41, 22, 1, 87, 86, 23, 68], ⟨157, true, (20447/125000)⟩⟩, ⟨.polynomial 40, [86, 23, 37, 88, 41, 75, 55], ⟨578, true, (76239/250000)⟩⟩, ⟨.polynomial 171, [49, 75, 78, 2, 48, 39, 71], ⟨146, true, (235019/1000000)⟩⟩, ⟨.polynomial 105, [79, 41, 36, 78, 83, 2, 60], ⟨345, true, (108187/500000)⟩⟩, ⟨.polynomial 44, [49, 75, 89, 26, 47, 76, 43], ⟨568, true, (385619/1000000)⟩⟩]
def state80 : List Endpoint := [⟨568, true, (385619/1000000)⟩, ⟨345, true, (108187/500000)⟩, ⟨146, true, (235019/1000000)⟩, ⟨578, true, (76239/250000)⟩, ⟨157, true, (20447/125000)⟩, ⟨16, true, (34177/200000)⟩, ⟨189, true, (122601/250000)⟩, ⟨145, true, (220231/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨568, true, (385619/1000000)⟩, ⟨345, true, (108187/500000)⟩, ⟨146, true, (235019/1000000)⟩, ⟨578, true, (76239/250000)⟩, ⟨157, true, (20447/125000)⟩, ⟨145, true, (220231/500000)⟩, ⟨37, true, (112643/250000)⟩, ⟨346, true, (4887/25000)⟩, ⟨278, true, (13941/31250)⟩, ⟨258, true, (652941/1000000)⟩, ⟨167, true, (77561/500000)⟩, ⟨356, true, (5003/20000)⟩, ⟨357, true, (2059/8000)⟩, ⟨579, true, (190223/1000000)⟩, ⟨67, true, (170139/1000000)⟩, ⟨378, true, (241801/1000000)⟩, ⟨279, true, (131323/500000)⟩, ⟨27, true, (240691/1000000)⟩, ⟨36, true, (33301/200000)⟩, ⟨58, true, (409843/500000)⟩, ⟨568, false, (411141/1000000)⟩, ⟨56, true, (87967/250000)⟩, ⟨78, true, (434589/1000000)⟩, ⟨56, false, (75913/200000)⟩, ⟨289, false, (414047688911/500000000000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨58, false, (856009/1000000)⟩, ⟨35, false, (826143/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 14, 16, 23, 27, 29, 32, 33, 34, 37, 48, 49, 50, 57, 60, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 86, 87, 90, 92] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 44, [21, 28, 37, 13, 19, 29, 20], ⟨79, true, (308033/1000000)⟩⟩, ⟨.polynomial 45, [18, 39, 37], ⟨25, true, (426691/1000000)⟩⟩, ⟨.polynomial 172, [0, 28, 11], ⟨28, true, (223623/1000000)⟩⟩, ⟨.polynomial 155, [9, 41, 15], ⟨35, true, (800947/1000000)⟩⟩, ⟨.polynomial 155, [31, 42, 16], ⟨37, false, (59471/125000)⟩⟩, ⟨.polynomial 155, [32, 11, 43], ⟨357, false, (282571/1000000)⟩⟩, ⟨.polynomial 49, [44, 20, 36], ⟨56, true, (356139/1000000)⟩⟩, ⟨.polynomial 49, [30, 21, 37], ⟨57, false, (58213/500000)⟩⟩]
def state81 : List Endpoint := [⟨57, false, (58213/500000)⟩, ⟨56, true, (356139/1000000)⟩, ⟨357, false, (282571/1000000)⟩, ⟨37, false, (59471/125000)⟩, ⟨35, true, (800947/1000000)⟩, ⟨28, true, (223623/1000000)⟩, ⟨25, true, (426691/1000000)⟩, ⟨79, true, (308033/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 107, [34, 45, 8], ⟨56, false, (37739/100000)⟩⟩, ⟨.polynomial 107, [2, 46, 9], ⟨58, true, (417379/500000)⟩⟩, ⟨.polynomial 124, [2, 9, 23], ⟨59, true, (38183/100000)⟩⟩, ⟨.polynomial 109, [33, 10, 39], ⟨89, true, (417811/500000)⟩⟩, ⟨.polynomial 173, [28, 36, 40], ⟨278, false, (9449/20000)⟩⟩, ⟨.polynomial 173, [21, 29, 41], ⟨289, true, (400879/500000)⟩⟩, ⟨.polynomial 174, [8, 29, 17], ⟨358, true, (132093/500000)⟩⟩, ⟨.polynomial 58, [49, 48, 25], ⟨137, true, (170561/500000)⟩⟩]
def state82 : List Endpoint := [⟨137, true, (170561/500000)⟩, ⟨358, true, (132093/500000)⟩, ⟨289, true, (400879/500000)⟩, ⟨278, false, (9449/20000)⟩, ⟨89, true, (417811/500000)⟩, ⟨59, true, (38183/100000)⟩, ⟨58, true, (417379/500000)⟩, ⟨56, false, (37739/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 59, [31, 48, 44], ⟨389, true, (427801/1000000)⟩⟩, ⟨.polynomial 73, [22], ⟨134, false, (279769/500000)⟩⟩, ⟨.polynomial 74, [19], ⟨135, false, (391813/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 52, 33, 37, 9, 4, 22], ⟨568, true, (77997/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 7,8, true⟩, [15, 53, 34, 38, 42, 35], ⟨678, true, (8571/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [16, 54, 35, 39, 9, 4, 49], ⟨689, true, (35789/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [13, 52, 36, 60, 18, 33], ⟨357, true, (259021/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [49, 3, 60, 16, 12, 11], ⟨69, true, (19457/50000)⟩⟩]
def state83 : List Endpoint := [⟨69, true, (19457/50000)⟩, ⟨357, true, (259021/1000000)⟩, ⟨689, true, (35789/100000)⟩, ⟨678, true, (8571/50000)⟩, ⟨568, true, (77997/200000)⟩, ⟨135, false, (391813/500000)⟩, ⟨134, false, (279769/500000)⟩, ⟨389, true, (427801/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨69, true, (19457/50000)⟩, ⟨357, true, (259021/1000000)⟩, ⟨689, true, (35789/100000)⟩, ⟨678, true, (8571/50000)⟩, ⟨135, false, (391813/500000)⟩, ⟨134, false, (279769/500000)⟩, ⟨137, true, (170561/500000)⟩, ⟨289, true, (400879/500000)⟩, ⟨278, false, (9449/20000)⟩, ⟨28, true, (223623/1000000)⟩, ⟨146, true, (235019/1000000)⟩, ⟨578, true, (76239/250000)⟩, ⟨157, true, (20447/125000)⟩, ⟨346, true, (4887/25000)⟩, ⟨89, false, (856009/1000000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 5, 6, 8, 10, 11, 21, 26, 27, 28, 31, 49, 55, 57, 58, 59, 60, 61] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [14, 2, 0, 20, 9, 7], ⟨268, true, (903/5000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,7, false⟩, [9, 4, 0, 19, 20, 12], ⟨567, true, (23443/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,7, true⟩, [7, 12, 19, 15, 8, 17], ⟨167, true, (9921/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [7, 15, 9, 4, 7], ⟨357, false, (17433/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [8, 16, 10, 5, 8], ⟨137, false, (361029/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,7, true⟩, [0, 2, 21, 22, 1, 17], ⟨567, false, (9309/100000)⟩⟩]
def state84 : List Endpoint := [⟨567, false, (9309/100000)⟩, ⟨137, false, (361029/1000000)⟩, ⟨357, false, (17433/62500)⟩, ⟨167, true, (9921/62500)⟩, ⟨567, true, (23443/250000)⟩, ⟨268, true, (903/5000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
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
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 4) (u := 0) (low := (23443/250000)) (high := (9309/100000))
    hstate84 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmmmpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmpp
