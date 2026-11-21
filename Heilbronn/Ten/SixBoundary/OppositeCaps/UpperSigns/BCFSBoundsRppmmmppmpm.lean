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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmppmp

/-! The scalar contradiction of the BC/FS route BoundsRppmmmppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppmpm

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-44508611757/1004000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-13790456897941/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((603196448287/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-181442122037/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((7808553395091/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-17552313033/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((18960135066291/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (26005028599/31500500000)⟩, ⟨149, false, (231979/500000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (37006145915109/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (52694326119/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (41123572586767/62750000000000)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨25, false, (1384731543299/2008000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (21626427413233/62750000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (26005028599/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26005028599/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (231979/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((231979/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,7) false (37006145915109/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((37006145915109/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (26005013037/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((26005013037/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52694326119/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52694326119/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41123572586767/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41123572586767/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (27630781/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((27630781/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (420806139/504008000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((420806139/504008000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (68191279487/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((68191279487/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (1384731543299/2008000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1384731543299/2008000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (268021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-268021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (21626427413233/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21626427413233/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.2
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 37, 30], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [73, 60, 71, 67, 21], ⟨13, true, (53067/500000)⟩⟩, ⟨.polynomial 2, [72, 62, 70, 64, 23], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [73, 50, 71, 52, 10], ⟨24, true, (209829/1000000)⟩⟩, ⟨.polynomial 4, [76, 46, 2, 59, 22], ⟨123, true, (112769/1000000)⟩⟩, ⟨.polynomial 5, [48, 42, 47, 44, 9], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [48, 42, 0, 44, 9], ⟨346, true, (127253/1000000)⟩⟩, ⟨.polynomial 7, [47, 43, 46, 45, 10], ⟨356, true, (124107/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (124107/1000000)⟩, ⟨346, true, (127253/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨123, true, (112769/1000000)⟩, ⟨24, true, (209829/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨13, true, (53067/500000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 37, 70, 55, 18], ⟨48, true, (389/2500)⟩⟩, ⟨.polynomial 9, [75, 55, 67, 63, 29], ⟨357, true, (65609/500000)⟩⟩, ⟨.polynomial 10, [5, 40, 59, 47, 16], ⟨127, true, (91297/500000)⟩⟩, ⟨.polynomial 11, [51, 41, 48, 45, 17], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [76, 42, 73, 49, 11], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 13, [1, 85, 50, 84, 3, 83, 17], ⟨27, true, (28679/250000)⟩⟩, ⟨.polynomial 14, [64, 78, 47, 86, 60, 81, 31], ⟨247, true, (101717/1000000)⟩⟩, ⟨.polynomial 15, [53, 0, 51, 64, 52, 63, 27], ⟨167, true, (129181/1000000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (129181/1000000)⟩, ⟨247, true, (101717/1000000)⟩, ⟨27, true, (28679/250000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91297/500000)⟩, ⟨357, true, (65609/500000)⟩, ⟨48, true, (389/2500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 85, 79, 69, 82, 64, 34], ⟨256, true, (122137/1000000)⟩⟩, ⟨.polynomial 17, [84, 63, 60, 3, 80, 69, 34], ⟨247, true, (70771/500000)⟩⟩, ⟨.polynomial 18, [61, 86, 81, 69, 84, 65, 36], ⟨258, true, (152129/500000)⟩⟩, ⟨.polynomial 19, [73, 49, 65, 61, 71, 53, 29], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 20, [66, 49, 64, 54, 1, 50, 30], ⟨578, true, (101199/1000000)⟩⟩, ⟨.polynomial 21, [70, 77, 83, 66, 91, 49, 42], ⟨168, true, (30597/250000)⟩⟩, ⟨.polynomial 22, [8, 80, 68], ⟨25, true, (75179/250000)⟩⟩, ⟨.polynomial 23, [84, 10, 53], ⟨14, true, (288863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (288863/1000000)⟩, ⟨25, true, (75179/250000)⟩, ⟨168, true, (30597/250000)⟩, ⟨578, true, (101199/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨258, true, (152129/500000)⟩, ⟨247, true, (70771/500000)⟩, ⟨256, true, (122137/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 72, 17], ⟨234, true, (313253/1000000)⟩⟩, ⟨.polynomial 25, [63, 61, 9], ⟨137, true, (315181/1000000)⟩⟩, ⟨.polynomial 26, [14, 51, 10], ⟨156, true, (335131/1000000)⟩⟩, ⟨.polynomial 27, [2], ⟨123, true, (313253/1000000)⟩⟩, ⟨.polynomial 28, [70], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 29, [69], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 76, 88, 16, 21, 77, 62], ⟨478, true, (63263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [50, 76, 87, 100, 94, 81, 63], ⟨456, true, (6923/50000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (6923/50000)⟩, ⟨478, true, (63263/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (313253/1000000)⟩, ⟨156, true, (335131/1000000)⟩, ⟨137, true, (315181/1000000)⟩, ⟨234, true, (313253/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [48, 67, 88, 97, 8, 74, 61], ⟨146, true, (175393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 68, 89, 98, 20, 7, 56], ⟨167, true, (132207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [49, 67, 92, 95, 103, 82, 17], ⟨267, true, (48567/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 28, 83, 88, 12, 101, 98], ⟨56, true, (68333/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 29, 84, 89, 82, 16, 69], ⟨567, true, (49991/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [48, 73, 2, 90, 84, 78, 6], ⟨468, true, (25521/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [47, 0, 83, 86, 108, 14, 35], ⟨16, true, (125157/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 27, 28, 85, 14, 82, 81], ⟨347, true, (13353/62500)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (13353/62500)⟩, ⟨16, true, (125157/1000000)⟩, ⟨468, true, (25521/200000)⟩, ⟨567, true, (49991/500000)⟩, ⟨56, true, (68333/200000)⟩, ⟨267, true, (48567/500000)⟩, ⟨167, true, (132207/1000000)⟩, ⟨146, true, (175393/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (13353/62500)⟩, ⟨16, true, (125157/1000000)⟩, ⟨567, true, (49991/500000)⟩, ⟨56, true, (68333/200000)⟩, ⟨267, true, (48567/500000)⟩, ⟨167, true, (132207/1000000)⟩, ⟨146, true, (175393/500000)⟩, ⟨456, true, (6923/50000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (313253/1000000)⟩, ⟨156, true, (335131/1000000)⟩, ⟨137, true, (315181/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨25, true, (75179/250000)⟩, ⟨168, true, (30597/250000)⟩, ⟨578, true, (101199/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨247, true, (70771/500000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91297/500000)⟩, ⟨356, true, (124107/1000000)⟩, ⟨158, false, (26005028599/31500500000)⟩, ⟨149, false, (231979/500000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 28, 29, 32, 40, 41, 42, 44, 45, 46, 48, 50, 52, 53, 54, 56, 57, 59, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 96, 97, 98, 101, 103, 105, 106, 108, 110, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [28, 19, 20, 55, 57, 7, 6], ⟨467, true, (66029/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [29, 20, 21, 56, 57, 45, 42], ⟨478, true, (139357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [29, 44, 14, 2, 29], ⟨137, false, (569847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [30, 45, 15, 3, 53, 49], ⟨157, true, (3689/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [29, 15, 53, 25, 31, 50], ⟨146, false, (646283/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [30, 16, 54, 26, 31, 48, 28], ⟨469, false, (676883/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [31, 2, 18, 23, 77, 20, 76], ⟨27, true, (167693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [32, 3, 19, 24, 32], ⟨157, false, (418761/1000000)⟩⟩]
def state5 : List Endpoint := [⟨157, false, (418761/1000000)⟩, ⟨27, true, (167693/1000000)⟩, ⟨469, false, (676883/1000000)⟩, ⟨146, false, (646283/1000000)⟩, ⟨157, true, (3689/31250)⟩, ⟨137, false, (569847/1000000)⟩, ⟨478, true, (139357/1000000)⟩, ⟨467, true, (66029/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [5, 13, 56, 57, 18, 69], ⟨236, true, (6041/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 14, 57, 58, 61, 9], ⟨346, true, (148129/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 15, 58, 59, 61, 51, 8], ⟨468, true, (130921/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [8, 16, 59, 60, 36, 3], ⟨156, false, (329373/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [36, 27, 59, 61, 83, 82, 81], ⟨26, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 18, 12, 55, 56, 52, 51], ⟨579, true, (23953/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 50, 54, 13, 27, 15, 77], ⟨17, true, (15541/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 20, 17, 11, 68, 67, 5], ⟨347, true, (42901/200000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (42901/200000)⟩, ⟨17, true, (15541/125000)⟩, ⟨579, true, (23953/200000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨156, false, (329373/500000)⟩, ⟨468, true, (130921/1000000)⟩, ⟨346, true, (148129/1000000)⟩, ⟨236, true, (6041/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 53, 32, 12, 19, 17, 78], ⟨67, true, (62477/500000)⟩⟩, ⟨.polynomial 30, [10, 81, 72], ⟨25, true, (353693/1000000)⟩⟩, ⟨.polynomial 31, [85, 1, 66], ⟨37, true, (155477/500000)⟩⟩, ⟨.polynomial 32, [84, 4, 61], ⟨14, true, (38791/125000)⟩⟩, ⟨.polynomial 33, [11, 77, 10], ⟨234, true, (67557/200000)⟩⟩, ⟨.polynomial 34, [12, 25, 69], ⟨237, true, (28679/100000)⟩⟩, ⟨.polynomial 35, [79, 76, 11], ⟨248, true, (316921/1000000)⟩⟩, ⟨.polynomial 0, [50, 7, 65], ⟨137, false, (56899/100000)⟩⟩]
def state7 : List Endpoint := [⟨137, false, (56899/100000)⟩, ⟨248, true, (316921/1000000)⟩, ⟨237, true, (28679/100000)⟩, ⟨234, true, (67557/200000)⟩, ⟨14, true, (38791/125000)⟩, ⟨37, true, (155477/500000)⟩, ⟨25, true, (353693/1000000)⟩, ⟨67, true, (62477/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨137, false, (56899/100000)⟩, ⟨248, true, (316921/1000000)⟩, ⟨237, true, (28679/100000)⟩, ⟨234, true, (67557/200000)⟩, ⟨14, true, (38791/125000)⟩, ⟨37, true, (155477/500000)⟩, ⟨25, true, (353693/1000000)⟩, ⟨347, true, (42901/200000)⟩, ⟨579, true, (23953/200000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨478, true, (139357/1000000)⟩, ⟨467, true, (66029/500000)⟩, ⟨567, true, (49991/500000)⟩, ⟨167, true, (132207/1000000)⟩, ⟨456, true, (6923/50000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (313253/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨247, true, (70771/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 22, 23, 26, 29, 31, 32, 33, 34, 41, 42, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [40, 39, 13], ⟨137, true, (318207/1000000)⟩⟩, ⟨.polynomial 37, [34, 12, 14], ⟨146, true, (71453/200000)⟩⟩, ⟨.polynomial 38, [35, 12, 33], ⟨148, true, (325357/1000000)⟩⟩, ⟨.polynomial 39, [15, 11, 33], ⟨569, true, (312747/1000000)⟩⟩, ⟨.polynomial 40, [21, 43, 6, 44, 4], ⟨236, true, (3923/40000)⟩⟩, ⟨.polynomial 6, [48, 44, 12, 45, 5], ⟨346, true, (37123/250000)⟩⟩, ⟨.polynomial 7, [47, 45, 24, 46, 6], ⟨356, true, (34183/250000)⟩⟩, ⟨.polynomial 41, [65, 50, 11, 24, 30], ⟨13, true, (36909/200000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (36909/200000)⟩, ⟨356, true, (34183/250000)⟩, ⟨346, true, (37123/250000)⟩, ⟨236, true, (3923/40000)⟩, ⟨569, true, (312747/1000000)⟩, ⟨148, true, (325357/1000000)⟩, ⟨146, true, (71453/200000)⟩, ⟨137, true, (318207/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [0, 41, 12, 7, 29], ⟨17, true, (33061/250000)⟩⟩, ⟨.polynomial 43, [26, 7, 57, 49, 30], ⟨126, true, (2307/12500)⟩⟩, ⟨.polynomial 10, [27, 43, 58, 9, 31], ⟨127, true, (45569/200000)⟩⟩, ⟨.polynomial 11, [52, 44, 10, 48, 32], ⟨157, true, (59237/500000)⟩⟩, ⟨.polynomial 15, [52, 31, 51, 60, 11, 59, 36], ⟨167, true, (70159/500000)⟩⟩, ⟨.polynomial 44, [19, 12, 59, 5, 66, 30, 33], ⟨27, true, (7249/40000)⟩⟩, ⟨.polynomial 45, [63, 54, 28, 31, 61, 55, 35], ⟨256, true, (35387/250000)⟩⟩, ⟨.polynomial 46, [64, 14, 51, 32, 61, 58, 35], ⟨247, true, (42481/250000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (42481/250000)⟩, ⟨256, true, (35387/250000)⟩, ⟨27, true, (7249/40000)⟩, ⟨167, true, (70159/500000)⟩, ⟨157, true, (59237/500000)⟩, ⟨127, true, (45569/200000)⟩, ⟨126, true, (2307/12500)⟩, ⟨17, true, (33061/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [63, 15, 27, 33, 0, 56, 37], ⟨267, true, (98989/1000000)⟩⟩, ⟨.polynomial 48, [20, 5, 60, 63, 34, 53, 40], ⟨357, true, (152531/1000000)⟩⟩, ⟨.polynomial 22, [4, 71, 64], ⟨25, true, (14689/40000)⟩⟩, ⟨.polynomial 23, [73, 10, 52], ⟨14, true, (79561/250000)⟩⟩, ⟨.polynomial 24, [15, 67, 14], ⟨234, true, (339567/1000000)⟩⟩, ⟨.polynomial 49, [16, 4, 60], ⟨237, true, (18129/62500)⟩⟩, ⟨.polynomial 25, [62, 61, 9], ⟨137, true, (163159/500000)⟩⟩, ⟨.polynomial 26, [11, 35, 10], ⟨156, true, (179387/500000)⟩⟩]
def state10 : List Endpoint := [⟨156, true, (179387/500000)⟩, ⟨137, true, (163159/500000)⟩, ⟨237, true, (18129/62500)⟩, ⟨234, true, (339567/1000000)⟩, ⟨14, true, (79561/250000)⟩, ⟨25, true, (14689/40000)⟩, ⟨357, true, (152531/1000000)⟩, ⟨267, true, (98989/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [3], ⟨123, true, (339567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 63, 76, 81, 5, 68, 22], ⟨146, true, (191467/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [52, 59, 17, 80, 35, 73, 16], ⟨267, true, (26851/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 21, 74, 22, 13, 32, 81], ⟨67, true, (71781/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 22, 75, 23, 74, 10, 64], ⟨567, true, (25347/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 17, 18, 75, 8, 73, 72], ⟨347, true, (21869/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [52, 18, 19, 76, 77, 44, 4], ⟨467, true, (27633/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [53, 19, 20, 77, 32, 66, 28], ⟨478, true, (30251/200000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (30251/200000)⟩, ⟨467, true, (27633/200000)⟩, ⟨347, true, (21869/100000)⟩, ⟨567, true, (25347/250000)⟩, ⟨67, true, (71781/500000)⟩, ⟨267, true, (26851/250000)⟩, ⟨146, true, (191467/500000)⟩, ⟨123, true, (339567/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [53, 6, 72, 26, 7, 80], ⟨126, true, (20523/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 66, 10, 3, 25, 13], ⟨17, true, (138063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 67, 11, 4, 9, 82], ⟨127, true, (235597/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [56, 68, 12, 5, 56], ⟨137, false, (112961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [57, 69, 13, 6, 77, 73], ⟨157, true, (119617/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [57, 13, 77, 30, 96, 18, 95], ⟨26, true, (7631/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [58, 14, 78, 31, 59, 75], ⟨146, false, (316829/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [59, 2, 16, 21, 98, 20, 97], ⟨27, true, (195093/1000000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (195093/1000000)⟩, ⟨146, false, (316829/500000)⟩, ⟨26, true, (7631/62500)⟩, ⟨157, true, (119617/1000000)⟩, ⟨137, false, (112961/200000)⟩, ⟨127, true, (235597/1000000)⟩, ⟨17, true, (138063/1000000)⟩, ⟨126, true, (20523/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨27, true, (195093/1000000)⟩, ⟨146, false, (316829/500000)⟩, ⟨26, true, (7631/62500)⟩, ⟨157, true, (119617/1000000)⟩, ⟨137, false, (112961/200000)⟩, ⟨127, true, (235597/1000000)⟩, ⟨17, true, (138063/1000000)⟩, ⟨126, true, (20523/100000)⟩, ⟨478, true, (30251/200000)⟩, ⟨467, true, (27633/200000)⟩, ⟨347, true, (21869/100000)⟩, ⟨567, true, (25347/250000)⟩, ⟨67, true, (71781/500000)⟩, ⟨267, true, (26851/250000)⟩, ⟨123, true, (339567/1000000)⟩, ⟨137, true, (163159/500000)⟩, ⟨237, true, (18129/62500)⟩, ⟨357, true, (152531/1000000)⟩, ⟨247, true, (42481/250000)⟩, ⟨256, true, (35387/250000)⟩, ⟨167, true, (70159/500000)⟩, ⟨13, true, (36909/200000)⟩, ⟨569, true, (312747/1000000)⟩, ⟨148, true, (325357/1000000)⟩, ⟨456, true, (6923/50000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 22, 24, 25, 27, 32, 36, 37, 54, 55, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 20, 46, 47, 14, 16], ⟨236, true, (51837/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 21, 47, 48, 51, 11], ⟨346, true, (75141/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 22, 48, 49, 50, 19], ⟨356, true, (34847/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 23, 49, 50, 52, 26, 11], ⟨468, true, (140851/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 24, 13, 44, 45, 43, 26], ⟨579, true, (125251/1000000)⟩⟩, ⟨.polynomial 30, [5, 64, 58], ⟨25, true, (381093/1000000)⟩⟩, ⟨.polynomial 32, [66, 12, 46], ⟨14, true, (324063/1000000)⟩⟩, ⟨.polynomial 50, [6, 26, 4], ⟨235, true, (38461/100000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (38461/100000)⟩, ⟨14, true, (324063/1000000)⟩, ⟨25, true, (381093/1000000)⟩, ⟨579, true, (125251/1000000)⟩, ⟨468, true, (140851/1000000)⟩, ⟨356, true, (34847/250000)⟩, ⟨346, true, (75141/500000)⟩, ⟨236, true, (51837/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [7, 21, 54], ⟨237, true, (152039/500000)⟩⟩, ⟨.polynomial 35, [63, 61, 5], ⟨248, true, (326851/1000000)⟩⟩, ⟨.polynomial 38, [50, 18, 48], ⟨148, true, (67451/200000)⟩⟩, ⟨.polynomial 39, [22, 6, 48], ⟨569, true, (319639/1000000)⟩⟩, ⟨.polynomial 51, [74, 59, 33, 9, 39], ⟨36, true, (12873/125000)⟩⟩, ⟨.polynomial 40, [27, 59, 4, 60, 17], ⟨236, true, (105981/1000000)⟩⟩, ⟨.polynomial 52, [8, 65, 75, 6, 49], ⟨245, true, (88063/500000)⟩⟩, ⟨.polynomial 41, [78, 65, 8, 29, 45], ⟨13, true, (199183/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (199183/1000000)⟩, ⟨245, true, (88063/500000)⟩, ⟨236, true, (105981/1000000)⟩, ⟨36, true, (12873/125000)⟩, ⟨569, true, (319639/1000000)⟩, ⟨148, true, (67451/200000)⟩, ⟨248, true, (326851/1000000)⟩, ⟨237, true, (152039/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [0, 56, 9, 31, 44], ⟨17, true, (70891/500000)⟩⟩, ⟨.polynomial 15, [64, 35, 63, 72, 32, 71, 48], ⟨167, true, (7273/50000)⟩⟩, ⟨.polynomial 44, [12, 33, 71, 2, 77, 32, 45], ⟨27, true, (49761/250000)⟩⟩, ⟨.polynomial 45, [4, 66, 43, 33, 73, 67, 47], ⟨256, true, (29193/200000)⟩⟩, ⟨.polynomial 46, [5, 35, 63, 34, 73, 70, 47], ⟨247, true, (175237/1000000)⟩⟩, ⟨.polynomial 19, [13, 61, 74, 71, 12, 65, 51], ⟨357, true, (39323/250000)⟩⟩, ⟨.polynomial 22, [3, 81, 75], ⟨25, true, (96261/250000)⟩⟩, ⟨.polynomial 53, [10, 35, 69], ⟨37, true, (169773/500000)⟩⟩]
def state15 : List Endpoint := [⟨37, true, (169773/500000)⟩, ⟨25, true, (96261/250000)⟩, ⟨357, true, (39323/250000)⟩, ⟨247, true, (175237/1000000)⟩, ⟨256, true, (29193/200000)⟩, ⟨27, true, (49761/250000)⟩, ⟨167, true, (7273/50000)⟩, ⟨17, true, (70891/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [84, 7, 64], ⟨14, true, (163891/500000)⟩⟩, ⟨.polynomial 24, [11, 79, 23], ⟨234, true, (349263/1000000)⟩⟩, ⟨.polynomial 49, [12, 39, 72], ⟨237, true, (61277/200000)⟩⟩, ⟨.polynomial 25, [74, 73, 9], ⟨137, true, (16573/50000)⟩⟩, ⟨.polynomial 26, [31, 39, 10], ⟨156, true, (73293/200000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (349263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 82, 87, 32, 91, 15, 72], ⟨456, true, (138879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 76, 88, 18, 6, 81, 20], ⟨146, true, (391431/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (391431/1000000)⟩, ⟨456, true, (138879/1000000)⟩, ⟨123, true, (349263/1000000)⟩, ⟨156, true, (73293/200000)⟩, ⟨137, true, (16573/50000)⟩, ⟨237, true, (61277/200000)⟩, ⟨234, true, (349263/1000000)⟩, ⟨14, true, (163891/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 72, 15, 92, 34, 86, 39], ⟨267, true, (55227/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 31, 87, 19, 14, 9, 93], ⟨67, true, (151887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 32, 88, 20, 87, 12, 77], ⟨567, true, (102059/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 38, 40, 88, 9, 86, 85], ⟨347, true, (27549/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [65, 39, 41, 89, 90, 5, 4], ⟨467, true, (139667/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [66, 40, 42, 90, 27, 79, 26], ⟨478, true, (154341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [66, 6, 85, 36, 8, 93], ⟨126, true, (53213/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [67, 79, 11, 3, 23, 14], ⟨17, true, (14509/100000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (14509/100000)⟩, ⟨126, true, (53213/250000)⟩, ⟨478, true, (154341/1000000)⟩, ⟨467, true, (139667/1000000)⟩, ⟨347, true, (27549/125000)⟩, ⟨567, true, (102059/1000000)⟩, ⟨67, true, (151887/1000000)⟩, ⟨267, true, (55227/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨17, true, (14509/100000)⟩, ⟨126, true, (53213/250000)⟩, ⟨478, true, (154341/1000000)⟩, ⟨467, true, (139667/1000000)⟩, ⟨347, true, (27549/125000)⟩, ⟨567, true, (102059/1000000)⟩, ⟨67, true, (151887/1000000)⟩, ⟨267, true, (55227/500000)⟩, ⟨456, true, (138879/1000000)⟩, ⟨123, true, (349263/1000000)⟩, ⟨156, true, (73293/200000)⟩, ⟨137, true, (16573/50000)⟩, ⟨237, true, (61277/200000)⟩, ⟨25, true, (96261/250000)⟩, ⟨357, true, (39323/250000)⟩, ⟨247, true, (175237/1000000)⟩, ⟨256, true, (29193/200000)⟩, ⟨167, true, (7273/50000)⟩, ⟨13, true, (199183/1000000)⟩, ⟨569, true, (319639/1000000)⟩, ⟨148, true, (67451/200000)⟩, ⟨356, true, (34847/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 22, 24, 28, 29, 37, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [25, 37, 11, 4, 9, 52], ⟨127, true, (239771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [26, 38, 12, 5, 26], ⟨137, false, (563103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [27, 39, 13, 6, 47, 43], ⟨157, true, (60171/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [27, 13, 47, 24, 64, 16, 63], ⟨26, true, (123987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [28, 14, 48, 25, 29, 45], ⟨146, false, (315501/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [29, 2, 16, 19, 66, 18, 65], ⟨27, true, (203441/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 23, 49, 50, 15, 18], ⟨236, true, (27071/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 24, 50, 51, 54, 11], ⟨346, true, (151017/1000000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (151017/1000000)⟩, ⟨236, true, (27071/250000)⟩, ⟨27, true, (203441/1000000)⟩, ⟨146, false, (315501/500000)⟩, ⟨26, true, (123987/1000000)⟩, ⟨157, true, (60171/500000)⟩, ⟨137, false, (563103/1000000)⟩, ⟨127, true, (239771/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 25, 51, 52, 53, 22], ⟨356, true, (35149/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 26, 52, 53, 55, 29, 11], ⟨468, true, (143471/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 27, 13, 47, 48, 46, 29], ⟨579, true, (126403/1000000)⟩⟩, ⟨.polynomial 30, [5, 67, 61], ⟨25, true, (389441/1000000)⟩⟩, ⟨.polynomial 32, [69, 12, 49], ⟨14, true, (33109/100000)⟩⟩, ⟨.polynomial 50, [6, 29, 4], ⟨235, true, (78969/200000)⟩⟩, ⟨.polynomial 34, [7, 21, 57], ⟨237, true, (155869/500000)⟩⟩, ⟨.polynomial 35, [66, 64, 5], ⟨248, true, (329471/1000000)⟩⟩]
def state19 : List Endpoint := [⟨248, true, (329471/1000000)⟩, ⟨237, true, (155869/500000)⟩, ⟨235, true, (78969/200000)⟩, ⟨14, true, (33109/100000)⟩, ⟨25, true, (389441/1000000)⟩, ⟨579, true, (126403/1000000)⟩, ⟨468, true, (143471/1000000)⟩, ⟨356, true, (35149/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [53, 18, 51], ⟨148, true, (340341/1000000)⟩⟩, ⟨.polynomial 39, [22, 6, 51], ⟨569, true, (160731/500000)⟩⟩, ⟨.polynomial 51, [77, 62, 36, 9, 42], ⟨36, true, (52793/500000)⟩⟩, ⟨.polynomial 40, [28, 62, 4, 63, 17], ⟨236, true, (6823/62500)⟩⟩, ⟨.polynomial 52, [8, 68, 78, 6, 52], ⟨245, true, (2257/12500)⟩⟩, ⟨.polynomial 41, [81, 68, 8, 30, 48], ⟨13, true, (3212/15625)⟩⟩, ⟨.polynomial 42, [0, 59, 9, 33, 47], ⟨17, true, (73509/500000)⟩⟩, ⟨.polynomial 15, [67, 38, 66, 75, 34, 74, 51], ⟨167, true, (146933/1000000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (146933/1000000)⟩, ⟨17, true, (73509/500000)⟩, ⟨13, true, (3212/15625)⟩, ⟨245, true, (2257/12500)⟩, ⟨236, true, (6823/62500)⟩, ⟨36, true, (52793/500000)⟩, ⟨569, true, (160731/500000)⟩, ⟨148, true, (340341/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [12, 35, 74, 2, 80, 33, 48], ⟨27, true, (206143/1000000)⟩⟩, ⟨.polynomial 45, [4, 69, 33, 34, 76, 70, 50], ⟨256, true, (74067/500000)⟩⟩, ⟨.polynomial 46, [5, 37, 66, 35, 76, 73, 50], ⟨247, true, (5593/31250)⟩⟩, ⟨.polynomial 19, [13, 64, 77, 74, 12, 68, 54], ⟨357, true, (79729/500000)⟩⟩, ⟨.polynomial 22, [3, 84, 78], ⟨25, true, (392143/1000000)⟩⟩, ⟨.polynomial 53, [10, 35, 72], ⟨37, true, (350473/1000000)⟩⟩, ⟨.polynomial 23, [87, 7, 67], ⟨14, true, (166509/500000)⟩⟩, ⟨.polynomial 24, [11, 82, 23], ⟨234, true, (70637/200000)⟩⟩]
def state21 : List Endpoint := [⟨234, true, (70637/200000)⟩, ⟨14, true, (166509/500000)⟩, ⟨37, true, (350473/1000000)⟩, ⟨25, true, (392143/1000000)⟩, ⟨357, true, (79729/500000)⟩, ⟨247, true, (5593/31250)⟩, ⟨256, true, (74067/500000)⟩, ⟨27, true, (206143/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [12, 39, 75], ⟨237, true, (156311/500000)⟩⟩, ⟨.polynomial 25, [77, 76, 9], ⟨137, true, (332933/1000000)⟩⟩, ⟨.polynomial 26, [31, 39, 10], ⟨156, true, (184667/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (70637/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 85, 90, 32, 94, 15, 75], ⟨456, true, (27927/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 79, 91, 18, 6, 84, 20], ⟨146, true, (79083/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [68, 75, 15, 95, 34, 89, 39], ⟨267, true, (111629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [67, 31, 90, 19, 14, 9, 96], ⟨67, true, (155169/1000000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (155169/1000000)⟩, ⟨267, true, (111629/1000000)⟩, ⟨146, true, (79083/200000)⟩, ⟨456, true, (27927/200000)⟩, ⟨123, true, (70637/200000)⟩, ⟨156, true, (184667/500000)⟩, ⟨137, true, (332933/1000000)⟩, ⟨237, true, (156311/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨67, true, (155169/1000000)⟩, ⟨267, true, (111629/1000000)⟩, ⟨146, true, (79083/200000)⟩, ⟨456, true, (27927/200000)⟩, ⟨123, true, (70637/200000)⟩, ⟨156, true, (184667/500000)⟩, ⟨137, true, (332933/1000000)⟩, ⟨237, true, (156311/500000)⟩, ⟨234, true, (70637/200000)⟩, ⟨14, true, (166509/500000)⟩, ⟨25, true, (392143/1000000)⟩, ⟨357, true, (79729/500000)⟩, ⟨247, true, (5593/31250)⟩, ⟨256, true, (74067/500000)⟩, ⟨167, true, (146933/1000000)⟩, ⟨13, true, (3212/15625)⟩, ⟨236, true, (6823/62500)⟩, ⟨569, true, (160731/500000)⟩, ⟨148, true, (340341/1000000)⟩, ⟨248, true, (329471/1000000)⟩, ⟨356, true, (35149/250000)⟩, ⟨346, true, (151017/1000000)⟩, ⟨157, true, (60171/500000)⟩, ⟨127, true, (239771/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 20, 22, 23, 24, 31, 32, 37, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [30, 21, 53, 16, 52, 11, 42], ⟨567, true, (25591/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [29, 23, 24, 53, 9, 51, 50], ⟨347, true, (221161/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [30, 24, 25, 54, 55, 5, 4], ⟨467, true, (140567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [31, 25, 26, 55, 22, 44, 21], ⟨478, true, (6211/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [31, 6, 50, 25, 8, 58], ⟨126, true, (216209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [32, 44, 11, 3, 20, 14], ⟨17, true, (148307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 45, 12, 4, 10, 60], ⟨127, true, (3767/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [34, 46, 13, 5, 34], ⟨137, false, (281167/500000)⟩⟩]
def state23 : List Endpoint := [⟨137, false, (281167/500000)⟩, ⟨127, true, (3767/15625)⟩, ⟨17, true, (148307/1000000)⟩, ⟨126, true, (216209/1000000)⟩, ⟨478, true, (6211/40000)⟩, ⟨467, true, (140567/1000000)⟩, ⟨347, true, (221161/1000000)⟩, ⟨567, true, (25591/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 47, 14, 6, 55, 51], ⟨157, true, (120549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [35, 14, 55, 29, 72, 19, 71], ⟨26, true, (6237/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [36, 15, 56, 30, 37, 53], ⟨146, false, (314897/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [37, 2, 17, 22, 74, 21, 73], ⟨27, true, (51657/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 26, 57, 58, 16, 19], ⟨236, true, (3441/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 27, 58, 59, 62, 11], ⟨346, true, (151351/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 28, 59, 60, 61, 25], ⟨356, true, (70573/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 29, 60, 61, 63, 33, 11], ⟨468, true, (36051/250000)⟩⟩]
def state24 : List Endpoint := [⟨468, true, (36051/250000)⟩, ⟨356, true, (70573/500000)⟩, ⟨346, true, (151351/1000000)⟩, ⟨236, true, (3441/31250)⟩, ⟨27, true, (51657/250000)⟩, ⟨146, false, (314897/500000)⟩, ⟨26, true, (6237/50000)⟩, ⟨157, true, (120549/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 30, 13, 55, 56, 54, 33], ⟨579, true, (7921/62500)⟩⟩, ⟨.polynomial 30, [5, 75, 69], ⟨25, true, (98157/250000)⟩⟩, ⟨.polynomial 32, [77, 12, 57], ⟨14, true, (334307/1000000)⟩⟩, ⟨.polynomial 50, [6, 32, 4], ⟨235, true, (12481/31250)⟩⟩, ⟨.polynomial 34, [7, 21, 65], ⟨237, true, (314741/1000000)⟩⟩, ⟨.polynomial 35, [74, 72, 5], ⟨248, true, (82551/250000)⟩⟩, ⟨.polynomial 38, [61, 18, 59], ⟨148, true, (13651/40000)⟩⟩, ⟨.polynomial 39, [22, 6, 59], ⟨569, true, (3221/10000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (3221/10000)⟩, ⟨148, true, (13651/40000)⟩, ⟨248, true, (82551/250000)⟩, ⟨237, true, (314741/1000000)⟩, ⟨235, true, (12481/31250)⟩, ⟨14, true, (334307/1000000)⟩, ⟨25, true, (98157/250000)⟩, ⟨579, true, (7921/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 51, [85, 70, 39, 9, 50], ⟨36, true, (5337/50000)⟩⟩, ⟨.polynomial 40, [29, 70, 4, 71, 17], ⟨236, true, (110463/1000000)⟩⟩, ⟨.polynomial 52, [8, 76, 86, 6, 60], ⟨245, true, (22807/125000)⟩⟩, ⟨.polynomial 41, [89, 76, 8, 31, 56], ⟨13, true, (104173/500000)⟩⟩, ⟨.polynomial 42, [0, 67, 9, 34, 55], ⟨17, true, (149091/1000000)⟩⟩, ⟨.polynomial 15, [75, 41, 74, 83, 35, 82, 59], ⟨167, true, (36917/250000)⟩⟩, ⟨.polynomial 44, [12, 36, 82, 2, 88, 34, 56], ⟨27, true, (208719/1000000)⟩⟩, ⟨.polynomial 45, [4, 77, 34, 35, 84, 78, 58], ⟨256, true, (74631/500000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (74631/500000)⟩, ⟨27, true, (208719/1000000)⟩, ⟨167, true, (36917/250000)⟩, ⟨17, true, (149091/1000000)⟩, ⟨13, true, (104173/500000)⟩, ⟨245, true, (22807/125000)⟩, ⟨236, true, (110463/1000000)⟩, ⟨36, true, (5337/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨256, true, (74631/500000)⟩, ⟨27, true, (208719/1000000)⟩, ⟨167, true, (36917/250000)⟩, ⟨17, true, (149091/1000000)⟩, ⟨13, true, (104173/500000)⟩, ⟨245, true, (22807/125000)⟩, ⟨236, true, (110463/1000000)⟩, ⟨36, true, (5337/50000)⟩, ⟨569, true, (3221/10000)⟩, ⟨148, true, (13651/40000)⟩, ⟨248, true, (82551/250000)⟩, ⟨237, true, (314741/1000000)⟩, ⟨235, true, (12481/31250)⟩, ⟨356, true, (70573/500000)⟩, ⟨346, true, (151351/1000000)⟩, ⟨26, true, (6237/50000)⟩, ⟨157, true, (120549/1000000)⟩, ⟨127, true, (3767/15625)⟩, ⟨126, true, (216209/1000000)⟩, ⟨567, true, (25591/250000)⟩, ⟨67, true, (155169/1000000)⟩, ⟨267, true, (111629/1000000)⟩, ⟨123, true, (70637/200000)⟩, ⟨137, true, (332933/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 22, 23, 25, 27, 31, 32, 33, 36, 38, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 46, [5, 23, 42, 22, 52, 49, 26], ⟨247, true, (2819/15625)⟩⟩, ⟨.polynomial 19, [13, 40, 53, 50, 12, 44, 30], ⟨357, true, (160363/1000000)⟩⟩, ⟨.polynomial 22, [3, 60, 54], ⟨25, true, (394719/1000000)⟩⟩, ⟨.polynomial 53, [10, 23, 48], ⟨37, true, (354909/1000000)⟩⟩, ⟨.polynomial 23, [63, 7, 43], ⟨14, true, (335091/1000000)⟩⟩, ⟨.polynomial 24, [11, 58, 19], ⟨234, true, (177407/500000)⟩⟩, ⟨.polynomial 49, [12, 27, 51], ⟨237, true, (78773/250000)⟩⟩, ⟨.polynomial 25, [53, 52, 9], ⟨137, true, (83417/250000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (83417/250000)⟩, ⟨237, true, (78773/250000)⟩, ⟨234, true, (177407/500000)⟩, ⟨14, true, (335091/1000000)⟩, ⟨37, true, (354909/1000000)⟩, ⟨25, true, (394719/1000000)⟩, ⟨357, true, (160363/1000000)⟩, ⟨247, true, (2819/15625)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 26, [24, 27, 10], ⟨156, true, (370581/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (177407/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [45, 61, 66, 25, 70, 15, 51], ⟨456, true, (69979/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [44, 55, 67, 18, 6, 60, 20], ⟨146, true, (99233/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [44, 51, 15, 71, 27, 65, 30], ⟨267, true, (112137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 27, 66, 19, 14, 9, 72], ⟨67, true, (156443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 28, 67, 20, 66, 12, 56], ⟨567, true, (25623/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [43, 31, 32, 67, 9, 65, 64], ⟨347, true, (221457/1000000)⟩⟩]
def state28 : List Endpoint := [⟨347, true, (221457/1000000)⟩, ⟨567, true, (25623/250000)⟩, ⟨67, true, (156443/1000000)⟩, ⟨267, true, (112137/1000000)⟩, ⟨146, true, (99233/250000)⟩, ⟨456, true, (69979/500000)⟩, ⟨123, true, (177407/500000)⟩, ⟨156, true, (370581/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [44, 32, 33, 68, 69, 5, 4], ⟨467, true, (70453/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [45, 33, 34, 69, 27, 58, 26], ⟨478, true, (77773/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [45, 6, 64, 32, 8, 72], ⟨126, true, (108779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [46, 58, 11, 3, 23, 14], ⟨17, true, (14967/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [47, 59, 12, 4, 10, 74], ⟨127, true, (24171/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [48, 60, 13, 5, 48], ⟨137, false, (281019/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [49, 61, 14, 6, 69, 65], ⟨157, true, (120653/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [49, 14, 69, 36, 86, 20, 85], ⟨26, true, (125013/1000000)⟩⟩]
def state29 : List Endpoint := [⟨26, true, (125013/1000000)⟩, ⟨157, true, (120653/1000000)⟩, ⟨137, false, (281019/500000)⟩, ⟨127, true, (24171/100000)⟩, ⟨17, true, (14967/100000)⟩, ⟨126, true, (108779/500000)⟩, ⟨478, true, (77773/500000)⟩, ⟨467, true, (70453/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [50, 15, 70, 37, 51, 67], ⟨146, false, (157311/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 27, 70, 71, 15, 18], ⟨236, true, (1732/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 28, 71, 72, 75, 10], ⟨346, true, (151479/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 29, 72, 73, 74, 25], ⟨356, true, (14137/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 30, 73, 74, 76, 37, 10], ⟨468, true, (144431/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 31, 12, 68, 69, 67, 37], ⟨579, true, (6343/50000)⟩⟩, ⟨.polynomial 32, [89, 10, 69], ⟨14, true, (33567/100000)⟩⟩, ⟨.polynomial 50, [5, 31, 3], ⟨235, true, (10037/25000)⟩⟩]
def state30 : List Endpoint := [⟨235, true, (10037/25000)⟩, ⟨14, true, (33567/100000)⟩, ⟨579, true, (6343/50000)⟩, ⟨468, true, (144431/1000000)⟩, ⟨356, true, (14137/100000)⟩, ⟨346, true, (151479/1000000)⟩, ⟨236, true, (1732/15625)⟩, ⟨146, false, (157311/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨235, true, (10037/25000)⟩, ⟨14, true, (33567/100000)⟩, ⟨579, true, (6343/50000)⟩, ⟨468, true, (144431/1000000)⟩, ⟨356, true, (14137/100000)⟩, ⟨346, true, (151479/1000000)⟩, ⟨236, true, (1732/15625)⟩, ⟨26, true, (125013/1000000)⟩, ⟨157, true, (120653/1000000)⟩, ⟨137, false, (281019/500000)⟩, ⟨127, true, (24171/100000)⟩, ⟨126, true, (108779/500000)⟩, ⟨478, true, (77773/500000)⟩, ⟨567, true, (25623/250000)⟩, ⟨67, true, (156443/1000000)⟩, ⟨267, true, (112137/1000000)⟩, ⟨456, true, (69979/500000)⟩, ⟨123, true, (177407/500000)⟩, ⟨137, true, (83417/250000)⟩, ⟨25, true, (394719/1000000)⟩, ⟨247, true, (2819/15625)⟩, ⟨13, true, (104173/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 17, 18, 19, 21, 22, 24, 29, 31, 36, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 34, [6, 15, 43], ⟨237, true, (63197/200000)⟩⟩, ⟨.polynomial 35, [52, 50, 4], ⟨248, true, (330431/1000000)⟩⟩, ⟨.polynomial 38, [39, 14, 37], ⟨148, true, (170773/500000)⟩⟩, ⟨.polynomial 39, [16, 5, 37], ⟨569, true, (20147/62500)⟩⟩, ⟨.polynomial 51, [63, 48, 25, 8, 28], ⟨36, true, (2681/25000)⟩⟩, ⟨.polynomial 40, [22, 48, 4, 49, 14], ⟨236, true, (27749/250000)⟩⟩, ⟨.polynomial 52, [25, 54, 64, 6, 38], ⟨245, true, (22927/125000)⟩⟩, ⟨.polynomial 41, [67, 54, 8, 24, 34], ⟨13, true, (209519/1000000)⟩⟩]
def state31 : List Endpoint := [⟨13, true, (209519/1000000)⟩, ⟨245, true, (22927/125000)⟩, ⟨236, true, (27749/250000)⟩, ⟨36, true, (2681/25000)⟩, ⟨569, true, (20147/62500)⟩, ⟨148, true, (170773/500000)⟩, ⟨248, true, (330431/1000000)⟩, ⟨237, true, (63197/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [0, 45, 9, 26, 33], ⟨17, true, (30003/200000)⟩⟩, ⟨.polynomial 15, [53, 29, 52, 61, 27, 60, 37], ⟨167, true, (73987/500000)⟩⟩, ⟨.polynomial 44, [29, 28, 60, 2, 66, 27, 34], ⟨27, true, (210141/1000000)⟩⟩, ⟨.polynomial 45, [4, 55, 27, 28, 62, 56, 36], ⟨256, true, (74877/500000)⟩⟩, ⟨.polynomial 46, [5, 30, 52, 29, 62, 59, 36], ⟨247, true, (181107/1000000)⟩⟩, ⟨.polynomial 19, [13, 50, 63, 60, 12, 54, 40], ⟨357, true, (4019/25000)⟩⟩, ⟨.polynomial 22, [3, 70, 64], ⟨25, true, (396141/1000000)⟩⟩, ⟨.polynomial 53, [10, 29, 58], ⟨37, true, (356683/1000000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (356683/1000000)⟩, ⟨25, true, (396141/1000000)⟩, ⟨357, true, (4019/25000)⟩, ⟨247, true, (181107/1000000)⟩, ⟨256, true, (74877/500000)⟩, ⟨27, true, (210141/1000000)⟩, ⟨167, true, (73987/500000)⟩, ⟨17, true, (30003/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 23, [73, 7, 53], ⟨14, true, (67203/200000)⟩⟩, ⟨.polynomial 24, [11, 68, 22], ⟨234, true, (14219/40000)⟩⟩, ⟨.polynomial 49, [12, 33, 61], ⟨237, true, (316133/1000000)⟩⟩, ⟨.polynomial 25, [63, 62, 9], ⟨137, true, (166987/500000)⟩⟩, ⟨.polynomial 26, [28, 33, 10], ⟨156, true, (371119/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (14219/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [55, 71, 76, 29, 80, 15, 61], ⟨456, true, (70061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 65, 77, 18, 6, 70, 20], ⟨146, true, (397579/1000000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (397579/1000000)⟩, ⟨456, true, (70061/500000)⟩, ⟨123, true, (14219/40000)⟩, ⟨156, true, (371119/1000000)⟩, ⟨137, true, (166987/500000)⟩, ⟨237, true, (316133/1000000)⟩, ⟨234, true, (14219/40000)⟩, ⟨14, true, (67203/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [54, 61, 15, 81, 31, 75, 35], ⟨267, true, (112337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [53, 30, 76, 19, 14, 9, 82], ⟨67, true, (157041/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 31, 77, 20, 76, 12, 66], ⟨567, true, (25637/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 35, 37, 77, 9, 75, 74], ⟨347, true, (110791/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [54, 36, 38, 78, 79, 5, 4], ⟨467, true, (70531/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [55, 37, 39, 79, 27, 68, 26], ⟨478, true, (3891/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [55, 6, 74, 35, 8, 82], ⟨126, true, (5453/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [56, 68, 11, 3, 23, 14], ⟨17, true, (18783/125000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (18783/125000)⟩, ⟨126, true, (5453/25000)⟩, ⟨478, true, (3891/25000)⟩, ⟨467, true, (70531/500000)⟩, ⟨347, true, (110791/500000)⟩, ⟨567, true, (25637/250000)⟩, ⟨67, true, (157041/1000000)⟩, ⟨267, true, (112337/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨17, true, (18783/125000)⟩, ⟨126, true, (5453/25000)⟩, ⟨478, true, (3891/25000)⟩, ⟨467, true, (70531/500000)⟩, ⟨347, true, (110791/500000)⟩, ⟨567, true, (25637/250000)⟩, ⟨67, true, (157041/1000000)⟩, ⟨267, true, (112337/1000000)⟩, ⟨456, true, (70061/500000)⟩, ⟨123, true, (14219/40000)⟩, ⟨156, true, (371119/1000000)⟩, ⟨137, true, (166987/500000)⟩, ⟨237, true, (316133/1000000)⟩, ⟨25, true, (396141/1000000)⟩, ⟨357, true, (4019/25000)⟩, ⟨247, true, (181107/1000000)⟩, ⟨256, true, (74877/500000)⟩, ⟨167, true, (73987/500000)⟩, ⟨13, true, (209519/1000000)⟩, ⟨569, true, (20147/62500)⟩, ⟨148, true, (170773/500000)⟩, ⟨356, true, (14137/100000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 22, 24, 28, 29, 36, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [25, 37, 11, 4, 9, 52], ⟨127, true, (241967/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [26, 38, 12, 5, 26], ⟨137, false, (561913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [27, 39, 13, 6, 47, 43], ⟨157, true, (15087/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [27, 13, 47, 24, 64, 16, 63], ⟨26, true, (31291/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [28, 14, 48, 25, 29, 45], ⟨146, false, (31451/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 22, 48, 49, 14, 17], ⟨236, true, (22231/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 23, 49, 50, 53, 10], ⟨346, true, (75767/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 24, 50, 51, 52, 21], ⟨356, true, (141467/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (141467/1000000)⟩, ⟨346, true, (75767/500000)⟩, ⟨236, true, (22231/200000)⟩, ⟨146, false, (31451/50000)⟩, ⟨26, true, (31291/250000)⟩, ⟨157, true, (15087/125000)⟩, ⟨137, false, (561913/1000000)⟩, ⟨127, true, (241967/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 25, 51, 52, 54, 28, 10], ⟨468, true, (144503/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 26, 12, 46, 47, 45, 28], ⟨579, true, (126909/1000000)⟩⟩, ⟨.polynomial 32, [67, 10, 47], ⟨14, true, (42033/125000)⟩⟩, ⟨.polynomial 50, [5, 27, 3], ⟨235, true, (50297/125000)⟩⟩, ⟨.polynomial 34, [6, 19, 55], ⟨237, true, (79123/250000)⟩⟩, ⟨.polynomial 35, [64, 62, 4], ⟨248, true, (330503/1000000)⟩⟩, ⟨.polynomial 38, [51, 16, 49], ⟨148, true, (8541/25000)⟩⟩, ⟨.polynomial 39, [20, 5, 49], ⟨569, true, (322457/1000000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (322457/1000000)⟩, ⟨148, true, (8541/25000)⟩, ⟨248, true, (330503/1000000)⟩, ⟨237, true, (79123/250000)⟩, ⟨235, true, (50297/125000)⟩, ⟨14, true, (42033/125000)⟩, ⟨579, true, (126909/1000000)⟩, ⟨468, true, (144503/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [75, 60, 34, 8, 40], ⟨36, true, (107453/1000000)⟩⟩, ⟨.polynomial 40, [26, 60, 4, 61, 15], ⟨236, true, (55607/500000)⟩⟩, ⟨.polynomial 52, [31, 66, 76, 6, 50], ⟨245, true, (183901/1000000)⟩⟩, ⟨.polynomial 41, [79, 66, 8, 28, 46], ⟨13, true, (210013/1000000)⟩⟩, ⟨.polynomial 42, [0, 57, 9, 31, 45], ⟨17, true, (150411/1000000)⟩⟩, ⟨.polynomial 15, [65, 36, 64, 73, 32, 72, 49], ⟨167, true, (29623/200000)⟩⟩, ⟨.polynomial 44, [35, 33, 72, 2, 78, 31, 46], ⟨27, true, (3296/15625)⟩⟩, ⟨.polynomial 45, [4, 67, 31, 32, 74, 68, 48], ⟨256, true, (149977/1000000)⟩⟩]
def state37 : List Endpoint := [⟨256, true, (149977/1000000)⟩, ⟨27, true, (3296/15625)⟩, ⟨167, true, (29623/200000)⟩, ⟨17, true, (150411/1000000)⟩, ⟨13, true, (210013/1000000)⟩, ⟨245, true, (183901/1000000)⟩, ⟨236, true, (55607/500000)⟩, ⟨36, true, (107453/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 46, [5, 35, 64, 33, 74, 71, 48], ⟨247, true, (90713/500000)⟩⟩, ⟨.polynomial 19, [13, 62, 75, 72, 12, 66, 52], ⟨357, true, (160927/1000000)⟩⟩, ⟨.polynomial 22, [3, 82, 76], ⟨25, true, (24809/62500)⟩⟩, ⟨.polynomial 53, [10, 33, 70], ⟨37, true, (178747/500000)⟩⟩, ⟨.polynomial 23, [85, 7, 65], ⟨14, true, (336411/1000000)⟩⟩, ⟨.polynomial 24, [11, 80, 22], ⟨234, true, (88937/250000)⟩⟩, ⟨.polynomial 49, [12, 37, 73], ⟨237, true, (316551/1000000)⟩⟩, ⟨.polynomial 25, [75, 74, 9], ⟨137, true, (66823/200000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (66823/200000)⟩, ⟨237, true, (316551/1000000)⟩, ⟨234, true, (88937/250000)⟩, ⟨14, true, (336411/1000000)⟩, ⟨37, true, (178747/500000)⟩, ⟨25, true, (24809/62500)⟩, ⟨357, true, (160927/1000000)⟩, ⟨247, true, (90713/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [29, 37, 10], ⟨156, true, (371359/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (88937/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 83, 88, 30, 92, 15, 73], ⟨456, true, (28041/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 77, 89, 18, 6, 82, 20], ⟨146, true, (397851/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [66, 73, 15, 93, 32, 87, 37], ⟨267, true, (4497/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 30, 88, 19, 14, 9, 94], ⟨67, true, (3147/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 31, 89, 20, 88, 12, 78], ⟨567, true, (102571/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [65, 36, 38, 89, 9, 87, 86], ⟨347, true, (110817/500000)⟩⟩]
def state39 : List Endpoint := [⟨347, true, (110817/500000)⟩, ⟨567, true, (102571/1000000)⟩, ⟨67, true, (3147/20000)⟩, ⟨267, true, (4497/40000)⟩, ⟨146, true, (397851/1000000)⟩, ⟨456, true, (28041/200000)⟩, ⟨123, true, (88937/250000)⟩, ⟨156, true, (371359/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨347, true, (110817/500000)⟩, ⟨567, true, (102571/1000000)⟩, ⟨67, true, (3147/20000)⟩, ⟨267, true, (4497/40000)⟩, ⟨146, true, (397851/1000000)⟩, ⟨456, true, (28041/200000)⟩, ⟨123, true, (88937/250000)⟩, ⟨156, true, (371359/1000000)⟩, ⟨137, true, (66823/200000)⟩, ⟨237, true, (316551/1000000)⟩, ⟨14, true, (336411/1000000)⟩, ⟨25, true, (24809/62500)⟩, ⟨357, true, (160927/1000000)⟩, ⟨247, true, (90713/500000)⟩, ⟨256, true, (149977/1000000)⟩, ⟨167, true, (29623/200000)⟩, ⟨13, true, (210013/1000000)⟩, ⟨569, true, (322457/1000000)⟩, ⟨148, true, (8541/25000)⟩, ⟨248, true, (330503/1000000)⟩, ⟨356, true, (141467/1000000)⟩, ⟨346, true, (75767/500000)⟩, ⟨157, true, (15087/125000)⟩, ⟨127, true, (241967/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 20, 24, 25, 26, 32, 33, 37, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [28, 22, 23, 52, 53, 5, 4], ⟨467, true, (35283/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [29, 23, 24, 53, 20, 42, 19], ⟨478, true, (155673/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [29, 6, 48, 23, 8, 56], ⟨126, true, (109177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [30, 42, 11, 3, 19, 13], ⟨17, true, (150521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [31, 43, 12, 4, 10, 58], ⟨127, true, (121041/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [32, 44, 13, 5, 32], ⟨137, false, (561861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [33, 45, 14, 6, 53, 49], ⟨157, true, (30179/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [33, 14, 53, 27, 70, 18, 69], ⟨26, true, (125249/1000000)⟩⟩]
def state40 : List Endpoint := [⟨26, true, (125249/1000000)⟩, ⟨157, true, (30179/250000)⟩, ⟨137, false, (561861/1000000)⟩, ⟨127, true, (121041/500000)⟩, ⟨17, true, (150521/1000000)⟩, ⟨126, true, (109177/500000)⟩, ⟨478, true, (155673/1000000)⟩, ⟨467, true, (35283/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [34, 15, 54, 28, 35, 51], ⟨146, false, (628923/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 24, 54, 55, 15, 18], ⟨236, true, (111279/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 25, 55, 56, 59, 10], ⟨346, true, (37889/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 26, 56, 57, 58, 23], ⟨356, true, (35377/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 27, 57, 58, 60, 30, 10], ⟨468, true, (9033/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 28, 12, 52, 53, 51, 30], ⟨579, true, (12693/100000)⟩⟩, ⟨.polynomial 32, [73, 10, 53], ⟨14, true, (336521/1000000)⟩⟩, ⟨.polynomial 50, [5, 29, 3], ⟨235, true, (100691/250000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (100691/250000)⟩, ⟨14, true, (336521/1000000)⟩, ⟨579, true, (12693/100000)⟩, ⟨468, true, (9033/62500)⟩, ⟨356, true, (35377/250000)⟩, ⟨346, true, (37889/250000)⟩, ⟨236, true, (111279/1000000)⟩, ⟨146, false, (628923/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [6, 19, 61], ⟨237, true, (9897/31250)⟩⟩, ⟨.polynomial 35, [70, 68, 4], ⟨248, true, (10329/31250)⟩⟩, ⟨.polynomial 38, [57, 16, 55], ⟨148, true, (341673/1000000)⟩⟩, ⟨.polynomial 39, [20, 5, 55], ⟨569, true, (322501/1000000)⟩⟩, ⟨.polynomial 51, [81, 66, 36, 8, 46], ⟨36, true, (53771/500000)⟩⟩, ⟨.polynomial 40, [27, 66, 4, 67, 15], ⟨236, true, (22261/200000)⟩⟩, ⟨.polynomial 52, [33, 72, 82, 6, 56], ⟨245, true, (92069/500000)⟩⟩, ⟨.polynomial 41, [85, 72, 8, 29, 52], ⟨13, true, (105111/500000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (105111/500000)⟩, ⟨245, true, (92069/500000)⟩, ⟨236, true, (22261/200000)⟩, ⟨36, true, (53771/500000)⟩, ⟨569, true, (322501/1000000)⟩, ⟨148, true, (341673/1000000)⟩, ⟨248, true, (10329/31250)⟩, ⟨237, true, (9897/31250)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 42, [0, 63, 9, 32, 51], ⟨17, true, (30117/200000)⟩⟩, ⟨.polynomial 15, [71, 38, 70, 79, 33, 78, 55], ⟨167, true, (148179/1000000)⟩⟩, ⟨.polynomial 44, [37, 34, 78, 2, 84, 32, 52], ⟨27, true, (52841/250000)⟩⟩, ⟨.polynomial 45, [4, 73, 32, 33, 80, 74, 54], ⟨256, true, (469/3125)⟩⟩, ⟨.polynomial 46, [5, 36, 70, 34, 80, 77, 54], ⟨247, true, (7263/40000)⟩⟩, ⟨.polynomial 19, [13, 68, 81, 78, 12, 72, 58], ⟨357, true, (80499/500000)⟩⟩, ⟨.polynomial 22, [3, 88, 82], ⟨25, true, (99341/250000)⟩⟩, ⟨.polynomial 53, [10, 33, 76], ⟨37, true, (89473/250000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (89473/250000)⟩, ⟨25, true, (99341/250000)⟩, ⟨357, true, (80499/500000)⟩, ⟨247, true, (7263/40000)⟩, ⟨256, true, (469/3125)⟩, ⟨27, true, (52841/250000)⟩, ⟨167, true, (148179/1000000)⟩, ⟨17, true, (30117/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨37, true, (89473/250000)⟩, ⟨25, true, (99341/250000)⟩, ⟨357, true, (80499/500000)⟩, ⟨247, true, (7263/40000)⟩, ⟨256, true, (469/3125)⟩, ⟨27, true, (52841/250000)⟩, ⟨167, true, (148179/1000000)⟩, ⟨17, true, (30117/200000)⟩, ⟨13, true, (105111/500000)⟩, ⟨245, true, (92069/500000)⟩, ⟨236, true, (22261/200000)⟩, ⟨36, true, (53771/500000)⟩, ⟨569, true, (322501/1000000)⟩, ⟨148, true, (341673/1000000)⟩, ⟨248, true, (10329/31250)⟩, ⟨356, true, (35377/250000)⟩, ⟨346, true, (37889/250000)⟩, ⟨26, true, (125249/1000000)⟩, ⟨157, true, (30179/250000)⟩, ⟨127, true, (121041/500000)⟩, ⟨126, true, (109177/500000)⟩, ⟨567, true, (102571/1000000)⟩, ⟨267, true, (4497/40000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 24, 25, 27, 29, 33, 35, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 23, [58, 7, 38], ⟨14, true, (67317/200000)⟩⟩, ⟨.polynomial 24, [11, 53, 17], ⟨234, true, (355861/1000000)⟩⟩, ⟨.polynomial 49, [12, 24, 46], ⟨237, true, (31673/100000)⟩⟩, ⟨.polynomial 25, [48, 47, 9], ⟨137, true, (334179/1000000)⟩⟩, ⟨.polynomial 26, [22, 25, 10], ⟨156, true, (185733/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (355861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [40, 56, 61, 23, 65, 15, 46], ⟨456, true, (28049/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 50, 62, 18, 6, 55, 20], ⟨146, true, (397969/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (397969/1000000)⟩, ⟨456, true, (28049/200000)⟩, ⟨123, true, (355861/1000000)⟩, ⟨156, true, (185733/500000)⟩, ⟨137, true, (334179/1000000)⟩, ⟨237, true, (31673/100000)⟩, ⟨234, true, (355861/1000000)⟩, ⟨14, true, (67317/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [39, 46, 15, 66, 25, 60, 28], ⟨267, true, (22493/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 25, 61, 19, 14, 9, 67], ⟨67, true, (78753/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [39, 26, 62, 20, 61, 12, 51], ⟨567, true, (102581/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [38, 29, 30, 62, 9, 60, 59], ⟨347, true, (27707/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 30, 31, 63, 64, 5, 4], ⟨467, true, (141163/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [40, 31, 32, 64, 27, 53, 26], ⟨478, true, (77843/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [40, 6, 59, 30, 8, 67], ⟨126, true, (218453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [41, 53, 11, 3, 23, 14], ⟨17, true, (75317/500000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (75317/500000)⟩, ⟨126, true, (218453/1000000)⟩, ⟨478, true, (77843/500000)⟩, ⟨467, true, (141163/1000000)⟩, ⟨347, true, (27707/125000)⟩, ⟨567, true, (102581/1000000)⟩, ⟨67, true, (78753/500000)⟩, ⟨267, true, (22493/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [42, 54, 12, 4, 10, 69], ⟨127, true, (121067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [43, 55, 13, 5, 43], ⟨137, false, (561839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 56, 14, 6, 64, 60], ⟨157, true, (4829/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [44, 14, 64, 34, 81, 20, 80], ⟨26, true, (62647/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [45, 15, 65, 35, 46, 62], ⟨146, false, (314441/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 27, 65, 66, 15, 18], ⟨236, true, (27833/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 28, 66, 67, 70, 10], ⟨346, true, (75783/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 29, 67, 68, 69, 25], ⟨356, true, (5661/40000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (5661/40000)⟩, ⟨346, true, (75783/500000)⟩, ⟨236, true, (27833/250000)⟩, ⟨146, false, (314441/500000)⟩, ⟨26, true, (62647/500000)⟩, ⟨157, true, (4829/40000)⟩, ⟨137, false, (561839/1000000)⟩, ⟨127, true, (121067/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 30, 68, 69, 71, 37, 10], ⟨468, true, (72269/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 31, 12, 63, 64, 62, 37], ⟨579, true, (63469/500000)⟩⟩, ⟨.polynomial 32, [84, 10, 64], ⟨14, true, (168317/500000)⟩⟩, ⟨.polynomial 50, [5, 31, 3], ⟨235, true, (402937/1000000)⟩⟩, ⟨.polynomial 34, [6, 19, 72], ⟨237, true, (316797/1000000)⟩⟩, ⟨.polynomial 35, [81, 79, 4], ⟨248, true, (165269/500000)⟩⟩, ⟨.polynomial 38, [68, 16, 66], ⟨148, true, (170843/500000)⟩⟩, ⟨.polynomial 39, [20, 5, 66], ⟨569, true, (322519/1000000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (322519/1000000)⟩, ⟨148, true, (170843/500000)⟩, ⟨248, true, (165269/500000)⟩, ⟨237, true, (316797/1000000)⟩, ⟨235, true, (402937/1000000)⟩, ⟨14, true, (168317/500000)⟩, ⟨579, true, (63469/500000)⟩, ⟨468, true, (72269/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨569, true, (322519/1000000)⟩, ⟨148, true, (170843/500000)⟩, ⟨248, true, (165269/500000)⟩, ⟨237, true, (316797/1000000)⟩, ⟨235, true, (402937/1000000)⟩, ⟨14, true, (168317/500000)⟩, ⟨356, true, (5661/40000)⟩, ⟨346, true, (75783/500000)⟩, ⟨26, true, (62647/500000)⟩, ⟨157, true, (4829/40000)⟩, ⟨137, false, (561839/1000000)⟩, ⟨127, true, (121067/500000)⟩, ⟨126, true, (218453/1000000)⟩, ⟨567, true, (102581/1000000)⟩, ⟨67, true, (78753/500000)⟩, ⟨267, true, (22493/200000)⟩, ⟨456, true, (28049/200000)⟩, ⟨123, true, (355861/1000000)⟩, ⟨137, true, (334179/1000000)⟩, ⟨25, true, (99341/250000)⟩, ⟨247, true, (7263/40000)⟩, ⟨13, true, (105111/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (68191279487/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 17, 21, 22, 23, 25, 26, 28, 33, 35, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 51, [58, 43, 21, 6, 24], ⟨36, true, (5379/50000)⟩⟩, ⟨.polynomial 40, [18, 43, 4, 44, 11], ⟨236, true, (111343/1000000)⟩⟩, ⟨.polynomial 52, [21, 49, 59, 6, 34], ⟨245, true, (46063/250000)⟩⟩, ⟨.polynomial 41, [62, 49, 8, 20, 30], ⟨13, true, (210311/1000000)⟩⟩, ⟨.polynomial 42, [0, 40, 9, 22, 29], ⟨17, true, (75331/500000)⟩⟩, ⟨.polynomial 54, [1, 40, 59, 49, 34], ⟨139, true, (127427/1000000)⟩⟩, ⟨.polynomial 15, [49, 26, 48, 57, 24, 56, 34], ⟨167, true, (148209/1000000)⟩⟩, ⟨.polynomial 44, [26, 25, 56, 3, 62, 24, 31], ⟨27, true, (8463/40000)⟩⟩]
def state48 : List Endpoint := [⟨27, true, (8463/40000)⟩, ⟨167, true, (148209/1000000)⟩, ⟨139, true, (127427/1000000)⟩, ⟨17, true, (75331/500000)⟩, ⟨13, true, (210311/1000000)⟩, ⟨245, true, (46063/250000)⟩, ⟨236, true, (111343/1000000)⟩, ⟨36, true, (5379/50000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [5, 51, 24, 25, 58, 52, 33], ⟨256, true, (75063/500000)⟩⟩, ⟨.polynomial 46, [6, 27, 48, 26, 58, 55, 33], ⟨247, true, (45411/250000)⟩⟩, ⟨.polynomial 19, [14, 46, 59, 56, 13, 50, 37], ⟨357, true, (161029/1000000)⟩⟩, ⟨.polynomial 22, [3, 66, 60], ⟨25, true, (15903/40000)⟩⟩, ⟨.polynomial 53, [11, 26, 54], ⟨37, true, (179043/500000)⟩⟩, ⟨.polynomial 23, [69, 8, 49], ⟨14, true, (168331/500000)⟩⟩, ⟨.polynomial 24, [12, 64, 21], ⟨234, true, (355909/1000000)⟩⟩, ⟨.polynomial 49, [13, 30, 57], ⟨237, true, (39601/125000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (39601/125000)⟩, ⟨234, true, (355909/1000000)⟩, ⟨14, true, (168331/500000)⟩, ⟨37, true, (179043/500000)⟩, ⟨25, true, (15903/40000)⟩, ⟨357, true, (161029/1000000)⟩, ⟨247, true, (45411/250000)⟩, ⟨256, true, (75063/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 25, [59, 58, 9], ⟨137, true, (334209/1000000)⟩⟩, ⟨.polynomial 26, [26, 30, 10], ⟨156, true, (74303/200000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (355909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 67, 72, 27, 76, 16, 57], ⟨456, true, (17533/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 9, 75, 7, 74, 14, 55], ⟨179, true, (24163/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 62, 74, 20, 7, 67, 22], ⟨146, true, (398021/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [52, 58, 17, 78, 30, 72, 34], ⟨267, true, (112483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 30, 73, 21, 15, 10, 79], ⟨67, true, (9849/62500)⟩⟩]
def state50 : List Endpoint := [⟨67, true, (9849/62500)⟩, ⟨267, true, (112483/1000000)⟩, ⟨146, true, (398021/1000000)⟩, ⟨179, true, (24163/250000)⟩, ⟨456, true, (17533/125000)⟩, ⟨123, true, (355909/1000000)⟩, ⟨156, true, (74303/200000)⟩, ⟨137, true, (334209/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 31, 74, 22, 73, 13, 63], ⟨567, true, (51293/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 34, 36, 74, 10, 72, 71], ⟨347, true, (110833/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [52, 35, 37, 75, 76, 6, 4], ⟨467, true, (70589/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [53, 36, 38, 76, 29, 65, 28], ⟨478, true, (38923/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [53, 6, 71, 35, 9, 79], ⟨126, true, (3414/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [54, 65, 12, 3, 25, 15], ⟨17, true, (37671/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 66, 13, 4, 11, 81], ⟨127, true, (242157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [56, 67, 14, 5, 56], ⟨137, false, (561829/1000000)⟩⟩]
def state51 : List Endpoint := [⟨137, false, (561829/1000000)⟩, ⟨127, true, (242157/1000000)⟩, ⟨17, true, (37671/250000)⟩, ⟨126, true, (3414/15625)⟩, ⟨478, true, (38923/250000)⟩, ⟨467, true, (70589/500000)⟩, ⟨347, true, (110833/500000)⟩, ⟨567, true, (51293/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨137, false, (561829/1000000)⟩, ⟨127, true, (242157/1000000)⟩, ⟨17, true, (37671/250000)⟩, ⟨126, true, (3414/15625)⟩, ⟨478, true, (38923/250000)⟩, ⟨467, true, (70589/500000)⟩, ⟨347, true, (110833/500000)⟩, ⟨567, true, (51293/500000)⟩, ⟨67, true, (9849/62500)⟩, ⟨267, true, (112483/1000000)⟩, ⟨179, true, (24163/250000)⟩, ⟨456, true, (17533/125000)⟩, ⟨123, true, (355909/1000000)⟩, ⟨156, true, (74303/200000)⟩, ⟨137, true, (334209/1000000)⟩, ⟨237, true, (39601/125000)⟩, ⟨25, true, (15903/40000)⟩, ⟨357, true, (161029/1000000)⟩, ⟨247, true, (45411/250000)⟩, ⟨256, true, (75063/500000)⟩, ⟨167, true, (148209/1000000)⟩, ⟨13, true, (210311/1000000)⟩, ⟨569, true, (322519/1000000)⟩, ⟨148, true, (170843/500000)⟩, ⟨356, true, (5661/40000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25, 28, 32, 33, 38, 54, 55, 56, 57, 58, 59, 60, 64, 66, 67, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [28, 35, 14, 6, 40, 37], ⟨157, true, (120729/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [28, 14, 40, 25, 56, 17, 55], ⟨26, true, (31329/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [29, 15, 41, 26, 30, 39], ⟨146, false, (125773/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 23, 41, 42, 15, 18], ⟨236, true, (22271/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 24, 42, 43, 46, 10], ⟨346, true, (15157/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 25, 43, 44, 45, 22], ⟨356, true, (141533/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 26, 44, 45, 47, 29, 10], ⟨468, true, (72271/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 27, 12, 42, 43, 41, 29], ⟨579, true, (63471/500000)⟩⟩]
def state52 : List Endpoint := [⟨579, true, (63471/500000)⟩, ⟨468, true, (72271/500000)⟩, ⟨356, true, (141533/1000000)⟩, ⟨346, true, (15157/100000)⟩, ⟨236, true, (22271/200000)⟩, ⟨146, false, (125773/200000)⟩, ⟨26, true, (31329/250000)⟩, ⟨157, true, (120729/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 55, [6, 57, 52], ⟨28, true, (77829/250000)⟩⟩, ⟨.polynomial 32, [60, 11, 44], ⟨14, true, (84171/250000)⟩⟩, ⟨.polynomial 50, [6, 29, 4], ⟨235, true, (201507/500000)⟩⟩, ⟨.polynomial 34, [7, 20, 49], ⟨237, true, (158419/500000)⟩⟩, ⟨.polynomial 35, [58, 56, 5], ⟨248, true, (165271/500000)⟩⟩, ⟨.polynomial 56, [58, 14, 12], ⟨125, true, (227943/500000)⟩⟩, ⟨.polynomial 57, [41, 8, 53], ⟨156, false, (320981/500000)⟩⟩, ⟨.polynomial 39, [22, 7, 48], ⟨569, true, (10079/31250)⟩⟩]
def state53 : List Endpoint := [⟨569, true, (10079/31250)⟩, ⟨156, false, (320981/500000)⟩, ⟨125, true, (227943/500000)⟩, ⟨248, true, (165271/500000)⟩, ⟨237, true, (158419/500000)⟩, ⟨235, true, (201507/500000)⟩, ⟨14, true, (84171/250000)⟩, ⟨28, true, (77829/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 51, [69, 55, 37, 10, 43], ⟨36, true, (26899/250000)⟩⟩, ⟨.polynomial 40, [29, 55, 5, 56, 17], ⟨236, true, (348/3125)⟩⟩, ⟨.polynomial 52, [34, 61, 70, 7, 50], ⟨245, true, (92153/500000)⟩⟩, ⟨.polynomial 41, [73, 61, 9, 31, 49], ⟨13, true, (4207/20000)⟩⟩, ⟨.polynomial 42, [0, 55, 10, 34, 48], ⟨17, true, (150697/1000000)⟩⟩, ⟨.polynomial 15, [60, 39, 59, 68, 35, 67, 52], ⟨167, true, (148223/1000000)⟩⟩, ⟨.polynomial 45, [3, 61, 33, 34, 68, 62, 50], ⟨256, true, (150147/1000000)⟩⟩, ⟨.polynomial 58, [9, 56, 26, 15, 0, 33, 8], ⟨279, true, (65927/500000)⟩⟩]
def state54 : List Endpoint := [⟨279, true, (65927/500000)⟩, ⟨256, true, (150147/1000000)⟩, ⟨167, true, (148223/1000000)⟩, ⟨17, true, (150697/1000000)⟩, ⟨13, true, (4207/20000)⟩, ⟨245, true, (92153/500000)⟩, ⟨236, true, (348/3125)⟩, ⟨36, true, (26899/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨279, true, (65927/500000)⟩, ⟨167, true, (148223/1000000)⟩, ⟨17, true, (150697/1000000)⟩, ⟨236, true, (348/3125)⟩, ⟨36, true, (26899/250000)⟩, ⟨569, true, (10079/31250)⟩, ⟨248, true, (165271/500000)⟩, ⟨28, true, (77829/250000)⟩, ⟨346, true, (15157/100000)⟩, ⟨157, true, (120729/1000000)⟩, ⟨127, true, (242157/1000000)⟩, ⟨67, true, (9849/62500)⟩, ⟨267, true, (112483/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 2, 3, 6, 7, 8, 11, 15, 19, 23, 25, 32, 33, 49, 50, 52, 53, 58, 59, 62, 63, 65, 66, 67, 69, 70, 72, 73, 74, 75, 78] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 53, [4, 11, 19], ⟨37, true, (17909/50000)⟩⟩, ⟨.polynomial 23, [30, 3, 19], ⟨14, true, (336697/1000000)⟩⟩, ⟨.polynomial 24, [5, 27, 10], ⟨234, true, (35593/100000)⟩⟩, ⟨.polynomial 49, [6, 15, 22], ⟨237, true, (316843/1000000)⟩⟩, ⟨.polynomial 25, [24, 23, 5], ⟨137, true, (334223/1000000)⟩⟩, ⟨.polynomial 27, [2], ⟨123, true, (35593/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [22, 15, 16, 30, 3, 29, 28], ⟨347, true, (22167/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [22, 25, 2, 0, 22], ⟨137, false, (22473/40000)⟩⟩]
def state55 : List Endpoint := [⟨137, false, (22473/40000)⟩, ⟨347, true, (22167/100000)⟩, ⟨123, true, (35593/100000)⟩, ⟨137, true, (334223/1000000)⟩, ⟨237, true, (316843/1000000)⟩, ⟨234, true, (35593/100000)⟩, ⟨14, true, (336697/1000000)⟩, ⟨37, true, (17909/50000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [0, 9, 27, 28, 2, 4], ⟨236, true, (22273/200000)⟩⟩]
def state56 : List Endpoint := [⟨236, true, (22273/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-336697/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-165271/500000),[])]
def factor2 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-22273/200000),[])]
def factor3 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-10079/31250),[])]
def factor4 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-65927/500000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-17909/50000),[])]
def factor9 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-77829/250000),[])]
def factor10 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor15 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
def factor29 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (336697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((336697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (165271/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((165271/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (22273/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((22273/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (10079/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((10079/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (65927/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((65927/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (17909/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((17909/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (77829/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((77829/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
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
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((18249/125000),(33699/62500)), ((127427/1000000),(14681/31250)), ((53627/100000),(87627/100000)), ((536721/1000000),(109477/125000)), ((536721/1000000),(87627/100000)), ((536721/1000000),(109477/125000)), ((190873/500000),(723231/1000000)), ((148711/1000000),(215067/500000)), ((25927/100000),(695043/1000000)), ((87789/200000),(391431/500000)), ((708077/1000000),1), ((15523/125000),(497073/1000000)), ((127427/1000000),(497429/1000000)), ((354841/500000),1)]

def box0 : Box := [((31/251),(269899/500000)), ((31/251),(470329/1000000)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((377507/1000000),(723641/1000000)), ((147897/1000000),(86309/200000)), ((255359/1000000),(347779/500000)), ((21703/50000),(156699/200000)), ((176879/250000),1), ((31/251),(31211/62500)), ((31/251),(248993/500000)), ((353761/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(269899/500000)⟩, ⟨1,11,false,(31211/62500)⟩, ⟨2,7,true,(147897/1000000)⟩, ⟨3,12,false,(248993/500000)⟩, ⟨4,6,false,(723641/1000000)⟩, ⟨5,8,true,(255359/1000000)⟩, ⟨6,7,false,(86309/200000)⟩, ⟨7,6,true,(377507/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((5773/40000),(269899/500000)), ((127019/1000000),(470329/1000000)), ((268023/500000),(876397/1000000)), ((268021/500000),(220/251)), ((268023/500000),(220/251)), ((268021/500000),(220/251)), ((377507/1000000),(723641/1000000)), ((147897/1000000),(86309/200000)), ((255359/1000000),(347779/500000)), ((217073/500000),(156699/200000)), ((88479/125000),1), ((62043/500000),(497859/1000000)), ((127019/1000000),(248993/500000)), ((353761/500000),1)]
def cutGroup1 : List Cut := [⟨8,9,true,(217073/500000)⟩, ⟨9,0,true,(5773/40000)⟩, ⟨10,1,true,(127019/1000000)⟩, ⟨11,12,true,(127019/1000000)⟩, ⟨12,11,true,(62043/500000)⟩, ⟨1,11,false,(497859/1000000)⟩, ⟨13,2,false,(876397/1000000)⟩, ⟨13,10,true,(88479/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((5773/40000),(269899/500000)), ((127019/1000000),(470329/1000000)), ((268023/500000),(876397/1000000)), ((268051/500000),(220/251)), ((53613/100000),(220/251)), ((268021/500000),(437957/500000)), ((377507/1000000),(361699/500000)), ((148609/1000000),(86309/200000)), ((258873/1000000),(347779/500000)), ((217073/500000),(156699/200000)), ((88479/125000),1), ((62043/500000),(497859/1000000)), ((127019/1000000),(49767/100000)), ((354691/500000),1)]
def cutGroup2 : List Cut := [⟨14,4,true,(53613/100000)⟩, ⟨15,3,true,(268051/500000)⟩, ⟨16,5,false,(437957/500000)⟩, ⟨16,13,true,(354691/500000)⟩, ⟨2,7,true,(148609/1000000)⟩, ⟨3,12,false,(49767/100000)⟩, ⟨4,6,false,(361699/500000)⟩, ⟨5,8,true,(258873/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((5773/40000),(269899/500000)), ((127019/1000000),(470329/1000000)), ((53613/100000),(876397/1000000)), ((268051/500000),(437957/500000)), ((53613/100000),(220/251)), ((268051/500000),(437957/500000)), ((23821/62500),(361699/500000)), ((148609/1000000),(215483/500000)), ((258873/1000000),(347743/500000)), ((54811/125000),(391659/500000)), ((88479/125000),1), ((62043/500000),(497859/1000000)), ((127019/1000000),(49767/100000)), ((354691/500000),1)]
def cutGroup3 : List Cut := [⟨17,9,false,(391659/500000)⟩, ⟨6,7,false,(215483/500000)⟩, ⟨7,6,true,(23821/62500)⟩, ⟨18,8,false,(347743/500000)⟩, ⟨8,9,true,(54811/125000)⟩, ⟨19,3,false,(437957/500000)⟩, ⟨19,5,true,(268051/500000)⟩, ⟨20,2,true,(53613/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5773/40000),(269899/500000)), ((63563/500000),(470329/1000000)), ((53613/100000),(876299/1000000)), ((268051/500000),(875881/1000000)), ((53613/100000),(876299/1000000)), ((268051/500000),(875881/1000000)), ((23821/62500),(361699/500000)), ((148609/1000000),(215483/500000)), ((258873/1000000),(347743/500000)), ((54811/125000),(391659/500000)), ((88479/125000),1), ((62051/500000),(497859/1000000)), ((63563/500000),(49767/100000)), ((354691/500000),1)]
def cutGroup4 : List Cut := [⟨20,4,false,(876397/1000000)⟩, ⟨21,11,true,(62051/500000)⟩, ⟨22,2,false,(876299/1000000)⟩, ⟨23,4,false,(876299/1000000)⟩, ⟨24,3,false,(875881/1000000)⟩, ⟨25,5,false,(875881/1000000)⟩, ⟨26,12,true,(63563/500000)⟩, ⟨27,1,true,(63563/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((18249/125000),(33699/62500)), ((15927/125000),(469847/1000000)), ((53613/100000),(21907/25000)), ((268051/500000),(875881/1000000)), ((53613/100000),(876299/1000000)), ((268051/500000),(875881/1000000)), ((23821/62500),(361699/500000)), ((148609/1000000),(215483/500000)), ((258873/1000000),(347743/500000)), ((54811/125000),(391659/500000)), ((88479/125000),1), ((15523/125000),(497073/1000000)), ((15927/125000),(49767/100000)), ((354691/500000),1)]
def cutGroup5 : List Cut := [⟨28,1,false,(469847/1000000)⟩, ⟨9,0,true,(18249/125000)⟩, ⟨10,1,true,(15927/125000)⟩, ⟨0,0,false,(33699/62500)⟩, ⟨11,12,true,(15927/125000)⟩, ⟨12,11,true,(15523/125000)⟩, ⟨1,11,false,(497073/1000000)⟩, ⟨13,2,false,(21907/25000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((18249/125000),(33699/62500)), ((15927/125000),(469847/1000000)), ((53613/100000),(21907/25000)), ((536721/1000000),(875881/1000000)), ((53627/100000),(876299/1000000)), ((268051/500000),(109477/125000)), ((23821/62500),(361699/500000)), ((148711/1000000),(215483/500000)), ((258873/1000000),(347743/500000)), ((54811/125000),(391659/500000)), ((708077/1000000),1), ((15523/125000),(497073/1000000)), ((15927/125000),(497429/1000000)), ((354841/500000),1)]
def cutGroup6 : List Cut := [⟨13,10,true,(708077/1000000)⟩, ⟨14,4,true,(53627/100000)⟩, ⟨29,3,true,(536633/1000000)⟩, ⟨15,3,true,(536721/1000000)⟩, ⟨16,5,false,(109477/125000)⟩, ⟨16,13,true,(354841/500000)⟩, ⟨2,7,true,(148711/1000000)⟩, ⟨3,12,false,(497429/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((18249/125000),(33699/62500)), ((15927/125000),(469847/1000000)), ((53613/100000),(21907/25000)), ((536721/1000000),(109477/125000)), ((53627/100000),(876299/1000000)), ((268051/500000),(109477/125000)), ((190873/500000),(723231/1000000)), ((148711/1000000),(215067/500000)), ((25927/100000),(695043/1000000)), ((87789/200000),(391431/500000)), ((708077/1000000),1), ((15523/125000),(497073/1000000)), ((15927/125000),(497429/1000000)), ((354841/500000),1)]
def cutGroup7 : List Cut := [⟨4,6,false,(723231/1000000)⟩, ⟨5,8,true,(25927/100000)⟩, ⟨17,9,false,(391431/500000)⟩, ⟨6,7,false,(215067/500000)⟩, ⟨7,6,true,(190873/500000)⟩, ⟨18,8,false,(695043/1000000)⟩, ⟨8,9,true,(87789/200000)⟩, ⟨19,3,false,(109477/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((18249/125000),(33699/62500)), ((127427/1000000),(469847/1000000)), ((53627/100000),(87627/100000)), ((536721/1000000),(109477/125000)), ((536721/1000000),(87627/100000)), ((536721/1000000),(109477/125000)), ((190873/500000),(723231/1000000)), ((148711/1000000),(215067/500000)), ((25927/100000),(695043/1000000)), ((87789/200000),(391431/500000)), ((708077/1000000),1), ((15523/125000),(497073/1000000)), ((127427/1000000),(497429/1000000)), ((354841/500000),1)]
def cutGroup8 : List Cut := [⟨19,5,true,(536721/1000000)⟩, ⟨20,2,true,(53627/100000)⟩, ⟨20,4,false,(21907/25000)⟩, ⟨22,2,false,(87627/100000)⟩, ⟨23,4,false,(87627/100000)⟩, ⟨26,12,true,(127427/1000000)⟩, ⟨27,1,true,(127427/1000000)⟩, ⟨30,4,true,(536721/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨28,1,false,(14681/31250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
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
    (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_bounds p hbox hs hstate56


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1039156143/20000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-36922965911/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((8932088103/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((453053589/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1364644593/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((13636586859/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-50718889093/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((8276675703/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((67270749139/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (82477279699/100000000000)⟩, ⟨149, false, (463279/1000000)⟩, ⟨138, false, (67270749139/100000000000)⟩, ⟨137, false, (588730148073/1000000000000)⟩, ⟨135, false, (87627/100000)⟩, ⟨349, false, (102725155111/125000000000)⟩, ⟨134, false, (109477/125000)⟩, ⟨128, false, (827553915739/1000000000000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨248, false, (40990861821/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨237, false, (293120364333/500000000000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨45, false, (644295540391/1000000000000)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨34, false, (10427056533/12500000000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨25, false, (21529951061/31250000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨245, true, (10888003997/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (35552824083/100000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (82477279699/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((82477279699/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (463279/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((463279/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (67270749139/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((67270749139/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (588730148073/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((588730148073/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (87627/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((87627/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (102725155111/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((102725155111/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (109477/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((109477/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (827553915739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((827553915739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51611996003/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51611996003/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (40990861821/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((40990861821/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109477/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109477/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (293120364333/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((293120364333/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (81981085111/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((81981085111/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (1998508989/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((1998508989/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (22807/31250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((22807/31250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (644295540391/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((644295540391/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (51660113403/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((51660113403/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (87627/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((87627/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10427056533/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10427056533/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (533817921603/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((533817921603/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (21529951061/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((21529951061/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (15523/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-15523/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (12373/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-12373/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (536721/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-536721/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10888003997/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10888003997/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (35552824083/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35552824083/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 37, 30], ⟨347, false, (62977/125000)⟩⟩, ⟨.polynomial 1, [73, 60, 71, 67, 21], ⟨13, true, (53117/500000)⟩⟩, ⟨.polynomial 2, [72, 62, 70, 64, 23], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [73, 50, 71, 52, 10], ⟨24, true, (106151/500000)⟩⟩, ⟨.polynomial 4, [76, 46, 2, 59, 22], ⟨123, true, (14113/125000)⟩⟩, ⟨.polynomial 5, [48, 42, 47, 44, 9], ⟨347, true, (2261/20000)⟩⟩, ⟨.polynomial 6, [48, 42, 0, 44, 9], ⟨346, true, (127487/1000000)⟩⟩, ⟨.polynomial 7, [47, 43, 46, 45, 10], ⟨356, true, (777/6250)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (777/6250)⟩, ⟨346, true, (127487/1000000)⟩, ⟨347, true, (2261/20000)⟩, ⟨123, true, (14113/125000)⟩, ⟨24, true, (106151/500000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨13, true, (53117/500000)⟩, ⟨347, false, (62977/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [4, 37, 70, 55, 18], ⟨48, true, (156509/1000000)⟩⟩, ⟨.polynomial 9, [75, 55, 67, 63, 29], ⟨357, true, (131341/1000000)⟩⟩, ⟨.polynomial 10, [5, 40, 59, 47, 16], ⟨127, true, (91483/500000)⟩⟩, ⟨.polynomial 11, [51, 41, 48, 45, 17], ⟨157, true, (113253/1000000)⟩⟩, ⟨.polynomial 12, [76, 42, 73, 49, 11], ⟨17, true, (103001/1000000)⟩⟩, ⟨.polynomial 13, [1, 85, 50, 84, 3, 83, 17], ⟨27, true, (114791/1000000)⟩⟩, ⟨.polynomial 14, [64, 78, 47, 86, 60, 81, 31], ⟨247, true, (10307/100000)⟩⟩, ⟨.polynomial 15, [53, 0, 51, 64, 52, 63, 27], ⟨167, true, (26057/200000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (26057/200000)⟩, ⟨247, true, (10307/100000)⟩, ⟨27, true, (114791/1000000)⟩, ⟨17, true, (103001/1000000)⟩, ⟨157, true, (113253/1000000)⟩, ⟨127, true, (91483/500000)⟩, ⟨357, true, (131341/1000000)⟩, ⟨48, true, (156509/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 85, 79, 69, 82, 64, 34], ⟨256, true, (122273/1000000)⟩⟩, ⟨.polynomial 17, [84, 63, 60, 3, 80, 69, 34], ⟨247, true, (142773/1000000)⟩⟩, ⟨.polynomial 18, [61, 86, 81, 69, 84, 65, 36], ⟨258, true, (9519/31250)⟩⟩, ⟨.polynomial 19, [73, 49, 65, 61, 71, 53, 29], ⟨357, true, (142879/1000000)⟩⟩, ⟨.polynomial 20, [66, 49, 64, 54, 1, 50, 30], ⟨578, true, (101531/1000000)⟩⟩, ⟨.polynomial 21, [70, 77, 83, 66, 91, 49, 42], ⟨168, true, (122479/1000000)⟩⟩, ⟨.polynomial 22, [8, 80, 68], ⟨25, true, (300791/1000000)⟩⟩, ⟨.polynomial 23, [84, 10, 53], ⟨14, true, (289001/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (289001/1000000)⟩, ⟨25, true, (300791/1000000)⟩, ⟨168, true, (122479/1000000)⟩, ⟨578, true, (101531/1000000)⟩, ⟨357, true, (142879/1000000)⟩, ⟨258, true, (9519/31250)⟩, ⟨247, true, (142773/1000000)⟩, ⟨256, true, (122273/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 72, 17], ⟨234, true, (313487/1000000)⟩⟩, ⟨.polynomial 25, [63, 61, 9], ⟨137, true, (63257/200000)⟩⟩, ⟨.polynomial 26, [14, 51, 10], ⟨156, true, (168269/500000)⟩⟩, ⟨.polynomial 27, [2], ⟨123, true, (313487/1000000)⟩⟩, ⟨.polynomial 28, [70], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [49, 75, 87, 15, 20, 76, 61], ⟨478, true, (3167/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [49, 75, 86, 99, 93, 80, 62], ⟨456, true, (4361/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [47, 66, 87, 96, 7, 73, 60], ⟨146, true, (355509/1000000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (355509/1000000)⟩, ⟨456, true, (4361/31250)⟩, ⟨478, true, (3167/25000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (313487/1000000)⟩, ⟨156, true, (168269/500000)⟩, ⟨137, true, (63257/200000)⟩, ⟨234, true, (313487/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [48, 67, 88, 97, 19, 6, 55], ⟨167, true, (33749/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [48, 66, 91, 94, 102, 81, 16], ⟨267, true, (3889/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [46, 27, 82, 87, 11, 100, 97], ⟨56, true, (342083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 28, 83, 88, 81, 15, 68], ⟨567, true, (12509/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [47, 72, 2, 89, 83, 77, 6], ⟨468, true, (127849/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [46, 0, 82, 85, 107, 13, 34], ⟨16, true, (125379/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [46, 26, 27, 84, 13, 81, 80], ⟨347, true, (213977/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [47, 27, 28, 85, 87, 8, 7], ⟨467, true, (132877/1000000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (132877/1000000)⟩, ⟨347, true, (213977/1000000)⟩, ⟨16, true, (125379/1000000)⟩, ⟨468, true, (127849/1000000)⟩, ⟨567, true, (12509/125000)⟩, ⟨56, true, (342083/1000000)⟩, ⟨267, true, (3889/40000)⟩, ⟨167, true, (33749/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨467, true, (132877/1000000)⟩, ⟨347, true, (213977/1000000)⟩, ⟨16, true, (125379/1000000)⟩, ⟨567, true, (12509/125000)⟩, ⟨56, true, (342083/1000000)⟩, ⟨267, true, (3889/40000)⟩, ⟨167, true, (33749/250000)⟩, ⟨456, true, (4361/31250)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (313487/1000000)⟩, ⟨156, true, (168269/500000)⟩, ⟨137, true, (63257/200000)⟩, ⟨14, true, (289001/1000000)⟩, ⟨25, true, (300791/1000000)⟩, ⟨168, true, (122479/1000000)⟩, ⟨578, true, (101531/1000000)⟩, ⟨357, true, (142879/1000000)⟩, ⟨247, true, (142773/1000000)⟩, ⟨157, true, (113253/1000000)⟩, ⟨127, true, (91483/500000)⟩, ⟨356, true, (777/6250)⟩, ⟨158, false, (82477279699/100000000000)⟩, ⟨149, false, (463279/1000000)⟩, ⟨138, false, (67270749139/100000000000)⟩, ⟨135, false, (87627/100000)⟩, ⟨349, false, (102725155111/125000000000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨34, false, (10427056533/12500000000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨245, true, (10888003997/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 28, 29, 32, 40, 41, 42, 44, 45, 46, 48, 50, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 96, 97, 98, 101, 103, 105, 106, 108, 110, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [27, 18, 19, 55, 56, 44, 41], ⟨478, true, (2179/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [27, 43, 12, 2, 27], ⟨137, false, (568839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [28, 44, 13, 3, 52, 48], ⟨157, true, (5927/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 13, 52, 23, 29, 49], ⟨146, false, (645429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [28, 14, 53, 24, 29, 47, 26], ⟨469, false, (673847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [29, 2, 16, 21, 76, 18, 75], ⟨27, true, (168001/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [30, 3, 17, 22, 30], ⟨157, false, (208553/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [5, 13, 55, 56, 16, 68], ⟨236, true, (48433/500000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (48433/500000)⟩, ⟨157, false, (208553/500000)⟩, ⟨27, true, (168001/1000000)⟩, ⟨469, false, (673847/1000000)⟩, ⟨146, false, (645429/1000000)⟩, ⟨157, true, (5927/50000)⟩, ⟨137, false, (568839/1000000)⟩, ⟨478, true, (2179/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 14, 56, 57, 60, 9], ⟨346, true, (29689/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 15, 57, 58, 60, 50, 8], ⟨468, true, (32751/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [8, 16, 58, 59, 34, 3], ⟨156, false, (657939/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [34, 25, 58, 60, 82, 81, 80], ⟨26, true, (118713/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 18, 12, 54, 55, 51, 50], ⟨579, true, (599/5000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 49, 53, 13, 25, 15, 76], ⟨17, true, (124519/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 20, 17, 11, 67, 66, 5], ⟨347, true, (5373/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [36, 52, 30, 12, 19, 17, 77], ⟨67, true, (7817/62500)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (7817/62500)⟩, ⟨347, true, (5373/25000)⟩, ⟨17, true, (124519/1000000)⟩, ⟨579, true, (599/5000)⟩, ⟨26, true, (118713/1000000)⟩, ⟨156, false, (657939/1000000)⟩, ⟨468, true, (32751/250000)⟩, ⟨346, true, (29689/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 29, [10, 80, 71], ⟨25, true, (354001/1000000)⟩⟩, ⟨.polynomial 30, [5, 79, 71], ⟨28, true, (304713/1000000)⟩⟩, ⟨.polynomial 31, [85, 2, 66], ⟨37, true, (9721/31250)⟩⟩, ⟨.polynomial 32, [84, 5, 61], ⟨14, true, (310519/1000000)⟩⟩, ⟨.polynomial 33, [12, 77, 11], ⟨234, true, (338311/1000000)⟩⟩, ⟨.polynomial 34, [13, 26, 69], ⟨237, true, (287091/1000000)⟩⟩, ⟨.polynomial 35, [79, 76, 12], ⟨248, true, (79251/250000)⟩⟩, ⟨.polynomial 0, [49, 8, 65], ⟨137, false, (70987/125000)⟩⟩]
def state7 : List Endpoint := [⟨137, false, (70987/125000)⟩, ⟨248, true, (79251/250000)⟩, ⟨237, true, (287091/1000000)⟩, ⟨234, true, (338311/1000000)⟩, ⟨14, true, (310519/1000000)⟩, ⟨37, true, (9721/31250)⟩, ⟨28, true, (304713/1000000)⟩, ⟨25, true, (354001/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨137, false, (70987/125000)⟩, ⟨248, true, (79251/250000)⟩, ⟨237, true, (287091/1000000)⟩, ⟨234, true, (338311/1000000)⟩, ⟨14, true, (310519/1000000)⟩, ⟨37, true, (9721/31250)⟩, ⟨28, true, (304713/1000000)⟩, ⟨25, true, (354001/1000000)⟩, ⟨347, true, (5373/25000)⟩, ⟨579, true, (599/5000)⟩, ⟨26, true, (118713/1000000)⟩, ⟨468, true, (32751/250000)⟩, ⟨478, true, (2179/15625)⟩, ⟨467, true, (132877/1000000)⟩, ⟨567, true, (12509/125000)⟩, ⟨167, true, (33749/250000)⟩, ⟨456, true, (4361/31250)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (313487/1000000)⟩, ⟨357, true, (142879/1000000)⟩, ⟨247, true, (142773/1000000)⟩, ⟨138, false, (67270749139/100000000000)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨34, false, (10427056533/12500000000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨245, true, (10888003997/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 23, 24, 27, 30, 31, 32, 33, 40, 41, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [43, 42, 15], ⟨137, true, (80249/250000)⟩⟩, ⟨.polynomial 37, [37, 14, 16], ⟨146, true, (360873/1000000)⟩⟩, ⟨.polynomial 38, [38, 14, 36], ⟨148, true, (20341/62500)⟩⟩, ⟨.polynomial 39, [17, 12, 36], ⟨569, true, (39109/125000)⟩⟩, ⟨.polynomial 40, [22, 46, 6, 47, 4], ⟨236, true, (6147/62500)⟩⟩, ⟨.polynomial 6, [51, 47, 13, 48, 5], ⟨346, true, (74423/500000)⟩⟩, ⟨.polynomial 7, [50, 48, 25, 49, 6], ⟨356, true, (137049/1000000)⟩⟩, ⟨.polynomial 41, [68, 53, 11, 25, 32], ⟨13, true, (184839/1000000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (184839/1000000)⟩, ⟨356, true, (137049/1000000)⟩, ⟨346, true, (74423/500000)⟩, ⟨236, true, (6147/62500)⟩, ⟨569, true, (39109/125000)⟩, ⟨148, true, (20341/62500)⟩, ⟨146, true, (360873/1000000)⟩, ⟨137, true, (80249/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [0, 44, 12, 7, 31], ⟨17, true, (33359/250000)⟩⟩, ⟨.polynomial 43, [27, 7, 60, 52, 32], ⟨126, true, (93081/500000)⟩⟩, ⟨.polynomial 10, [28, 46, 61, 9, 33], ⟨127, true, (115001/500000)⟩⟩, ⟨.polynomial 11, [55, 47, 10, 51, 34], ⟨157, true, (14901/125000)⟩⟩, ⟨.polynomial 15, [55, 32, 54, 63, 11, 62, 38], ⟨167, true, (14187/100000)⟩⟩, ⟨.polynomial 44, [20, 12, 62, 5, 69, 31, 35], ⟨27, true, (91283/500000)⟩⟩, ⟨.polynomial 45, [66, 57, 30, 32, 64, 58, 37], ⟨256, true, (71071/500000)⟩⟩, ⟨.polynomial 46, [67, 14, 54, 33, 64, 61, 37], ⟨247, true, (85371/500000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (85371/500000)⟩, ⟨256, true, (71071/500000)⟩, ⟨27, true, (91283/500000)⟩, ⟨167, true, (14187/100000)⟩, ⟨157, true, (14901/125000)⟩, ⟨127, true, (115001/500000)⟩, ⟨126, true, (93081/500000)⟩, ⟨17, true, (33359/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [66, 15, 29, 34, 0, 59, 39], ⟨267, true, (99777/1000000)⟩⟩, ⟨.polynomial 48, [20, 5, 63, 66, 35, 56, 42], ⟨357, true, (153029/1000000)⟩⟩, ⟨.polynomial 49, [64, 72, 22, 59, 10, 29, 49], ⟨168, true, (141021/1000000)⟩⟩, ⟨.polynomial 22, [5, 75, 68], ⟨25, true, (184283/500000)⟩⟩, ⟨.polynomial 23, [77, 11, 56], ⟨14, true, (79859/250000)⟩⟩, ⟨.polynomial 24, [16, 71, 15], ⟨234, true, (170099/500000)⟩⟩, ⟨.polynomial 50, [17, 5, 64], ⟨237, true, (291129/1000000)⟩⟩, ⟨.polynomial 25, [66, 65, 10], ⟨137, true, (32787/100000)⟩⟩]
def state10 : List Endpoint := [⟨137, true, (32787/100000)⟩, ⟨237, true, (291129/1000000)⟩, ⟨234, true, (170099/500000)⟩, ⟨14, true, (79859/250000)⟩, ⟨25, true, (184283/500000)⟩, ⟨168, true, (141021/1000000)⟩, ⟨357, true, (153029/1000000)⟩, ⟨267, true, (99777/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 26, [12, 38, 11], ⟨156, true, (7223/20000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (170099/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 67, 80, 85, 5, 72, 23], ⟨146, true, (387949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 68, 81, 86, 18, 3, 61], ⟨167, true, (142561/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [56, 64, 19, 85, 38, 78, 18], ⟨267, true, (27037/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [55, 23, 79, 24, 15, 34, 86], ⟨67, true, (144249/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [56, 24, 80, 25, 79, 12, 69], ⟨567, true, (12689/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [55, 19, 20, 80, 9, 78, 77], ⟨347, true, (219201/1000000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (219201/1000000)⟩, ⟨567, true, (12689/125000)⟩, ⟨67, true, (144249/1000000)⟩, ⟨267, true, (27037/250000)⟩, ⟨167, true, (142561/1000000)⟩, ⟨146, true, (387949/1000000)⟩, ⟨123, true, (170099/500000)⟩, ⟨156, true, (7223/20000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 20, 21, 81, 82, 48, 5], ⟨467, true, (69591/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [57, 21, 22, 82, 34, 71, 30], ⟨478, true, (30303/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [57, 7, 77, 28, 8, 85], ⟨126, true, (41537/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [58, 71, 11, 3, 27, 14], ⟨17, true, (139211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [59, 72, 12, 4, 59], ⟨137, false, (112723/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [60, 73, 13, 5, 81, 77], ⟨157, true, (120183/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [60, 13, 81, 31, 61, 78], ⟨146, false, (632707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 1, 15, 21, 101, 19, 100], ⟨27, true, (196107/1000000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (196107/1000000)⟩, ⟨146, false, (632707/1000000)⟩, ⟨157, true, (120183/1000000)⟩, ⟨137, false, (112723/200000)⟩, ⟨17, true, (139211/1000000)⟩, ⟨126, true, (41537/200000)⟩, ⟨478, true, (30303/200000)⟩, ⟨467, true, (69591/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨27, true, (196107/1000000)⟩, ⟨146, false, (632707/1000000)⟩, ⟨137, false, (112723/200000)⟩, ⟨17, true, (139211/1000000)⟩, ⟨126, true, (41537/200000)⟩, ⟨478, true, (30303/200000)⟩, ⟨467, true, (69591/500000)⟩, ⟨347, true, (219201/1000000)⟩, ⟨567, true, (12689/125000)⟩, ⟨67, true, (144249/1000000)⟩, ⟨267, true, (27037/250000)⟩, ⟨167, true, (142561/1000000)⟩, ⟨123, true, (170099/500000)⟩, ⟨237, true, (291129/1000000)⟩, ⟨168, true, (141021/1000000)⟩, ⟨357, true, (153029/1000000)⟩, ⟨247, true, (85371/500000)⟩, ⟨256, true, (71071/500000)⟩, ⟨13, true, (184839/1000000)⟩, ⟨569, true, (39109/125000)⟩, ⟨148, true, (20341/62500)⟩, ⟨28, true, (304713/1000000)⟩, ⟨456, true, (4361/31250)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (67270749139/100000000000)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 21, 22, 24, 25, 32, 36, 37, 46, 56, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 11, 44, 45, 12, 13], ⟨236, true, (26043/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 12, 45, 46, 49, 8], ⟨346, true, (150683/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 13, 46, 47, 48, 17], ⟨356, true, (27953/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 14, 47, 48, 50, 23, 8], ⟨468, true, (35253/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [28, 18, 47, 49, 66, 65, 25], ⟨26, true, (30567/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 16, 11, 43, 44, 42, 24], ⟨579, true, (62659/500000)⟩⟩, ⟨.polynomial 29, [6, 63, 57], ⟨25, true, (382107/1000000)⟩⟩, ⟨.polynomial 32, [65, 10, 45], ⟨14, true, (325211/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (325211/1000000)⟩, ⟨25, true, (382107/1000000)⟩, ⟨579, true, (62659/500000)⟩, ⟨26, true, (30567/250000)⟩, ⟨468, true, (35253/250000)⟩, ⟨356, true, (27953/200000)⟩, ⟨346, true, (150683/1000000)⟩, ⟨236, true, (26043/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 51, [7, 25, 5], ⟨235, true, (386079/1000000)⟩⟩, ⟨.polynomial 34, [8, 19, 53], ⟨237, true, (7633/25000)⟩⟩, ⟨.polynomial 35, [62, 60, 6], ⟨248, true, (81753/250000)⟩⟩, ⟨.polynomial 36, [56, 55, 22], ⟨137, true, (328561/1000000)⟩⟩, ⟨.polynomial 38, [50, 17, 48], ⟨148, true, (67503/200000)⟩⟩, ⟨.polynomial 39, [21, 7, 48], ⟨569, true, (31983/100000)⟩⟩, ⟨.polynomial 52, [74, 59, 32, 11, 39], ⟨36, true, (103137/1000000)⟩⟩, ⟨.polynomial 40, [27, 59, 5, 60, 17], ⟨236, true, (53257/500000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (53257/500000)⟩, ⟨36, true, (103137/1000000)⟩, ⟨569, true, (31983/100000)⟩, ⟨148, true, (67503/200000)⟩, ⟨137, true, (328561/1000000)⟩, ⟨248, true, (81753/250000)⟩, ⟨237, true, (7633/25000)⟩, ⟨235, true, (386079/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 53, [9, 65, 75, 7, 49], ⟨245, true, (176879/1000000)⟩⟩, ⟨.polynomial 41, [78, 65, 9, 29, 45], ⟨13, true, (200017/1000000)⟩⟩, ⟨.polynomial 42, [0, 56, 10, 6, 44], ⟨17, true, (143241/1000000)⟩⟩, ⟨.polynomial 10, [31, 57, 72, 7, 45], ⟨127, true, (118737/500000)⟩⟩, ⟨.polynomial 11, [66, 58, 8, 62, 46], ⟨157, true, (3007/25000)⟩⟩, ⟨.polynomial 15, [66, 37, 65, 74, 9, 73, 50], ⟨167, true, (146909/1000000)⟩⟩, ⟨.polynomial 44, [15, 10, 73, 4, 79, 34, 47], ⟨27, true, (100303/500000)⟩⟩, ⟨.polynomial 45, [6, 68, 45, 35, 75, 69, 49], ⟨256, true, (73341/500000)⟩⟩]
def state15 : List Endpoint := [⟨256, true, (73341/500000)⟩, ⟨27, true, (100303/500000)⟩, ⟨167, true, (146909/1000000)⟩, ⟨157, true, (3007/25000)⟩, ⟨127, true, (118737/500000)⟩, ⟨17, true, (143241/1000000)⟩, ⟨13, true, (200017/1000000)⟩, ⟨245, true, (176879/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [7, 12, 65, 36, 75, 72, 49], ⟨247, true, (88041/500000)⟩⟩, ⟨.polynomial 19, [16, 63, 76, 73, 15, 67, 53], ⟨357, true, (78991/500000)⟩⟩, ⟨.polynomial 22, [3, 83, 77], ⟨25, true, (193303/500000)⟩⟩, ⟨.polynomial 54, [12, 36, 71], ⟨37, true, (170193/500000)⟩⟩, ⟨.polynomial 23, [86, 9, 66], ⟨14, true, (329241/1000000)⟩⟩, ⟨.polynomial 24, [13, 81, 27], ⟨234, true, (350197/1000000)⟩⟩, ⟨.polynomial 50, [14, 40, 74], ⟨237, true, (153831/500000)⟩⟩, ⟨.polynomial 25, [76, 75, 9], ⟨137, true, (332909/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (332909/1000000)⟩, ⟨237, true, (153831/500000)⟩, ⟨234, true, (350197/1000000)⟩, ⟨14, true, (329241/1000000)⟩, ⟨37, true, (170193/500000)⟩, ⟨25, true, (193303/500000)⟩, ⟨357, true, (78991/500000)⟩, ⟨247, true, (88041/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 26, [11, 40, 10], ⟨156, true, (368701/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (350197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 84, 89, 29, 93, 17, 74], ⟨456, true, (140017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [67, 78, 90, 20, 6, 83, 22], ⟨146, true, (396557/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [67, 74, 17, 94, 31, 88, 40], ⟨267, true, (111343/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 35, 89, 21, 14, 9, 95], ⟨67, true, (76401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 36, 90, 22, 89, 12, 79], ⟨567, true, (51107/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 18, 19, 90, 9, 88, 87], ⟨347, true, (220939/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (220939/1000000)⟩, ⟨567, true, (51107/500000)⟩, ⟨67, true, (76401/500000)⟩, ⟨267, true, (111343/1000000)⟩, ⟨146, true, (396557/1000000)⟩, ⟨456, true, (140017/1000000)⟩, ⟨123, true, (350197/1000000)⟩, ⟨156, true, (368701/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, true, (220939/1000000)⟩, ⟨567, true, (51107/500000)⟩, ⟨67, true, (76401/500000)⟩, ⟨267, true, (111343/1000000)⟩, ⟨146, true, (396557/1000000)⟩, ⟨456, true, (140017/1000000)⟩, ⟨123, true, (350197/1000000)⟩, ⟨156, true, (368701/1000000)⟩, ⟨137, true, (332909/1000000)⟩, ⟨237, true, (153831/500000)⟩, ⟨14, true, (329241/1000000)⟩, ⟨25, true, (193303/500000)⟩, ⟨357, true, (78991/500000)⟩, ⟨247, true, (88041/500000)⟩, ⟨256, true, (73341/500000)⟩, ⟨167, true, (146909/1000000)⟩, ⟨157, true, (3007/25000)⟩, ⟨127, true, (118737/500000)⟩, ⟨13, true, (200017/1000000)⟩, ⟨569, true, (31983/100000)⟩, ⟨148, true, (67503/200000)⟩, ⟨248, true, (81753/250000)⟩, ⟨356, true, (27953/200000)⟩, ⟨346, true, (150683/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 19, 20, 22, 26, 27, 29, 37, 38, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [27, 16, 17, 51, 52, 5, 4], ⟨467, true, (140707/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [28, 17, 18, 52, 22, 41, 21], ⟨478, true, (154621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [28, 6, 47, 25, 8, 55], ⟨126, true, (53889/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [29, 41, 11, 3, 21, 13], ⟨17, true, (146387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [30, 42, 12, 4, 10, 57], ⟨127, true, (603/2500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [31, 43, 13, 5, 31], ⟨137, false, (561877/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [32, 44, 14, 6, 52, 48], ⟨157, true, (120897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [32, 14, 52, 29, 69, 18, 68], ⟨26, true, (388/3125)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (388/3125)⟩, ⟨157, true, (120897/1000000)⟩, ⟨137, false, (561877/1000000)⟩, ⟨127, true, (603/2500)⟩, ⟨17, true, (146387/1000000)⟩, ⟨126, true, (53889/250000)⟩, ⟨478, true, (154621/1000000)⟩, ⟨467, true, (140707/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [33, 15, 53, 30, 34, 50], ⟨146, false, (78749/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 2, 17, 21, 71, 20, 70], ⟨27, true, (40909/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 25, 54, 55, 16, 19], ⟨236, true, (54443/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 26, 55, 56, 59, 11], ⟨346, true, (151437/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 27, 56, 57, 58, 24], ⟨356, true, (141017/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 28, 57, 58, 60, 33, 11], ⟨468, true, (14367/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 29, 13, 52, 53, 51, 33], ⟨579, true, (31621/250000)⟩⟩, ⟨.polynomial 29, [5, 72, 66], ⟨25, true, (78109/200000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (78109/200000)⟩, ⟨579, true, (31621/250000)⟩, ⟨468, true, (14367/100000)⟩, ⟨356, true, (141017/1000000)⟩, ⟨346, true, (151437/1000000)⟩, ⟨236, true, (54443/500000)⟩, ⟨27, true, (40909/200000)⟩, ⟨146, false, (78749/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [74, 12, 54], ⟨14, true, (332387/1000000)⟩⟩, ⟨.polynomial 51, [6, 31, 4], ⟨235, true, (79317/200000)⟩⟩, ⟨.polynomial 34, [7, 21, 62], ⟨237, true, (313229/1000000)⟩⟩, ⟨.polynomial 35, [71, 69, 5], ⟨248, true, (32967/100000)⟩⟩, ⟨.polynomial 38, [58, 18, 56], ⟨148, true, (340621/1000000)⟩⟩, ⟨.polynomial 39, [22, 6, 56], ⟨569, true, (160849/500000)⟩⟩, ⟨.polynomial 52, [82, 67, 40, 9, 47], ⟨36, true, (105843/1000000)⟩⟩, ⟨.polynomial 40, [29, 67, 4, 68, 17], ⟨236, true, (6863/62500)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (6863/62500)⟩, ⟨36, true, (105843/1000000)⟩, ⟨569, true, (160849/500000)⟩, ⟨148, true, (340621/1000000)⟩, ⟨248, true, (32967/100000)⟩, ⟨237, true, (313229/1000000)⟩, ⟨235, true, (79317/200000)⟩, ⟨14, true, (332387/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [8, 73, 83, 6, 57], ⟨245, true, (36283/200000)⟩⟩, ⟨.polynomial 41, [86, 73, 8, 31, 53], ⟨13, true, (206599/1000000)⟩⟩, ⟨.polynomial 42, [0, 64, 9, 34, 52], ⟨17, true, (74141/500000)⟩⟩, ⟨.polynomial 15, [72, 40, 71, 80, 35, 79, 56], ⟨167, true, (148283/1000000)⟩⟩, ⟨.polynomial 44, [12, 36, 79, 2, 85, 34, 53], ⟨27, true, (207467/1000000)⟩⟩, ⟨.polynomial 45, [4, 74, 34, 35, 81, 75, 55], ⟨256, true, (148943/1000000)⟩⟩, ⟨.polynomial 46, [5, 38, 71, 36, 81, 78, 55], ⟨247, true, (5617/31250)⟩⟩, ⟨.polynomial 19, [13, 69, 82, 79, 12, 73, 59], ⟨357, true, (160219/1000000)⟩⟩]
def state21 : List Endpoint := [⟨357, true, (160219/1000000)⟩, ⟨247, true, (5617/31250)⟩, ⟨256, true, (148943/1000000)⟩, ⟨27, true, (207467/1000000)⟩, ⟨167, true, (148283/1000000)⟩, ⟨17, true, (74141/500000)⟩, ⟨13, true, (206599/1000000)⟩, ⟨245, true, (36283/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨357, true, (160219/1000000)⟩, ⟨247, true, (5617/31250)⟩, ⟨256, true, (148943/1000000)⟩, ⟨27, true, (207467/1000000)⟩, ⟨167, true, (148283/1000000)⟩, ⟨17, true, (74141/500000)⟩, ⟨13, true, (206599/1000000)⟩, ⟨245, true, (36283/200000)⟩, ⟨236, true, (6863/62500)⟩, ⟨36, true, (105843/1000000)⟩, ⟨569, true, (160849/500000)⟩, ⟨148, true, (340621/1000000)⟩, ⟨248, true, (32967/100000)⟩, ⟨356, true, (141017/1000000)⟩, ⟨346, true, (151437/1000000)⟩, ⟨26, true, (388/3125)⟩, ⟨157, true, (120897/1000000)⟩, ⟨127, true, (603/2500)⟩, ⟨126, true, (53889/250000)⟩, ⟨567, true, (51107/500000)⟩, ⟨67, true, (76401/500000)⟩, ⟨267, true, (111343/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 24, 25, 27, 29, 33, 34, 35, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 22, [3, 55, 49], ⟨25, true, (393467/1000000)⟩⟩, ⟨.polynomial 54, [10, 21, 43], ⟨37, true, (70329/200000)⟩⟩, ⟨.polynomial 23, [58, 7, 38], ⟨14, true, (167141/500000)⟩⟩, ⟨.polynomial 24, [11, 53, 17], ⟨234, true, (70849/200000)⟩⟩, ⟨.polynomial 50, [12, 25, 46], ⟨237, true, (314151/1000000)⟩⟩, ⟨.polynomial 25, [48, 47, 9], ⟨137, true, (334283/1000000)⟩⟩, ⟨.polynomial 26, [22, 25, 10], ⟨156, true, (185697/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (70849/200000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (70849/200000)⟩, ⟨156, true, (185697/500000)⟩, ⟨137, true, (334283/1000000)⟩, ⟨237, true, (314151/1000000)⟩, ⟨234, true, (70849/200000)⟩, ⟨14, true, (167141/500000)⟩, ⟨37, true, (70329/200000)⟩, ⟨25, true, (393467/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [40, 56, 61, 23, 65, 15, 46], ⟨456, true, (140807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [39, 50, 62, 18, 6, 55, 20], ⟨146, true, (200169/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [39, 46, 15, 66, 25, 60, 28], ⟨267, true, (112587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 25, 61, 19, 14, 9, 67], ⟨67, true, (78053/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [39, 26, 62, 20, 61, 12, 51], ⟨567, true, (102531/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [38, 29, 30, 62, 9, 60, 59], ⟨347, true, (221701/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 30, 31, 63, 64, 5, 4], ⟨467, true, (5663/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [40, 31, 32, 64, 27, 53, 26], ⟨478, true, (31107/200000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (31107/200000)⟩, ⟨467, true, (5663/40000)⟩, ⟨347, true, (221701/1000000)⟩, ⟨567, true, (102531/1000000)⟩, ⟨67, true, (78053/500000)⟩, ⟨267, true, (112587/1000000)⟩, ⟨146, true, (200169/500000)⟩, ⟨456, true, (140807/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [40, 6, 59, 30, 8, 67], ⟨126, true, (218919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [41, 53, 11, 3, 23, 14], ⟨17, true, (149527/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [42, 54, 12, 4, 10, 69], ⟨127, true, (30309/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [43, 55, 13, 5, 43], ⟨137, false, (112223/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 56, 14, 6, 64, 60], ⟨157, true, (30273/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [44, 14, 64, 34, 81, 20, 80], ⟨26, true, (124889/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [45, 15, 65, 35, 46, 62], ⟨146, false, (628741/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [46, 2, 17, 23, 83, 22, 82], ⟨27, true, (207623/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (207623/1000000)⟩, ⟨146, false, (628741/1000000)⟩, ⟨26, true, (124889/1000000)⟩, ⟨157, true, (30273/250000)⟩, ⟨137, false, (112223/200000)⟩, ⟨127, true, (30309/125000)⟩, ⟨17, true, (149527/1000000)⟩, ⟨126, true, (218919/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 28, 66, 67, 16, 19], ⟨236, true, (5539/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [5, 29, 67, 68, 71, 11], ⟨346, true, (151769/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 30, 68, 69, 70, 26], ⟨356, true, (141579/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 31, 69, 70, 72, 38, 11], ⟨468, true, (28881/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 32, 13, 64, 65, 63, 38], ⟨579, true, (126827/1000000)⟩⟩, ⟨.polynomial 29, [5, 84, 78], ⟨25, true, (393623/1000000)⟩⟩, ⟨.polynomial 32, [86, 12, 66], ⟨14, true, (335527/1000000)⟩⟩, ⟨.polynomial 51, [6, 33, 4], ⟨235, true, (200651/500000)⟩⟩]
def state25 : List Endpoint := [⟨235, true, (200651/500000)⟩, ⟨14, true, (335527/1000000)⟩, ⟨25, true, (393623/1000000)⟩, ⟨579, true, (126827/1000000)⟩, ⟨468, true, (28881/200000)⟩, ⟨356, true, (141579/1000000)⟩, ⟨346, true, (151769/1000000)⟩, ⟨236, true, (5539/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨235, true, (200651/500000)⟩, ⟨14, true, (335527/1000000)⟩, ⟨25, true, (393623/1000000)⟩, ⟨579, true, (126827/1000000)⟩, ⟨468, true, (28881/200000)⟩, ⟨356, true, (141579/1000000)⟩, ⟨346, true, (151769/1000000)⟩, ⟨236, true, (5539/50000)⟩, ⟨26, true, (124889/1000000)⟩, ⟨157, true, (30273/250000)⟩, ⟨137, false, (112223/200000)⟩, ⟨127, true, (30309/125000)⟩, ⟨126, true, (218919/1000000)⟩, ⟨478, true, (31107/200000)⟩, ⟨567, true, (102531/1000000)⟩, ⟨67, true, (78053/500000)⟩, ⟨267, true, (112587/1000000)⟩, ⟨456, true, (140807/1000000)⟩, ⟨123, true, (70849/200000)⟩, ⟨137, true, (334283/1000000)⟩, ⟨247, true, (5617/31250)⟩, ⟨13, true, (206599/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 19, 20, 21, 23, 24, 26, 33, 38, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [7, 16, 42], ⟨237, true, (316367/1000000)⟩⟩, ⟨.polynomial 35, [51, 49, 5], ⟨248, true, (66081/200000)⟩⟩, ⟨.polynomial 38, [38, 15, 36], ⟨148, true, (68307/200000)⟩⟩, ⟨.polynomial 39, [17, 6, 36], ⟨569, true, (161179/500000)⟩⟩, ⟨.polynomial 52, [62, 47, 25, 9, 27], ⟨36, true, (21407/200000)⟩⟩, ⟨.polynomial 40, [23, 47, 4, 48, 15], ⟨236, true, (27787/250000)⟩⟩, ⟨.polynomial 53, [8, 53, 63, 6, 37], ⟨245, true, (22919/125000)⟩⟩, ⟨.polynomial 41, [66, 53, 8, 25, 33], ⟨13, true, (41881/200000)⟩⟩]
def state26 : List Endpoint := [⟨13, true, (41881/200000)⟩, ⟨245, true, (22919/125000)⟩, ⟨236, true, (27787/250000)⟩, ⟨36, true, (21407/200000)⟩, ⟨569, true, (161179/500000)⟩, ⟨148, true, (68307/200000)⟩, ⟨248, true, (66081/200000)⟩, ⟨237, true, (316367/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [0, 44, 9, 27, 32], ⟨17, true, (1503/10000)⟩⟩, ⟨.polynomial 15, [52, 29, 51, 60, 28, 59, 36], ⟨167, true, (148997/1000000)⟩⟩, ⟨.polynomial 44, [12, 29, 59, 2, 65, 28, 33], ⟨27, true, (104991/500000)⟩⟩, ⟨.polynomial 45, [4, 54, 28, 29, 61, 55, 35], ⟨256, true, (30023/200000)⟩⟩, ⟨.polynomial 46, [5, 31, 51, 30, 61, 58, 35], ⟨247, true, (181197/1000000)⟩⟩, ⟨.polynomial 19, [13, 49, 62, 59, 12, 53, 39], ⟨357, true, (40291/250000)⟩⟩, ⟨.polynomial 22, [3, 69, 63], ⟨25, true, (197991/500000)⟩⟩, ⟨.polynomial 54, [10, 30, 57], ⟨37, true, (356141/1000000)⟩⟩]
def state27 : List Endpoint := [⟨37, true, (356141/1000000)⟩, ⟨25, true, (197991/500000)⟩, ⟨357, true, (40291/250000)⟩, ⟨247, true, (181197/1000000)⟩, ⟨256, true, (30023/200000)⟩, ⟨27, true, (104991/500000)⟩, ⟨167, true, (148997/1000000)⟩, ⟨17, true, (1503/10000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [72, 7, 52], ⟨14, true, (3363/10000)⟩⟩, ⟨.polynomial 24, [11, 67, 23], ⟨234, true, (355917/1000000)⟩⟩, ⟨.polynomial 50, [12, 34, 60], ⟨237, true, (63347/200000)⟩⟩, ⟨.polynomial 25, [62, 61, 9], ⟨137, true, (334997/1000000)⟩⟩, ⟨.polynomial 26, [29, 34, 10], ⟨156, true, (18631/50000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (355917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [54, 70, 75, 30, 79, 15, 60], ⟨456, true, (28229/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 64, 76, 18, 6, 69, 20], ⟨146, true, (200889/500000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (200889/500000)⟩, ⟨456, true, (28229/200000)⟩, ⟨123, true, (355917/1000000)⟩, ⟨156, true, (18631/50000)⟩, ⟨137, true, (334997/1000000)⟩, ⟨237, true, (63347/200000)⟩, ⟨234, true, (355917/1000000)⟩, ⟨14, true, (3363/10000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [53, 60, 15, 80, 32, 74, 36], ⟨267, true, (113109/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [52, 31, 75, 19, 14, 9, 81], ⟨67, true, (19673/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 32, 76, 20, 75, 12, 65], ⟨567, true, (20533/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [52, 36, 38, 76, 9, 74, 73], ⟨347, true, (111/500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [53, 37, 39, 77, 78, 5, 4], ⟨467, true, (14191/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [54, 38, 40, 78, 27, 67, 26], ⟨478, true, (77901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [54, 6, 73, 36, 8, 81], ⟨126, true, (55067/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [55, 67, 11, 3, 23, 14], ⟨17, true, (150869/1000000)⟩⟩]
def state29 : List Endpoint := [⟨17, true, (150869/1000000)⟩, ⟨126, true, (55067/250000)⟩, ⟨478, true, (77901/500000)⟩, ⟨467, true, (14191/100000)⟩, ⟨347, true, (111/500)⟩, ⟨567, true, (20533/200000)⟩, ⟨67, true, (19673/125000)⟩, ⟨267, true, (113109/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨17, true, (150869/1000000)⟩, ⟨126, true, (55067/250000)⟩, ⟨478, true, (77901/500000)⟩, ⟨467, true, (14191/100000)⟩, ⟨347, true, (111/500)⟩, ⟨567, true, (20533/200000)⟩, ⟨67, true, (19673/125000)⟩, ⟨267, true, (113109/1000000)⟩, ⟨456, true, (28229/200000)⟩, ⟨123, true, (355917/1000000)⟩, ⟨156, true, (18631/50000)⟩, ⟨137, true, (334997/1000000)⟩, ⟨237, true, (63347/200000)⟩, ⟨25, true, (197991/500000)⟩, ⟨357, true, (40291/250000)⟩, ⟨247, true, (181197/1000000)⟩, ⟨256, true, (30023/200000)⟩, ⟨167, true, (148997/1000000)⟩, ⟨13, true, (41881/200000)⟩, ⟨569, true, (161179/500000)⟩, ⟨148, true, (68307/200000)⟩, ⟨356, true, (141579/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 22, 24, 28, 29, 37, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [24, 36, 11, 4, 9, 51], ⟨127, true, (243087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [25, 37, 12, 5, 25], ⟨137, false, (35051/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [26, 38, 13, 6, 46, 42], ⟨157, true, (121193/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [26, 13, 46, 24, 63, 16, 62], ⟨26, true, (25031/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [27, 14, 47, 25, 28, 44], ⟨146, false, (628179/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 22, 47, 48, 14, 17], ⟨236, true, (22309/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 23, 48, 49, 52, 10], ⟨346, true, (1519/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 24, 49, 50, 51, 21], ⟨356, true, (141811/1000000)⟩⟩]
def state30 : List Endpoint := [⟨356, true, (141811/1000000)⟩, ⟨346, true, (1519/10000)⟩, ⟨236, true, (22309/200000)⟩, ⟨146, false, (628179/1000000)⟩, ⟨26, true, (25031/200000)⟩, ⟨157, true, (121193/1000000)⟩, ⟨137, false, (35051/62500)⟩, ⟨127, true, (243087/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 25, 50, 51, 53, 28, 10], ⟨468, true, (36157/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 26, 12, 45, 46, 44, 28], ⟨579, true, (25391/200000)⟩⟩, ⟨.polynomial 32, [66, 10, 46], ⟨14, true, (336869/1000000)⟩⟩, ⟨.polynomial 51, [5, 27, 3], ⟨235, true, (403471/1000000)⟩⟩, ⟨.polynomial 34, [6, 19, 54], ⟨237, true, (158827/500000)⟩⟩, ⟨.polynomial 35, [63, 61, 4], ⟨248, true, (82657/250000)⟩⟩, ⟨.polynomial 38, [50, 16, 48], ⟨148, true, (170901/500000)⟩⟩, ⟨.polynomial 39, [20, 5, 48], ⟨569, true, (16131/50000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (16131/50000)⟩, ⟨148, true, (170901/500000)⟩, ⟨248, true, (82657/250000)⟩, ⟨237, true, (158827/500000)⟩, ⟨235, true, (403471/1000000)⟩, ⟨14, true, (336869/1000000)⟩, ⟨579, true, (25391/200000)⟩, ⟨468, true, (36157/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 52, [74, 59, 34, 8, 39], ⟨36, true, (13443/125000)⟩⟩, ⟨.polynomial 40, [26, 59, 4, 60, 15], ⟨236, true, (55849/500000)⟩⟩, ⟨.polynomial 53, [31, 65, 75, 6, 49], ⟨245, true, (23047/125000)⟩⟩, ⟨.polynomial 41, [78, 65, 8, 28, 45], ⟨13, true, (210591/1000000)⟩⟩, ⟨.polynomial 42, [0, 56, 9, 31, 44], ⟨17, true, (151213/1000000)⟩⟩, ⟨.polynomial 15, [64, 36, 63, 72, 32, 71, 48], ⟨167, true, (18663/125000)⟩⟩, ⟨.polynomial 44, [35, 33, 71, 2, 77, 31, 45], ⟨27, true, (211507/1000000)⟩⟩, ⟨.polynomial 45, [4, 66, 31, 32, 73, 67, 47], ⟨256, true, (15063/100000)⟩⟩]
def state32 : List Endpoint := [⟨256, true, (15063/100000)⟩, ⟨27, true, (211507/1000000)⟩, ⟨167, true, (18663/125000)⟩, ⟨17, true, (151213/1000000)⟩, ⟨13, true, (210591/1000000)⟩, ⟨245, true, (23047/125000)⟩, ⟨236, true, (55849/500000)⟩, ⟨36, true, (13443/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [5, 35, 63, 33, 73, 70, 47], ⟨247, true, (45479/250000)⟩⟩, ⟨.polynomial 19, [13, 61, 74, 71, 12, 65, 51], ⟨357, true, (161577/1000000)⟩⟩, ⟨.polynomial 22, [3, 81, 75], ⟨25, true, (397507/1000000)⟩⟩, ⟨.polynomial 54, [10, 33, 69], ⟨37, true, (44741/125000)⟩⟩, ⟨.polynomial 23, [84, 7, 64], ⟨14, true, (337213/1000000)⟩⟩, ⟨.polynomial 24, [11, 79, 22], ⟨234, true, (178299/500000)⟩⟩, ⟨.polynomial 50, [12, 37, 72], ⟨237, true, (317807/1000000)⟩⟩, ⟨.polynomial 25, [74, 73, 9], ⟨137, true, (41913/125000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (41913/125000)⟩, ⟨237, true, (317807/1000000)⟩, ⟨234, true, (178299/500000)⟩, ⟨14, true, (337213/1000000)⟩, ⟨37, true, (44741/125000)⟩, ⟨25, true, (397507/1000000)⟩, ⟨357, true, (161577/1000000)⟩, ⟨247, true, (45479/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [29, 37, 10], ⟨156, true, (186581/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (178299/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 82, 87, 30, 91, 15, 72], ⟨456, true, (141323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 76, 88, 18, 6, 81, 20], ⟨146, true, (201199/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [65, 72, 15, 92, 32, 86, 37], ⟨267, true, (56657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [64, 30, 87, 19, 14, 9, 93], ⟨67, true, (79007/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 31, 88, 20, 87, 12, 77], ⟨567, true, (25681/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 36, 38, 88, 9, 86, 85], ⟨347, true, (13883/62500)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (13883/62500)⟩, ⟨567, true, (25681/250000)⟩, ⟨67, true, (79007/500000)⟩, ⟨267, true, (56657/500000)⟩, ⟨146, true, (201199/500000)⟩, ⟨456, true, (141323/1000000)⟩, ⟨123, true, (178299/500000)⟩, ⟨156, true, (186581/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, true, (13883/62500)⟩, ⟨567, true, (25681/250000)⟩, ⟨67, true, (79007/500000)⟩, ⟨267, true, (56657/500000)⟩, ⟨146, true, (201199/500000)⟩, ⟨456, true, (141323/1000000)⟩, ⟨123, true, (178299/500000)⟩, ⟨156, true, (186581/500000)⟩, ⟨137, true, (41913/125000)⟩, ⟨237, true, (317807/1000000)⟩, ⟨14, true, (337213/1000000)⟩, ⟨25, true, (397507/1000000)⟩, ⟨357, true, (161577/1000000)⟩, ⟨247, true, (45479/250000)⟩, ⟨256, true, (15063/100000)⟩, ⟨167, true, (18663/125000)⟩, ⟨13, true, (210591/1000000)⟩, ⟨569, true, (16131/50000)⟩, ⟨148, true, (170901/500000)⟩, ⟨248, true, (82657/250000)⟩, ⟨356, true, (141811/1000000)⟩, ⟨346, true, (1519/10000)⟩, ⟨157, true, (121193/1000000)⟩, ⟨127, true, (243087/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 20, 24, 25, 26, 32, 33, 37, 39, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [27, 22, 23, 51, 52, 5, 4], ⟨467, true, (35517/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [28, 23, 24, 52, 20, 41, 19], ⟨478, true, (77947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [28, 6, 47, 23, 8, 55], ⟨126, true, (220833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [29, 41, 11, 3, 19, 13], ⟨17, true, (151463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [30, 42, 12, 4, 10, 57], ⟨127, true, (60837/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [31, 43, 13, 5, 31], ⟨137, false, (35043/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [32, 44, 14, 6, 52, 48], ⟨157, true, (121237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [32, 14, 52, 27, 69, 18, 68], ⟨26, true, (125317/1000000)⟩⟩]
def state35 : List Endpoint := [⟨26, true, (125317/1000000)⟩, ⟨157, true, (121237/1000000)⟩, ⟨137, false, (35043/62500)⟩, ⟨127, true, (60837/250000)⟩, ⟨17, true, (151463/1000000)⟩, ⟨126, true, (220833/1000000)⟩, ⟨478, true, (77947/500000)⟩, ⟨467, true, (35517/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [33, 15, 53, 28, 34, 50], ⟨146, false, (627947/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 24, 53, 54, 15, 18], ⟨236, true, (111861/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 25, 54, 55, 58, 10], ⟨346, true, (30391/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 26, 55, 56, 57, 23], ⟨356, true, (17739/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 27, 56, 57, 59, 30, 10], ⟨468, true, (1447/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 28, 12, 51, 52, 50, 30], ⟨579, true, (127007/1000000)⟩⟩, ⟨.polynomial 32, [72, 10, 52], ⟨14, true, (337463/1000000)⟩⟩, ⟨.polynomial 51, [5, 29, 3], ⟨235, true, (404403/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (404403/1000000)⟩, ⟨14, true, (337463/1000000)⟩, ⟨579, true, (127007/1000000)⟩, ⟨468, true, (1447/10000)⟩, ⟨356, true, (17739/125000)⟩, ⟨346, true, (30391/200000)⟩, ⟨236, true, (111861/1000000)⟩, ⟨146, false, (627947/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 34, [6, 19, 60], ⟨237, true, (12727/40000)⟩⟩, ⟨.polynomial 35, [69, 67, 4], ⟨248, true, (3307/10000)⟩⟩, ⟨.polynomial 38, [56, 16, 54], ⟨148, true, (170947/500000)⟩⟩, ⟨.polynomial 39, [20, 5, 54], ⟨569, true, (322731/1000000)⟩⟩, ⟨.polynomial 52, [80, 65, 36, 8, 45], ⟨36, true, (1347/12500)⟩⟩, ⟨.polynomial 40, [27, 65, 4, 66, 15], ⟨236, true, (111923/1000000)⟩⟩, ⟨.polynomial 53, [33, 71, 81, 6, 55], ⟨245, true, (23111/125000)⟩⟩, ⟨.polynomial 41, [84, 71, 8, 29, 51], ⟨13, true, (42219/200000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (42219/200000)⟩, ⟨245, true, (23111/125000)⟩, ⟨236, true, (111923/1000000)⟩, ⟨36, true, (1347/12500)⟩, ⟨569, true, (322731/1000000)⟩, ⟨148, true, (170947/500000)⟩, ⟨248, true, (3307/10000)⟩, ⟨237, true, (12727/40000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [0, 62, 9, 32, 50], ⟨17, true, (37903/250000)⟩⟩, ⟨.polynomial 15, [70, 38, 69, 78, 33, 77, 54], ⟨167, true, (149449/1000000)⟩⟩, ⟨.polynomial 44, [37, 34, 77, 2, 83, 32, 51], ⟨27, true, (42471/200000)⟩⟩, ⟨.polynomial 45, [4, 72, 32, 33, 79, 73, 53], ⟨256, true, (150867/1000000)⟩⟩, ⟨.polynomial 46, [5, 36, 69, 34, 79, 76, 53], ⟨247, true, (22781/125000)⟩⟩, ⟨.polynomial 19, [13, 67, 80, 77, 12, 71, 57], ⟨357, true, (647/4000)⟩⟩, ⟨.polynomial 22, [3, 87, 81], ⟨25, true, (79671/200000)⟩⟩, ⟨.polynomial 54, [10, 33, 75], ⟨37, true, (179387/500000)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (179387/500000)⟩, ⟨25, true, (79671/200000)⟩, ⟨357, true, (647/4000)⟩, ⟨247, true, (22781/125000)⟩, ⟨256, true, (150867/1000000)⟩, ⟨27, true, (42471/200000)⟩, ⟨167, true, (149449/1000000)⟩, ⟨17, true, (37903/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨37, true, (179387/500000)⟩, ⟨25, true, (79671/200000)⟩, ⟨357, true, (647/4000)⟩, ⟨247, true, (22781/125000)⟩, ⟨256, true, (150867/1000000)⟩, ⟨27, true, (42471/200000)⟩, ⟨167, true, (149449/1000000)⟩, ⟨17, true, (37903/250000)⟩, ⟨13, true, (42219/200000)⟩, ⟨245, true, (23111/125000)⟩, ⟨236, true, (111923/1000000)⟩, ⟨36, true, (1347/12500)⟩, ⟨569, true, (322731/1000000)⟩, ⟨148, true, (170947/500000)⟩, ⟨248, true, (3307/10000)⟩, ⟨356, true, (17739/125000)⟩, ⟨346, true, (30391/200000)⟩, ⟨26, true, (125317/1000000)⟩, ⟨157, true, (121237/1000000)⟩, ⟨127, true, (60837/250000)⟩, ⟨126, true, (220833/1000000)⟩, ⟨567, true, (25681/250000)⟩, ⟨267, true, (56657/500000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 24, 25, 27, 29, 33, 35, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 23, [57, 7, 37], ⟨14, true, (84403/250000)⟩⟩, ⟨.polynomial 24, [11, 52, 17], ⟨234, true, (178439/500000)⟩⟩, ⟨.polynomial 50, [12, 24, 45], ⟨237, true, (318237/1000000)⟩⟩, ⟨.polynomial 25, [47, 46, 9], ⟨137, true, (335449/1000000)⟩⟩, ⟨.polynomial 26, [22, 25, 10], ⟨156, true, (37341/100000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (178439/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [39, 55, 60, 23, 64, 15, 45], ⟨456, true, (35353/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [38, 49, 61, 18, 6, 54, 20], ⟨146, true, (402663/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (402663/1000000)⟩, ⟨456, true, (35353/250000)⟩, ⟨123, true, (178439/500000)⟩, ⟨156, true, (37341/100000)⟩, ⟨137, true, (335449/1000000)⟩, ⟨237, true, (318237/1000000)⟩, ⟨234, true, (178439/500000)⟩, ⟨14, true, (84403/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [38, 45, 15, 65, 25, 59, 28], ⟨267, true, (113407/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [37, 25, 60, 19, 14, 9, 66], ⟨67, true, (7917/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [38, 26, 61, 20, 60, 12, 50], ⟨567, true, (25687/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [37, 29, 30, 61, 9, 59, 58], ⟨347, true, (111091/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 30, 31, 62, 63, 5, 4], ⟨467, true, (7107/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [39, 31, 32, 63, 27, 52, 26], ⟨478, true, (155927/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [39, 6, 58, 30, 8, 66], ⟨126, true, (221069/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [40, 52, 11, 3, 23, 14], ⟨17, true, (6069/40000)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (6069/40000)⟩, ⟨126, true, (221069/1000000)⟩, ⟨478, true, (155927/1000000)⟩, ⟨467, true, (7107/50000)⟩, ⟨347, true, (111091/500000)⟩, ⟨567, true, (25687/250000)⟩, ⟨67, true, (7917/50000)⟩, ⟨267, true, (113407/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [41, 53, 12, 4, 10, 68], ⟨127, true, (121733/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [42, 54, 13, 5, 42], ⟨137, false, (280317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 55, 14, 6, 63, 59], ⟨157, true, (121257/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [43, 14, 63, 34, 80, 20, 79], ⟨26, true, (125407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [44, 15, 64, 35, 45, 61], ⟨146, false, (313923/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 27, 64, 65, 15, 18], ⟨236, true, (11199/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 28, 65, 66, 69, 10], ⟨346, true, (151979/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 29, 66, 67, 68, 25], ⟨356, true, (70977/500000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (70977/500000)⟩, ⟨346, true, (151979/1000000)⟩, ⟨236, true, (11199/100000)⟩, ⟨146, false, (313923/500000)⟩, ⟨26, true, (125407/1000000)⟩, ⟨157, true, (121257/1000000)⟩, ⟨137, false, (280317/500000)⟩, ⟨127, true, (121733/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 30, 67, 68, 70, 37, 10], ⟨468, true, (5789/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 31, 12, 62, 63, 61, 37], ⟨579, true, (127029/1000000)⟩⟩, ⟨.polynomial 32, [83, 10, 63], ⟨14, true, (13509/40000)⟩⟩, ⟨.polynomial 51, [5, 31, 3], ⟨235, true, (404811/1000000)⟩⟩, ⟨.polynomial 34, [6, 19, 71], ⟨237, true, (318397/1000000)⟩⟩, ⟨.polynomial 35, [80, 78, 4], ⟨248, true, (13229/40000)⟩⟩, ⟨.polynomial 38, [67, 16, 65], ⟨148, true, (341927/1000000)⟩⟩, ⟨.polynomial 39, [20, 5, 65], ⟨569, true, (322777/1000000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (322777/1000000)⟩, ⟨148, true, (341927/1000000)⟩, ⟨248, true, (13229/40000)⟩, ⟨237, true, (318397/1000000)⟩, ⟨235, true, (404811/1000000)⟩, ⟨14, true, (13509/40000)⟩, ⟨579, true, (127029/1000000)⟩, ⟨468, true, (5789/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨569, true, (322777/1000000)⟩, ⟨148, true, (341927/1000000)⟩, ⟨248, true, (13229/40000)⟩, ⟨237, true, (318397/1000000)⟩, ⟨235, true, (404811/1000000)⟩, ⟨14, true, (13509/40000)⟩, ⟨356, true, (70977/500000)⟩, ⟨346, true, (151979/1000000)⟩, ⟨26, true, (125407/1000000)⟩, ⟨157, true, (121257/1000000)⟩, ⟨137, false, (280317/500000)⟩, ⟨127, true, (121733/500000)⟩, ⟨126, true, (221069/1000000)⟩, ⟨567, true, (25687/250000)⟩, ⟨67, true, (7917/50000)⟩, ⟨267, true, (113407/1000000)⟩, ⟨456, true, (35353/250000)⟩, ⟨123, true, (178439/500000)⟩, ⟨137, true, (335449/1000000)⟩, ⟨25, true, (79671/200000)⟩, ⟨247, true, (22781/125000)⟩, ⟨13, true, (42219/200000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15, 17, 21, 22, 23, 25, 26, 28, 33, 35, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 52, [58, 43, 21, 6, 23], ⟨36, true, (26963/250000)⟩⟩, ⟨.polynomial 40, [18, 43, 4, 44, 11], ⟨236, true, (112017/1000000)⟩⟩, ⟨.polynomial 53, [21, 49, 59, 6, 33], ⟨245, true, (185137/1000000)⟩⟩, ⟨.polynomial 41, [62, 49, 8, 20, 29], ⟨13, true, (211309/1000000)⟩⟩, ⟨.polynomial 42, [0, 40, 9, 22, 28], ⟨17, true, (151791/1000000)⟩⟩, ⟨.polynomial 15, [48, 25, 47, 56, 23, 55, 32], ⟨167, true, (149517/1000000)⟩⟩, ⟨.polynomial 44, [25, 24, 55, 2, 61, 23, 29], ⟨27, true, (106399/500000)⟩⟩, ⟨.polynomial 45, [4, 50, 23, 24, 57, 51, 31], ⟨256, true, (6039/40000)⟩⟩]
def state43 : List Endpoint := [⟨256, true, (6039/40000)⟩, ⟨27, true, (106399/500000)⟩, ⟨167, true, (149517/1000000)⟩, ⟨17, true, (151791/1000000)⟩, ⟨13, true, (211309/1000000)⟩, ⟨245, true, (185137/1000000)⟩, ⟨236, true, (112017/1000000)⟩, ⟨36, true, (26963/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 46, [5, 26, 47, 25, 57, 54, 31], ⟨247, true, (45601/250000)⟩⟩, ⟨.polynomial 19, [13, 45, 58, 55, 12, 49, 35], ⟨357, true, (6473/40000)⟩⟩, ⟨.polynomial 22, [3, 65, 59], ⟨25, true, (199399/500000)⟩⟩, ⟨.polynomial 54, [10, 25, 53], ⟨37, true, (44899/125000)⟩⟩, ⟨.polynomial 23, [68, 7, 48], ⟨14, true, (337791/1000000)⟩⟩, ⟨.polynomial 24, [11, 63, 20], ⟨234, true, (89249/250000)⟩⟩, ⟨.polynomial 50, [12, 29, 56], ⟨237, true, (39803/125000)⟩⟩, ⟨.polynomial 25, [58, 57, 9], ⟨137, true, (335517/1000000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (335517/1000000)⟩, ⟨237, true, (39803/125000)⟩, ⟨234, true, (89249/250000)⟩, ⟨14, true, (337791/1000000)⟩, ⟨37, true, (44899/125000)⟩, ⟨25, true, (199399/500000)⟩, ⟨357, true, (6473/40000)⟩, ⟨247, true, (45601/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [25, 29, 10], ⟨156, true, (186761/500000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (89249/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [50, 66, 71, 26, 75, 15, 56], ⟨456, true, (8841/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 60, 72, 18, 6, 65, 20], ⟨146, true, (20139/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [49, 56, 15, 76, 28, 70, 32], ⟨267, true, (113449/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [48, 28, 71, 19, 14, 9, 77], ⟨67, true, (79253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 29, 72, 20, 71, 12, 61], ⟨567, true, (102759/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 32, 34, 72, 9, 70, 69], ⟨347, true, (44441/200000)⟩⟩]
def state45 : List Endpoint := [⟨347, true, (44441/200000)⟩, ⟨567, true, (102759/1000000)⟩, ⟨67, true, (79253/500000)⟩, ⟨267, true, (113449/1000000)⟩, ⟨146, true, (20139/50000)⟩, ⟨456, true, (8841/62500)⟩, ⟨123, true, (89249/250000)⟩, ⟨156, true, (186761/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [49, 33, 35, 73, 74, 5, 4], ⟨467, true, (142173/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [50, 34, 36, 74, 27, 63, 26], ⟨478, true, (7797/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [50, 6, 69, 33, 8, 77], ⟨126, true, (221171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [51, 63, 11, 3, 23, 14], ⟨17, true, (75921/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [52, 64, 12, 4, 10, 79], ⟨127, true, (243521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [53, 65, 13, 5, 53], ⟨137, false, (560611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 66, 14, 6, 74, 70], ⟨157, true, (121267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [54, 14, 74, 37, 91, 20, 90], ⟨26, true, (62727/500000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (62727/500000)⟩, ⟨157, true, (121267/1000000)⟩, ⟨137, false, (560611/1000000)⟩, ⟨127, true, (243521/1000000)⟩, ⟨17, true, (75921/500000)⟩, ⟨126, true, (221171/1000000)⟩, ⟨478, true, (7797/50000)⟩, ⟨467, true, (142173/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [55, 15, 75, 38, 56, 72], ⟨146, false, (156951/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 27, 75, 76, 15, 18], ⟨236, true, (22409/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 28, 76, 77, 80, 10], ⟨346, true, (151989/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 29, 77, 78, 79, 25], ⟨356, true, (141973/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 30, 78, 79, 81, 37, 10], ⟨468, true, (28947/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 31, 12, 73, 74, 72, 37], ⟨579, true, (63519/500000)⟩⟩, ⟨.polynomial 32, [94, 10, 74], ⟨14, true, (168921/500000)⟩⟩, ⟨.polynomial 51, [5, 31, 3], ⟨235, true, (404993/1000000)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (404993/1000000)⟩, ⟨14, true, (168921/500000)⟩, ⟨579, true, (63519/500000)⟩, ⟨468, true, (28947/200000)⟩, ⟨356, true, (141973/1000000)⟩, ⟨346, true, (151989/1000000)⟩, ⟨236, true, (22409/200000)⟩, ⟨146, false, (156951/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨235, true, (404993/1000000)⟩, ⟨14, true, (168921/500000)⟩, ⟨579, true, (63519/500000)⟩, ⟨468, true, (28947/200000)⟩, ⟨356, true, (141973/1000000)⟩, ⟨346, true, (151989/1000000)⟩, ⟨236, true, (22409/200000)⟩, ⟨26, true, (62727/500000)⟩, ⟨157, true, (121267/1000000)⟩, ⟨137, false, (560611/1000000)⟩, ⟨127, true, (243521/1000000)⟩, ⟨126, true, (221171/1000000)⟩, ⟨478, true, (7797/50000)⟩, ⟨567, true, (102759/1000000)⟩, ⟨67, true, (79253/500000)⟩, ⟨267, true, (113449/1000000)⟩, ⟨456, true, (8841/62500)⟩, ⟨123, true, (89249/250000)⟩, ⟨137, true, (335517/1000000)⟩, ⟨25, true, (199399/500000)⟩, ⟨247, true, (45601/250000)⟩, ⟨13, true, (211309/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨15, false, (1998508989/3125000000)⟩, ⟨14, false, (22807/31250)⟩, ⟨38, false, (51660113403/100000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨28, false, (533817921603/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 17, 18, 19, 21, 22, 24, 29, 31, 36, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [6, 15, 42], ⟨237, true, (159247/500000)⟩⟩, ⟨.polynomial 35, [51, 49, 4], ⟨248, true, (66147/200000)⟩⟩, ⟨.polynomial 38, [38, 14, 36], ⟨148, true, (17097/50000)⟩⟩, ⟨.polynomial 39, [16, 5, 36], ⟨569, true, (322797/1000000)⟩⟩, ⟨.polynomial 52, [62, 47, 25, 8, 27], ⟨36, true, (107891/1000000)⟩⟩, ⟨.polynomial 40, [22, 47, 4, 48, 14], ⟨236, true, (112057/1000000)⟩⟩, ⟨.polynomial 53, [25, 53, 63, 6, 37], ⟨245, true, (92629/500000)⟩⟩, ⟨.polynomial 41, [66, 53, 8, 24, 33], ⟨13, true, (211403/1000000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (211403/1000000)⟩, ⟨245, true, (92629/500000)⟩, ⟨236, true, (112057/1000000)⟩, ⟨36, true, (107891/1000000)⟩, ⟨569, true, (322797/1000000)⟩, ⟨148, true, (17097/50000)⟩, ⟨248, true, (66147/200000)⟩, ⟨237, true, (159247/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 42, [0, 44, 9, 26, 32], ⟨17, true, (2373/15625)⟩⟩, ⟨.polynomial 55, [1, 44, 63, 53, 37], ⟨139, true, (8229/62500)⟩⟩, ⟨.polynomial 15, [53, 30, 52, 61, 28, 60, 37], ⟨167, true, (149549/1000000)⟩⟩, ⟨.polynomial 44, [30, 29, 60, 3, 66, 28, 34], ⟨27, true, (213021/1000000)⟩⟩, ⟨.polynomial 45, [5, 55, 28, 29, 62, 56, 36], ⟨256, true, (6041/40000)⟩⟩, ⟨.polynomial 46, [6, 31, 52, 30, 62, 59, 36], ⟨247, true, (182477/1000000)⟩⟩, ⟨.polynomial 19, [14, 50, 63, 60, 13, 54, 40], ⟨357, true, (80929/500000)⟩⟩, ⟨.polynomial 22, [3, 70, 64], ⟨25, true, (399021/1000000)⟩⟩]
def state49 : List Endpoint := [⟨25, true, (399021/1000000)⟩, ⟨357, true, (80929/500000)⟩, ⟨247, true, (182477/1000000)⟩, ⟨256, true, (6041/40000)⟩, ⟨27, true, (213021/1000000)⟩, ⟨167, true, (149549/1000000)⟩, ⟨139, true, (8229/62500)⟩, ⟨17, true, (2373/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 54, [11, 30, 58], ⟨37, true, (359397/1000000)⟩⟩, ⟨.polynomial 23, [73, 8, 53], ⟨14, true, (21117/62500)⟩⟩, ⟨.polynomial 24, [12, 68, 23], ⟨234, true, (178523/500000)⟩⟩, ⟨.polynomial 50, [13, 34, 61], ⟨237, true, (159253/500000)⟩⟩, ⟨.polynomial 25, [63, 62, 9], ⟨137, true, (335549/1000000)⟩⟩, ⟨.polynomial 26, [29, 34, 10], ⟨156, true, (14943/40000)⟩⟩, ⟨.polynomial 27, [3], ⟨123, true, (178523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [55, 71, 76, 30, 80, 16, 61], ⟨456, true, (141477/1000000)⟩⟩]
def state50 : List Endpoint := [⟨456, true, (141477/1000000)⟩, ⟨123, true, (178523/500000)⟩, ⟨156, true, (14943/40000)⟩, ⟨137, true, (335549/1000000)⟩, ⟨237, true, (159253/500000)⟩, ⟨234, true, (178523/500000)⟩, ⟨14, true, (21117/62500)⟩, ⟨37, true, (359397/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 9, 79, 7, 78, 14, 59], ⟨179, true, (97103/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 66, 78, 20, 7, 71, 22], ⟨146, true, (25177/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,6, false⟩, [55, 62, 17, 82, 33, 76, 37], ⟨267, true, (28367/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [54, 32, 77, 21, 15, 10, 83], ⟨67, true, (158589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [55, 33, 78, 22, 77, 13, 67], ⟨567, true, (25691/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 37, 39, 78, 10, 76, 75], ⟨347, true, (44443/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [55, 38, 40, 79, 80, 6, 4], ⟨467, true, (35547/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [56, 39, 41, 80, 29, 69, 28], ⟨478, true, (77973/500000)⟩⟩]
def state51 : List Endpoint := [⟨478, true, (77973/500000)⟩, ⟨467, true, (35547/250000)⟩, ⟨347, true, (44443/200000)⟩, ⟨567, true, (25691/250000)⟩, ⟨67, true, (158589/1000000)⟩, ⟨267, true, (28367/250000)⟩, ⟨146, true, (25177/62500)⟩, ⟨179, true, (97103/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨478, true, (77973/500000)⟩, ⟨467, true, (35547/250000)⟩, ⟨347, true, (44443/200000)⟩, ⟨567, true, (25691/250000)⟩, ⟨67, true, (158589/1000000)⟩, ⟨267, true, (28367/250000)⟩, ⟨146, true, (25177/62500)⟩, ⟨179, true, (97103/1000000)⟩, ⟨456, true, (141477/1000000)⟩, ⟨123, true, (178523/500000)⟩, ⟨156, true, (14943/40000)⟩, ⟨137, true, (335549/1000000)⟩, ⟨237, true, (159253/500000)⟩, ⟨14, true, (21117/62500)⟩, ⟨25, true, (399021/1000000)⟩, ⟨357, true, (80929/500000)⟩, ⟨247, true, (182477/1000000)⟩, ⟨256, true, (6041/40000)⟩, ⟨167, true, (149549/1000000)⟩, ⟨13, true, (211403/1000000)⟩, ⟨569, true, (322797/1000000)⟩, ⟨148, true, (17097/50000)⟩, ⟨356, true, (141973/1000000)⟩, ⟨346, true, (151989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (87627/100000)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨124, false, (109477/125000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨35, false, (87627/100000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (15523/125000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 24, 28, 29, 36, 37, 54, 55, 56, 57, 58, 59, 63, 65, 67, 68, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [26, 6, 37, 23, 9, 45], ⟨126, true, (6913/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [27, 34, 12, 3, 20, 14], ⟨17, true, (18987/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [28, 35, 13, 4, 11, 47], ⟨127, true, (48709/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [29, 36, 14, 5, 29], ⟨137, false, (560601/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [30, 37, 15, 6, 42, 39], ⟨157, true, (121271/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [30, 15, 42, 27, 58, 19, 57], ⟨26, true, (62739/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [31, 16, 43, 28, 32, 41], ⟨146, false, (125557/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 25, 43, 44, 16, 19], ⟨236, true, (112069/1000000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (112069/1000000)⟩, ⟨146, false, (125557/200000)⟩, ⟨26, true, (62739/500000)⟩, ⟨157, true, (121271/1000000)⟩, ⟨137, false, (560601/1000000)⟩, ⟨127, true, (48709/200000)⟩, ⟨17, true, (18987/125000)⟩, ⟨126, true, (6913/31250)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 26, 44, 45, 48, 10], ⟨346, true, (75997/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 27, 45, 46, 47, 24], ⟨356, true, (141981/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 28, 46, 47, 49, 31, 10], ⟨468, true, (144739/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 29, 12, 44, 45, 43, 31], ⟨579, true, (63521/500000)⟩⟩, ⟨.polynomial 30, [6, 59, 54], ⟨28, true, (155739/500000)⟩⟩, ⟨.polynomial 32, [62, 11, 46], ⟨14, true, (42237/125000)⟩⟩, ⟨.polynomial 51, [6, 31, 4], ⟨235, true, (16203/40000)⟩⟩, ⟨.polynomial 34, [7, 20, 51], ⟨237, true, (318537/1000000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (318537/1000000)⟩, ⟨235, true, (16203/40000)⟩, ⟨14, true, (42237/125000)⟩, ⟨28, true, (155739/500000)⟩, ⟨579, true, (63521/500000)⟩, ⟨468, true, (144739/1000000)⟩, ⟨356, true, (141981/1000000)⟩, ⟨346, true, (75997/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 35, [60, 58, 5], ⟨248, true, (330739/1000000)⟩⟩, ⟨.polynomial 56, [60, 14, 12], ⟨125, true, (57227/125000)⟩⟩, ⟨.polynomial 57, [43, 8, 55], ⟨156, false, (641289/1000000)⟩⟩, ⟨.polynomial 39, [22, 7, 50], ⟨569, true, (161403/500000)⟩⟩, ⟨.polynomial 52, [71, 57, 39, 10, 45], ⟨36, true, (26977/250000)⟩⟩, ⟨.polynomial 40, [30, 57, 5, 58, 17], ⟨236, true, (56037/500000)⟩⟩, ⟨.polynomial 53, [36, 63, 72, 7, 52], ⟨245, true, (37063/200000)⟩⟩, ⟨.polynomial 41, [75, 63, 9, 32, 51], ⟨13, true, (52861/250000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (52861/250000)⟩, ⟨245, true, (37063/200000)⟩, ⟨236, true, (56037/500000)⟩, ⟨36, true, (26977/250000)⟩, ⟨569, true, (161403/500000)⟩, ⟨156, false, (641289/1000000)⟩, ⟨125, true, (57227/125000)⟩, ⟨248, true, (330739/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨13, true, (52861/250000)⟩, ⟨245, true, (37063/200000)⟩, ⟨236, true, (56037/500000)⟩, ⟨36, true, (26977/250000)⟩, ⟨569, true, (161403/500000)⟩, ⟨156, false, (641289/1000000)⟩, ⟨125, true, (57227/125000)⟩, ⟨248, true, (330739/1000000)⟩, ⟨14, true, (42237/125000)⟩, ⟨28, true, (155739/500000)⟩, ⟨579, true, (63521/500000)⟩, ⟨346, true, (75997/500000)⟩, ⟨157, true, (121271/1000000)⟩, ⟨127, true, (48709/200000)⟩, ⟨126, true, (6913/31250)⟩, ⟨67, true, (158589/1000000)⟩, ⟨267, true, (28367/250000)⟩, ⟨179, true, (97103/1000000)⟩, ⟨456, true, (141477/1000000)⟩, ⟨123, true, (178523/500000)⟩, ⟨137, true, (335549/1000000)⟩, ⟨247, true, (182477/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (109477/125000)⟩, ⟨125, false, (51611996003/62500000000)⟩, ⟨234, false, (81981085111/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (12373/100000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (536721/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 19, 21, 23, 28, 29, 31, 32, 33, 35, 40, 48, 50, 51, 53, 55, 56, 57, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 76] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [0, 28, 8, 20, 23], ⟨17, true, (151909/1000000)⟩⟩, ⟨.polynomial 15, [31, 22, 30, 38, 21, 37, 26], ⟨167, true, (37391/250000)⟩⟩, ⟨.polynomial 45, [3, 32, 20, 21, 38, 33, 25], ⟨256, true, (151047/1000000)⟩⟩, ⟨.polynomial 58, [9, 29, 17, 13, 0, 20, 8], ⟨279, true, (133087/1000000)⟩⟩, ⟨.polynomial 54, [7, 19, 33], ⟨37, true, (359497/1000000)⟩⟩, ⟨.polynomial 23, [46, 4, 33], ⟨14, true, (337909/1000000)⟩⟩, ⟨.polynomial 24, [8, 42, 17], ⟨234, true, (89267/250000)⟩⟩, ⟨.polynomial 50, [9, 23, 36], ⟨237, true, (159271/500000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (159271/500000)⟩, ⟨234, true, (89267/250000)⟩, ⟨14, true, (337909/1000000)⟩, ⟨37, true, (359497/1000000)⟩, ⟨279, true, (133087/1000000)⟩, ⟨256, true, (151047/1000000)⟩, ⟨167, true, (37391/250000)⟩, ⟨17, true, (151909/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 25, [38, 37, 6], ⟨137, true, (83891/250000)⟩⟩, ⟨.polynomial 27, [2], ⟨123, true, (89267/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [34, 22, 23, 45, 3, 44, 43], ⟨347, true, (222219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [34, 39, 2, 0, 34], ⟨137, false, (560597/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [0, 10, 41, 42, 2, 4], ⟨236, true, (1401/12500)⟩⟩]
def state56 : List Endpoint := [⟨236, true, (1401/12500)⟩, ⟨137, false, (560597/1000000)⟩, ⟨347, true, (222219/1000000)⟩, ⟨123, true, (89267/250000)⟩, ⟨137, true, (83891/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-155739/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-337909/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-89267/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-330739/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-1401/12500),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-161403/500000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-133087/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-359497/1000000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (155739/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((155739/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨14, true, (337909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((337909/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (89267/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((89267/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (330739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((330739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (1401/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((1401/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (161403/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((161403/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (133087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((133087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (359497/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((359497/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((148293/1000000),(268917/500000)), ((127843/1000000),(93703/200000)), ((537309/1000000),(438123/500000)), ((67187/125000),(875743/1000000)), ((67187/125000),(438123/500000)), ((67187/125000),(875743/1000000)), ((15327/40000),(45169/62500)), ((599/4000),(429007/1000000)), ((26093/100000),(86833/125000)), ((440999/1000000),(782743/1000000)), ((354471/500000),1), ((124257/1000000),(124131/250000)), ((127843/1000000),(248293/500000)), ((710949/1000000),1)]

def box0 : Box := [((147031/1000000),(537907/1000000)), ((127609/1000000),(468573/1000000)), ((53627/100000),(87627/100000)), ((536721/1000000),(109477/125000)), ((536721/1000000),(87627/100000)), ((536721/1000000),(109477/125000)), ((190873/500000),(723231/1000000)), ((148711/1000000),(215067/500000)), ((25927/100000),(695043/1000000)), ((87789/200000),(391431/500000)), ((708229/1000000),1), ((124221/1000000),(496699/1000000)), ((127609/1000000),(497429/1000000)), ((354841/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(147031/1000000)⟩, ⟨1,1,true,(127609/1000000)⟩, ⟨2,0,false,(537907/1000000)⟩, ⟨3,12,true,(127609/1000000)⟩, ⟨4,11,true,(124221/1000000)⟩, ⟨5,1,false,(468573/1000000)⟩, ⟨6,11,false,(496699/1000000)⟩, ⟨7,10,true,(708229/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((147031/1000000),(537907/1000000)), ((127609/1000000),(468573/1000000)), ((53627/100000),(87627/100000)), ((268531/500000),(109477/125000)), ((536721/1000000),(87627/100000)), ((536721/1000000),(875779/1000000)), ((190873/500000),(36141/50000)), ((149707/1000000),(215067/500000)), ((32587/125000),(695043/1000000)), ((87789/200000),(391431/500000)), ((708229/1000000),1), ((124221/1000000),(496699/1000000)), ((127609/1000000),(49663/100000)), ((355159/500000),1)]
def cutGroup1 : List Cut := [⟨8,3,true,(536777/1000000)⟩, ⟨9,3,true,(268531/500000)⟩, ⟨10,5,false,(875779/1000000)⟩, ⟨10,13,true,(355159/500000)⟩, ⟨11,7,true,(149707/1000000)⟩, ⟨12,12,false,(49663/100000)⟩, ⟨13,6,false,(36141/50000)⟩, ⟨14,8,true,(32587/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((147031/1000000),(537907/1000000)), ((127609/1000000),(468573/1000000)), ((536721/1000000),(87627/100000)), ((268531/500000),(875779/1000000)), ((536721/1000000),(87627/100000)), ((268531/500000),(875779/1000000)), ((382917/1000000),(36141/50000)), ((149707/1000000),(429177/1000000)), ((32587/125000),(694721/1000000)), ((5509/12500),(156561/200000)), ((708229/1000000),1), ((124221/1000000),(496699/1000000)), ((127609/1000000),(49663/100000)), ((355159/500000),1)]
def cutGroup2 : List Cut := [⟨15,9,false,(156561/200000)⟩, ⟨16,7,false,(429177/1000000)⟩, ⟨17,6,true,(382917/1000000)⟩, ⟨18,8,false,(694721/1000000)⟩, ⟨19,9,true,(5509/12500)⟩, ⟨20,3,false,(875779/1000000)⟩, ⟨20,5,true,(268531/500000)⟩, ⟨21,2,true,(536721/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((148163/1000000),(53787/100000)), ((63907/500000),(468573/1000000)), ((536721/1000000),(438129/500000)), ((268531/500000),(875779/1000000)), ((268531/500000),(438129/500000)), ((268531/500000),(875779/1000000)), ((382917/1000000),(36141/50000)), ((149707/1000000),(429177/1000000)), ((32587/125000),(694721/1000000)), ((5509/12500),(156561/200000)), ((708229/1000000),1), ((124257/1000000),(496699/1000000)), ((63907/500000),(49663/100000)), ((355159/500000),1)]
def cutGroup3 : List Cut := [⟨22,2,false,(438129/500000)⟩, ⟨23,4,false,(438129/500000)⟩, ⟨24,4,true,(268531/500000)⟩, ⟨0,0,true,(148163/1000000)⟩, ⟨1,1,true,(63907/500000)⟩, ⟨2,0,false,(53787/100000)⟩, ⟨3,12,true,(63907/500000)⟩, ⟨4,11,true,(124257/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((148163/1000000),(53787/100000)), ((63907/500000),(7321/15625)), ((536721/1000000),(438129/500000)), ((537309/1000000),(875779/1000000)), ((268531/500000),(438129/500000)), ((268531/500000),(875743/1000000)), ((382917/1000000),(36141/50000)), ((599/4000),(429177/1000000)), ((32587/125000),(694721/1000000)), ((5509/12500),(156561/200000)), ((354321/500000),1), ((124257/1000000),(496573/1000000)), ((63907/500000),(49663/100000)), ((2221/3125),1)]
def cutGroup4 : List Cut := [⟨5,1,false,(7321/15625)⟩, ⟨6,11,false,(496573/1000000)⟩, ⟨7,10,true,(354321/500000)⟩, ⟨8,3,true,(268547/500000)⟩, ⟨9,3,true,(537309/1000000)⟩, ⟨10,5,false,(875743/1000000)⟩, ⟨10,13,true,(2221/3125)⟩, ⟨11,7,true,(599/4000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((148163/1000000),(53787/100000)), ((63907/500000),(7321/15625)), ((536721/1000000),(438129/500000)), ((537309/1000000),(875779/1000000)), ((268531/500000),(438129/500000)), ((268531/500000),(875743/1000000)), ((19157/50000),(722727/1000000)), ((599/4000),(429057/1000000)), ((260901/1000000),(69469/100000)), ((110241/250000),(782769/1000000)), ((354321/500000),1), ((124257/1000000),(496573/1000000)), ((63907/500000),(248299/500000)), ((2221/3125),1)]
def cutGroup5 : List Cut := [⟨12,12,false,(248299/500000)⟩, ⟨13,6,false,(722727/1000000)⟩, ⟨14,8,true,(260901/1000000)⟩, ⟨15,9,false,(782769/1000000)⟩, ⟨16,7,false,(429057/1000000)⟩, ⟨17,6,true,(19157/50000)⟩, ⟨18,8,false,(69469/100000)⟩, ⟨19,9,true,(110241/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((148293/1000000),(53787/100000)), ((127843/1000000),(7321/15625)), ((268531/500000),(438123/500000)), ((537309/1000000),(875743/1000000)), ((537309/1000000),(438123/500000)), ((537309/1000000),(875743/1000000)), ((19157/50000),(722727/1000000)), ((599/4000),(429057/1000000)), ((260901/1000000),(69469/100000)), ((110241/250000),(782769/1000000)), ((354321/500000),1), ((124257/1000000),(496573/1000000)), ((63907/500000),(248299/500000)), ((2221/3125),1)]
def cutGroup6 : List Cut := [⟨20,3,false,(875743/1000000)⟩, ⟨20,5,true,(537309/1000000)⟩, ⟨21,2,true,(268531/500000)⟩, ⟨22,2,false,(438123/500000)⟩, ⟨23,4,false,(438123/500000)⟩, ⟨24,4,true,(537309/1000000)⟩, ⟨0,0,true,(148293/1000000)⟩, ⟨1,1,true,(127843/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((148293/1000000),(268917/500000)), ((127843/1000000),(93703/200000)), ((268531/500000),(438123/500000)), ((67187/125000),(875743/1000000)), ((537309/1000000),(438123/500000)), ((537309/1000000),(875743/1000000)), ((19157/50000),(722727/1000000)), ((599/4000),(429057/1000000)), ((260901/1000000),(69469/100000)), ((110241/250000),(782769/1000000)), ((354471/500000),1), ((124257/1000000),(124131/250000)), ((127843/1000000),(248299/500000)), ((710949/1000000),1)]
def cutGroup7 : List Cut := [⟨2,0,false,(268917/500000)⟩, ⟨3,12,true,(127843/1000000)⟩, ⟨5,1,false,(93703/200000)⟩, ⟨6,11,false,(124131/250000)⟩, ⟨7,10,true,(354471/500000)⟩, ⟨8,3,true,(26867/50000)⟩, ⟨9,3,true,(67187/125000)⟩, ⟨10,13,true,(710949/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((148293/1000000),(268917/500000)), ((127843/1000000),(93703/200000)), ((268531/500000),(438123/500000)), ((67187/125000),(875743/1000000)), ((537309/1000000),(438123/500000)), ((537309/1000000),(875743/1000000)), ((15327/40000),(45169/62500)), ((599/4000),(429007/1000000)), ((26093/100000),(86833/125000)), ((440999/1000000),(782743/1000000)), ((354471/500000),1), ((124257/1000000),(124131/250000)), ((127843/1000000),(248293/500000)), ((710949/1000000),1)]
def cutGroup8 : List Cut := [⟨12,12,false,(248293/500000)⟩, ⟨13,6,false,(45169/62500)⟩, ⟨14,8,true,(26093/100000)⟩, ⟨15,9,false,(782743/1000000)⟩, ⟨16,7,false,(429007/1000000)⟩, ⟨17,6,true,(15327/40000)⟩, ⟨18,8,false,(86833/125000)⟩, ⟨19,9,true,(440999/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨20,5,true,(67187/125000)⟩, ⟨21,2,true,(537309/1000000)⟩, ⟨24,4,true,(67187/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  exact coordinate_bounds p hbox hs hstate56


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmppmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppmpm
