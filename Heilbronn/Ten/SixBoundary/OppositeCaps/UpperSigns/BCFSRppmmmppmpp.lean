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

/-! The scalar contradiction of the BC/FS route Rppmmmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppmpp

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) true] ++ base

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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨149, false, (231979/500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨137, false, (37006145915109/62750000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨25, false, (1384731543299/2008000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21626458413233/62750000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨238, true, (279/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (21626427413233/62750000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5495471401/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (231979/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((231979/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (84550049059677/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((84550049059677/125500000000000))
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
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,8) true (104308911/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((104308911/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21626458413233/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21626458413233/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (268021/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-268021/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5495471401/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5495471401/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 3 2 4 6 8
def clause : Clause := [[(1,[246, 38]), (-1,[468, 23]), (-1,[268, 34]), (-1,[248, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (-1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(-1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(-1,[134, 268]), (-1,[148, 236]), (1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 8 0 3 6 7
def clause : Clause := [[(-1,[36, 278]), (-1,[367, 28]), (1,[67, 238]), (-1,[37, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 8 3 1 6 7
def clause : Clause := [[(-1,[136, 278]), (1,[167, 238]), (-1,[367, 128]), (-1,[137, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 1 2 3 6 8
def clause : Clause := [[(-1,[236, 158]), (-1,[368, 125]), (-1,[268, 135]), (1,[238, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(1,[234, 168]), (-1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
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
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(-1,[345, 268]), (-1,[458, 236]), (1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 2 4 6 8
def clause : Clause := [[(1,[246, 138]), (-1,[468, 123]), (-1,[268, 134]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 0 2 3 4
def clause : Clause := [[(-1,[23, 457]), (-1,[234, 57]), (-1,[34, 257]), (1,[24, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(-1,[13, 367]), (1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(-1,[26, 568]), (-1,[56, 268]), (1,[68, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,2,3,4,8⟩
def clause : Clause := [[(-1,[236, 468]), (1,[246, 368]), (-1,[268, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(1,[346, 167]), (-1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(-1,[237, 457]), (1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 7 2 3 6 8
def clause : Clause := [[(-1,[236, 78]), (-1,[368, 27]), (-1,[268, 37]), (1,[238, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.2
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 33, 25], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [67, 54, 64, 61, 17], ⟨13, true, (53067/500000)⟩⟩, ⟨.polynomial 2, [68, 53, 66, 59, 16], ⟨28, true, (29603/250000)⟩⟩, ⟨.polynomial 3, [69, 48, 66, 52, 20], ⟨123, true, (109853/1000000)⟩⟩, ⟨.polynomial 4, [0, 48, 50, 49, 16], ⟨128, true, (121041/500000)⟩⟩, ⟨.polynomial 5, [71, 44, 3, 54, 20], ⟨123, true, (112769/1000000)⟩⟩, ⟨.polynomial 6, [72, 41, 66, 52, 19], ⟨235, true, (45937/125000)⟩⟩, ⟨.polynomial 7, [67, 45, 64, 47, 22], ⟨358, true, (59287/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (59287/500000)⟩, ⟨235, true, (45937/125000)⟩, ⟨123, true, (112769/1000000)⟩, ⟨128, true, (121041/500000)⟩, ⟨123, true, (109853/1000000)⟩, ⟨28, true, (29603/250000)⟩, ⟨13, true, (53067/500000)⟩, ⟨347, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [2, 46, 54, 47, 11], ⟨234, true, (36977/125000)⟩⟩, ⟨.polynomial 8, [3, 47, 55, 48, 21], ⟨138, true, (309267/1000000)⟩⟩, ⟨.polynomial 9, [50, 43, 49, 46, 15], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [50, 43, 0, 45, 15], ⟨346, true, (127253/1000000)⟩⟩, ⟨.polynomial 11, [49, 44, 48, 46, 16], ⟨356, true, (124107/1000000)⟩⟩, ⟨.polynomial 12, [74, 37, 68, 51, 20], ⟨48, true, (34827/250000)⟩⟩, ⟨.polynomial 13, [5, 38, 59, 52, 21], ⟨248, true, (75519/500000)⟩⟩, ⟨.polynomial 14, [75, 57, 67, 8, 31], ⟨357, true, (8947/62500)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (8947/62500)⟩, ⟨248, true, (75519/500000)⟩, ⟨48, true, (34827/250000)⟩, ⟨356, true, (124107/1000000)⟩, ⟨346, true, (127253/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨138, true, (309267/1000000)⟩, ⟨234, true, (36977/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [79, 55, 71, 10, 25], ⟨13, true, (27383/250000)⟩⟩, ⟨.polynomial 16, [0, 37, 67, 54, 19], ⟨15, true, (110921/1000000)⟩⟩, ⟨.polynomial 17, [12, 43, 63, 51, 25], ⟨127, true, (91297/500000)⟩⟩, ⟨.polynomial 18, [56, 44, 52, 49, 26], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 19, [78, 45, 74, 53, 19], ⟨17, true, (102863/1000000)⟩⟩, ⟨.polynomial 20, [1, 87, 54, 85, 5, 84, 26], ⟨27, true, (115983/1000000)⟩⟩, ⟨.polynomial 21, [45, 88, 63, 83, 7, 81, 35], ⟨246, true, (19893/200000)⟩⟩, ⟨.polynomial 22, [47, 83, 13, 79, 61, 5, 30], ⟨58, true, (165561/500000)⟩⟩]
def state2 : List Endpoint := [⟨58, true, (165561/500000)⟩, ⟨246, true, (19893/200000)⟩, ⟨27, true, (115983/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91297/500000)⟩, ⟨15, true, (110921/1000000)⟩, ⟨13, true, (27383/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [63, 86, 79, 72, 7, 1, 39], ⟨126, true, (121429/1000000)⟩⟩, ⟨.polynomial 24, [85, 66, 17, 87, 1, 73, 38], ⟨256, true, (193243/1000000)⟩⟩, ⟨.polynomial 25, [65, 67, 50, 74, 64, 1, 29], ⟨246, true, (147509/1000000)⟩⟩, ⟨.polynomial 26, [88, 69, 67, 5, 83, 74, 41], ⟨247, true, (3543/25000)⟩⟩, ⟨.polynomial 27, [52, 75, 18, 0, 66, 9, 35], ⟨278, true, (39547/250000)⟩⟩, ⟨.polynomial 28, [88, 0, 61, 26, 87, 70, 39], ⟨67, true, (7771/62500)⟩⟩, ⟨.polynomial 29, [64, 1, 62, 25, 63, 71, 40], ⟨167, true, (152011/1000000)⟩⟩, ⟨.polynomial 30, [24, 56, 73, 70, 78, 61, 40], ⟨357, true, (151943/1000000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (151943/1000000)⟩, ⟨167, true, (152011/1000000)⟩, ⟨67, true, (7771/62500)⟩, ⟨278, true, (39547/250000)⟩, ⟨247, true, (3543/25000)⟩, ⟨246, true, (147509/1000000)⟩, ⟨256, true, (193243/1000000)⟩, ⟨126, true, (121429/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [98, 61, 92, 5, 96, 20, 43], ⟨46, true, (194589/1000000)⟩⟩, ⟨.polynomial 32, [81, 54, 64, 76, 74, 70, 43], ⟨156, true, (36859/125000)⟩⟩, ⟨.polynomial 33, [58, 21, 24, 63, 72, 0, 41], ⟨568, true, (51803/500000)⟩⟩, ⟨.polynomial 34, [59, 3, 25, 63, 73, 15, 42], ⟨578, true, (23291/250000)⟩⟩, ⟨.polynomial 35, [102, 1, 96, 77, 100, 67, 47], ⟨68, true, (132969/1000000)⟩⟩, ⟨.polynomial 36, [76, 78, 82, 68, 31, 60, 49], ⟨168, true, (189217/1000000)⟩⟩, ⟨.polynomial 37, [16, 90, 80], ⟨25, true, (301983/1000000)⟩⟩, ⟨.polynomial 38, [98, 6, 27], ⟨34, true, (207421/500000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (207421/500000)⟩, ⟨25, true, (301983/1000000)⟩, ⟨168, true, (189217/1000000)⟩, ⟨68, true, (132969/1000000)⟩, ⟨578, true, (23291/250000)⟩, ⟨568, true, (51803/500000)⟩, ⟨156, true, (36859/125000)⟩, ⟨46, true, (194589/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨34, true, (207421/500000)⟩, ⟨25, true, (301983/1000000)⟩, ⟨168, true, (189217/1000000)⟩, ⟨68, true, (132969/1000000)⟩, ⟨578, true, (23291/250000)⟩, ⟨357, true, (151943/1000000)⟩, ⟨167, true, (152011/1000000)⟩, ⟨67, true, (7771/62500)⟩, ⟨247, true, (3543/25000)⟩, ⟨246, true, (147509/1000000)⟩, ⟨256, true, (193243/1000000)⟩, ⟨27, true, (115983/1000000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (91297/500000)⟩, ⟨15, true, (110921/1000000)⟩, ⟨48, true, (34827/250000)⟩, ⟨346, true, (127253/1000000)⟩, ⟨149, false, (231979/500000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (26005013037/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨25, false, (1384731543299/2008000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5495471401/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 8, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 26, 28, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 64, 65, 66, 67, 68, 70, 71, 72, 74, 77, 78, 79, 80, 81, 82, 85, 87, 88, 90, 92, 94, 96, 99, 100, 103, 105, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [60, 7, 45], ⟨37, true, (4849/15625)⟩⟩, ⟨.polynomial 40, [61, 4, 45], ⟨38, true, (318969/1000000)⟩⟩, ⟨.polynomial 41, [60, 14, 41], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 42, [58, 12, 20], ⟨234, true, (183881/500000)⟩⟩, ⟨.polynomial 43, [56, 18, 17], ⟨125, true, (6071/15625)⟩⟩, ⟨.polynomial 44, [51, 50, 11], ⟨137, true, (338011/1000000)⟩⟩, ⟨.polynomial 45, [52, 50, 8], ⟨138, true, (375217/1000000)⟩⟩, ⟨.polynomial 46, [20, 11, 42], ⟨158, true, (149557/500000)⟩⟩]
def state5 : List Endpoint := [⟨158, true, (149557/500000)⟩, ⟨138, true, (375217/1000000)⟩, ⟨137, true, (338011/1000000)⟩, ⟨125, true, (6071/15625)⟩, ⟨234, true, (183881/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨38, true, (318969/1000000)⟩, ⟨37, true, (4849/15625)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [7, 38], ⟨78, true, (143363/1000000)⟩⟩, ⟨.polynomial 48, [5], ⟨123, true, (183881/500000)⟩⟩, ⟨.polynomial 49, [25], ⟨13, true, (110921/1000000)⟩⟩, ⟨.polynomial 50, [58], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 51, [], ⟨23, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [46, 65, 70, 24, 77, 44], ⟨37, false, (313773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,2, false⟩, [45, 19, 71, 13, 78, 15], ⟨27, true, (116789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [1, 60, 22, 75, 76, 20], ⟨356, true, (25073/200000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (25073/200000)⟩, ⟨27, true, (116789/1000000)⟩, ⟨37, false, (313773/500000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (110921/1000000)⟩, ⟨123, true, (183881/500000)⟩, ⟨78, true, (143363/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [46, 60, 19, 76, 75, 66, 57], ⟨456, true, (32949/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [46, 34, 26, 72, 79, 6, 14], ⟨16, true, (31151/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [45, 62, 69, 73, 81, 18, 34], ⟨46, true, (104417/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [46, 63, 70, 74, 4, 18, 10], ⟨67, true, (166049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [47, 64, 71, 75, 73, 69, 58], ⟨146, true, (214697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [48, 65, 72, 76, 16, 68, 13], ⟨156, true, (407497/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [49, 66, 73, 77, 74, 27, 26], ⟨567, true, (106227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [50, 67, 74, 78, 37, 17, 58], ⟨167, true, (4197/25000)⟩⟩]
def state7 : List Endpoint := [⟨167, true, (4197/25000)⟩, ⟨567, true, (106227/1000000)⟩, ⟨156, true, (407497/1000000)⟩, ⟨146, true, (214697/500000)⟩, ⟨67, true, (166049/1000000)⟩, ⟨46, true, (104417/500000)⟩, ⟨16, true, (31151/250000)⟩, ⟨456, true, (32949/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 37, 38, 76, 20, 74, 73], ⟨347, true, (221099/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [50, 38, 39, 77, 34, 8, 4], ⟨467, true, (167437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [50, 5, 72, 43, 16, 79], ⟨126, true, (118521/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [51, 66, 21, 2, 51], ⟨347, false, (111371/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [52, 67, 22, 3, 78, 50], ⟨357, false, (79571/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [53, 68, 23, 4, 53], ⟨137, false, (140599/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 69, 24, 5, 77, 73], ⟨157, true, (24253/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [53, 9, 77, 15, 95, 32, 93], ⟨26, true, (57587/500000)⟩⟩]
def state8 : List Endpoint := [⟨26, true, (57587/500000)⟩, ⟨157, true, (24253/200000)⟩, ⟨137, false, (140599/250000)⟩, ⟨357, false, (79571/200000)⟩, ⟨347, false, (111371/250000)⟩, ⟨126, true, (118521/500000)⟩, ⟨467, true, (167437/1000000)⟩, ⟨347, true, (221099/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,9, true⟩, [54, 10, 78, 16, 55, 72, 50], ⟨469, false, (169091/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 2, 27, 38, 97, 34, 95], ⟨27, true, (21699/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 3, 28, 39, 82, 75, 72], ⟨478, true, (125243/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [57, 4, 29, 40, 57], ⟨157, false, (386541/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [6, 12, 81, 82, 26, 90], ⟨236, true, (106951/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,4, false⟩, [7, 13, 82, 83, 66, 90, 45], ⟨246, false, (82409/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [8, 14, 83, 84, 87, 13], ⟨346, true, (37831/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 15, 84, 85, 86, 44], ⟨356, true, (8743/62500)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (8743/62500)⟩, ⟨346, true, (37831/250000)⟩, ⟨246, false, (82409/250000)⟩, ⟨236, true, (106951/1000000)⟩, ⟨157, false, (386541/1000000)⟩, ⟨478, true, (125243/1000000)⟩, ⟨27, true, (21699/125000)⟩, ⟨469, false, (169091/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨356, true, (8743/62500)⟩, ⟨346, true, (37831/250000)⟩, ⟨246, false, (82409/250000)⟩, ⟨236, true, (106951/1000000)⟩, ⟨157, false, (386541/1000000)⟩, ⟨478, true, (125243/1000000)⟩, ⟨27, true, (21699/125000)⟩, ⟨469, false, (169091/250000)⟩, ⟨26, true, (57587/500000)⟩, ⟨157, true, (24253/200000)⟩, ⟨137, false, (140599/250000)⟩, ⟨357, false, (79571/200000)⟩, ⟨347, false, (111371/250000)⟩, ⟨126, true, (118521/500000)⟩, ⟨467, true, (167437/1000000)⟩, ⟨167, true, (4197/25000)⟩, ⟨567, true, (106227/1000000)⟩, ⟨156, true, (407497/1000000)⟩, ⟨67, true, (166049/1000000)⟩, ⟨46, true, (104417/500000)⟩, ⟨16, true, (31151/250000)⟩, ⟨456, true, (32949/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (183881/500000)⟩, ⟨138, true, (375217/1000000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨38, true, (318969/1000000)⟩, ⟨357, true, (151943/1000000)⟩, ⟨246, true, (147509/1000000)⟩, ⟨256, true, (193243/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨25, false, (1384731543299/2008000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 27, 28, 30, 33, 37, 38, 45, 49, 50, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 104] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 15, 55, 56, 58, 49, 5], ⟨468, true, (129089/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [11, 16, 56, 57, 35, 5], ⟨156, false, (325267/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,6, false⟩, [33, 48, 7, 52, 31, 15, 63], ⟨267, true, (12369/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [10, 48, 51, 17, 29, 23, 67], ⟨17, true, (31069/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 19, 20, 13, 64, 63, 5], ⟨347, true, (27731/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 20, 21, 14, 56, 54, 4], ⟨478, true, (130099/1000000)⟩⟩, ⟨.polynomial 52, [75, 47], ⟨58, true, (397999/1000000)⟩⟩, ⟨.polynomial 53, [13, 72, 69], ⟨25, true, (44949/125000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (44949/125000)⟩, ⟨58, true, (397999/1000000)⟩, ⟨478, true, (130099/1000000)⟩, ⟨347, true, (27731/125000)⟩, ⟨17, true, (31069/250000)⟩, ⟨267, true, (12369/100000)⟩, ⟨156, false, (325267/500000)⟩, ⟨468, true, (129089/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [76, 27, 9], ⟨34, true, (226579/500000)⟩⟩, ⟨.polynomial 55, [77, 27, 64], ⟨37, true, (352049/1000000)⟩⟩, ⟨.polynomial 56, [76, 6, 60], ⟨14, true, (77569/250000)⟩⟩, ⟨.polynomial 57, [14, 40, 12], ⟨234, true, (50723/125000)⟩⟩, ⟨.polynomial 58, [15, 42, 12], ⟨235, true, (220041/500000)⟩⟩, ⟨.polynomial 59, [16, 10, 68], ⟨237, true, (323641/1000000)⟩⟩, ⟨.polynomial 60, [17, 75, 68], ⟨238, true, (292951/1000000)⟩⟩, ⟨.polynomial 0, [50, 10, 65], ⟨137, false, (561647/1000000)⟩⟩]
def state11 : List Endpoint := [⟨137, false, (561647/1000000)⟩, ⟨238, true, (292951/1000000)⟩, ⟨237, true, (323641/1000000)⟩, ⟨235, true, (220041/500000)⟩, ⟨234, true, (50723/125000)⟩, ⟨14, true, (77569/250000)⟩, ⟨37, true, (352049/1000000)⟩, ⟨34, true, (226579/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [72, 71, 31], ⟨137, true, (8847/25000)⟩⟩, ⟨.polynomial 62, [67, 11, 63], ⟨148, true, (316099/1000000)⟩⟩, ⟨.polynomial 2, [89, 11, 10, 45, 60], ⟨28, true, (17309/100000)⟩⟩, ⟨.polynomial 63, [43, 74, 5, 75, 3], ⟨236, true, (22897/200000)⟩⟩, ⟨.polynomial 64, [80, 45, 78, 77, 55], ⟨358, true, (31627/250000)⟩⟩, ⟨.polynomial 10, [80, 76, 16, 77, 5], ⟨346, true, (3033/20000)⟩⟩, ⟨.polynomial 11, [79, 77, 50, 78, 6], ⟨356, true, (70037/500000)⟩⟩, ⟨.polynomial 65, [14, 74, 90, 81, 46], ⟨48, true, (111259/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (111259/500000)⟩, ⟨356, true, (70037/500000)⟩, ⟨346, true, (3033/20000)⟩, ⟨358, true, (31627/250000)⟩, ⟨236, true, (22897/200000)⟩, ⟨28, true, (17309/100000)⟩, ⟨148, true, (316099/1000000)⟩, ⟨137, true, (8847/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [12, 6, 87, 82, 59], ⟨248, true, (101609/500000)⟩⟩, ⟨.polynomial 66, [17, 85, 92, 12, 67], ⟨245, true, (190753/1000000)⟩⟩, ⟨.polynomial 14, [95, 88, 91, 13, 70], ⟨357, true, (152941/1000000)⟩⟩, ⟨.polynomial 15, [97, 86, 16, 51, 64], ⟨13, true, (203823/1000000)⟩⟩, ⟨.polynomial 16, [0, 75, 92, 85, 60], ⟨15, true, (123937/1000000)⟩⟩, ⟨.polynomial 17, [53, 79, 92, 12, 64], ⟨127, true, (51089/200000)⟩⟩, ⟨.polynomial 18, [87, 80, 13, 83, 65], ⟨157, true, (123501/1000000)⟩⟩, ⟨.polynomial 19, [21, 81, 97, 14, 43], ⟨17, true, (14737/100000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (14737/100000)⟩, ⟨157, true, (123501/1000000)⟩, ⟨127, true, (51089/200000)⟩, ⟨15, true, (123937/1000000)⟩, ⟨13, true, (203823/1000000)⟩, ⟨357, true, (152941/1000000)⟩, ⟨245, true, (190753/1000000)⟩, ⟨248, true, (101609/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (14737/100000)⟩, ⟨157, true, (123501/1000000)⟩, ⟨127, true, (51089/200000)⟩, ⟨15, true, (123937/1000000)⟩, ⟨13, true, (203823/1000000)⟩, ⟨357, true, (152941/1000000)⟩, ⟨245, true, (190753/1000000)⟩, ⟨248, true, (101609/500000)⟩, ⟨48, true, (111259/500000)⟩, ⟨356, true, (70037/500000)⟩, ⟨346, true, (3033/20000)⟩, ⟨358, true, (31627/250000)⟩, ⟨236, true, (22897/200000)⟩, ⟨28, true, (17309/100000)⟩, ⟨148, true, (316099/1000000)⟩, ⟨137, true, (8847/25000)⟩, ⟨238, true, (292951/1000000)⟩, ⟨237, true, (323641/1000000)⟩, ⟨235, true, (220041/500000)⟩, ⟨234, true, (50723/125000)⟩, ⟨37, true, (352049/1000000)⟩, ⟨34, true, (226579/500000)⟩, ⟨25, true, (44949/125000)⟩, ⟨58, true, (397999/1000000)⟩, ⟨468, true, (129089/1000000)⟩, ⟨246, false, (82409/250000)⟩, ⟨26, true, (57587/500000)⟩, ⟨357, false, (79571/200000)⟩, ⟨126, true, (118521/500000)⟩, ⟨467, true, (167437/1000000)⟩, ⟨156, true, (407497/1000000)⟩, ⟨456, true, (32949/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨123, true, (183881/500000)⟩, ⟨138, true, (375217/1000000)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (268021/500000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 31, 34, 40, 43, 45, 46, 49, 53, 54, 56, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 20, [1, 70, 15, 22, 5, 69, 37], ⟨27, true, (34903/200000)⟩⟩, ⟨.polynomial 67, [34, 24, 35, 23, 17, 4, 46], ⟨128, true, (181177/500000)⟩⟩, ⟨.polynomial 68, [16, 22, 36, 67, 59, 2, 40], ⟨78, true, (182411/1000000)⟩⟩, ⟨.polynomial 24, [71, 63, 14, 29, 26, 15, 47], ⟨256, true, (45303/200000)⟩⟩, ⟨.polynomial 69, [63, 64, 54, 16, 61, 0, 29], ⟨358, true, (2621/20000)⟩⟩, ⟨.polynomial 25, [63, 65, 19, 17, 62, 33, 41], ⟨246, true, (35587/200000)⟩⟩, ⟨.polynomial 26, [27, 67, 65, 5, 72, 23, 51], ⟨247, true, (43923/250000)⟩⟩, ⟨.polynomial 27, [21, 24, 41, 0, 64, 9, 45], ⟨278, true, (219033/1000000)⟩⟩]
def state14 : List Endpoint := [⟨278, true, (219033/1000000)⟩, ⟨247, true, (43923/250000)⟩, ⟨246, true, (35587/200000)⟩, ⟨358, true, (2621/20000)⟩, ⟨256, true, (45303/200000)⟩, ⟨78, true, (182411/1000000)⟩, ⟨128, true, (181177/500000)⟩, ⟨27, true, (34903/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 28, [75, 0, 62, 21, 28, 68, 49], ⟨67, true, (20817/125000)⟩⟩, ⟨.polynomial 29, [64, 1, 63, 7, 24, 69, 50], ⟨167, true, (2093/10000)⟩⟩, ⟨.polynomial 70, [32, 25, 71, 14, 74, 43, 47], ⟨27, true, (205831/1000000)⟩⟩, ⟨.polynomial 71, [17, 26, 62, 44, 72, 69, 48], ⟨247, true, (189673/1000000)⟩⟩, ⟨.polynomial 72, [6, 27, 41, 45, 0, 67, 50], ⟨267, true, (162219/1000000)⟩⟩, ⟨.polynomial 73, [37, 46, 73, 71, 20, 68, 49], ⟨246, true, (47433/250000)⟩⟩, ⟨.polynomial 73, [38, 47, 74, 72, 21, 69, 39], ⟨138, true, (397151/1000000)⟩⟩, ⟨.polynomial 31, [85, 46, 83, 1, 37, 25, 57], ⟨46, true, (263567/1000000)⟩⟩]
def state15 : List Endpoint := [⟨46, true, (263567/1000000)⟩, ⟨138, true, (397151/1000000)⟩, ⟨246, true, (47433/250000)⟩, ⟨267, true, (162219/1000000)⟩, ⟨247, true, (189673/1000000)⟩, ⟨27, true, (205831/1000000)⟩, ⟨167, true, (2093/10000)⟩, ⟨67, true, (20817/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [30, 25, 1, 47, 73, 46, 54], ⟨568, true, (2398/15625)⟩⟩, ⟨.polynomial 74, [87, 68, 36, 81, 38, 78, 44], ⟨24, true, (222519/1000000)⟩⟩, ⟨.polynomial 75, [37, 19, 76, 79, 51, 69, 58], ⟨357, true, (84917/500000)⟩⟩, ⟨.polynomial 34, [33, 0, 4, 70, 76, 20, 57], ⟨578, true, (29123/250000)⟩⟩, ⟨.polynomial 35, [90, 3, 88, 80, 42, 73, 62], ⟨68, true, (149081/1000000)⟩⟩, ⟨.polynomial 36, [79, 81, 83, 74, 54, 45, 64], ⟨168, true, (122629/500000)⟩⟩, ⟨.polynomial 76, [54, 67, 40], ⟨25, false, (685413/1000000)⟩⟩, ⟨.polynomial 77, [55, 92, 56], ⟨13, true, (105881/500000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (105881/500000)⟩, ⟨25, false, (685413/1000000)⟩, ⟨168, true, (122629/500000)⟩, ⟨68, true, (149081/1000000)⟩, ⟨578, true, (29123/250000)⟩, ⟨357, true, (84917/500000)⟩, ⟨24, true, (222519/1000000)⟩, ⟨568, true, (2398/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨13, true, (105881/500000)⟩, ⟨25, false, (685413/1000000)⟩, ⟨168, true, (122629/500000)⟩, ⟨68, true, (149081/1000000)⟩, ⟨578, true, (29123/250000)⟩, ⟨357, true, (84917/500000)⟩, ⟨24, true, (222519/1000000)⟩, ⟨46, true, (263567/1000000)⟩, ⟨246, true, (47433/250000)⟩, ⟨267, true, (162219/1000000)⟩, ⟨247, true, (189673/1000000)⟩, ⟨27, true, (205831/1000000)⟩, ⟨167, true, (2093/10000)⟩, ⟨67, true, (20817/125000)⟩, ⟨358, true, (2621/20000)⟩, ⟨256, true, (45303/200000)⟩, ⟨78, true, (182411/1000000)⟩, ⟨17, true, (14737/100000)⟩, ⟨157, true, (123501/1000000)⟩, ⟨127, true, (51089/200000)⟩, ⟨48, true, (111259/500000)⟩, ⟨356, true, (70037/500000)⟩, ⟨346, true, (3033/20000)⟩, ⟨236, true, (22897/200000)⟩, ⟨148, true, (316099/1000000)⟩, ⟨58, true, (397999/1000000)⟩, ⟨467, true, (167437/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 19, 20, 21, 24, 25, 26, 32, 33, 34, 36, 38, 47, 53, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [11, 56, 54], ⟨25, true, (391831/1000000)⟩⟩, ⟨.polynomial 38, [60, 8, 23], ⟨34, true, (508217/1000000)⟩⟩, ⟨.polynomial 78, [40, 58, 7], ⟨37, false, (613661/1000000)⟩⟩, ⟨.polynomial 39, [62, 16, 50], ⟨37, true, (44067/125000)⟩⟩, ⟨.polynomial 41, [61, 21, 46], ⟨14, true, (33337/100000)⟩⟩, ⟨.polynomial 42, [28, 13, 27], ⟨234, true, (455867/1000000)⟩⟩, ⟨.polynomial 79, [29, 15, 53], ⟨237, true, (46213/125000)⟩⟩, ⟨.polynomial 80, [30, 60, 53], ⟨238, true, (60097/200000)⟩⟩]
def state17 : List Endpoint := [⟨238, true, (60097/200000)⟩, ⟨237, true, (46213/125000)⟩, ⟨234, true, (455867/1000000)⟩, ⟨14, true, (33337/100000)⟩, ⟨37, true, (44067/125000)⟩, ⟨37, false, (613661/1000000)⟩, ⟨34, true, (508217/1000000)⟩, ⟨25, true, (391831/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 81, [18, 27, 50], ⟨124, true, (269059/500000)⟩⟩, ⟨.polynomial 43, [63, 28, 27], ⟨125, true, (235973/500000)⟩⟩, ⟨.polynomial 44, [58, 57, 22], ⟨137, true, (3953/10000)⟩⟩, ⟨.polynomial 45, [59, 57, 13], ⟨138, true, (215629/500000)⟩⟩, ⟨.polynomial 82, [54, 38, 24], ⟨146, true, (469737/1000000)⟩⟩, ⟨.polynomial 46, [31, 17, 53], ⟨158, true, (332993/1000000)⟩⟩, ⟨.polynomial 48, [8], ⟨123, true, (455867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [16, 69, 71, 26, 15, 0, 45], ⟨137, false, (274027/500000)⟩⟩]
def state18 : List Endpoint := [⟨137, false, (274027/500000)⟩, ⟨123, true, (455867/1000000)⟩, ⟨158, true, (332993/1000000)⟩, ⟨146, true, (469737/1000000)⟩, ⟨138, true, (215629/500000)⟩, ⟨137, true, (3953/10000)⟩, ⟨125, true, (235973/500000)⟩, ⟨124, true, (269059/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [54, 21, 72, 12, 43, 51], ⟨237, false, (287719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 64, 30, 76, 42, 31, 21], ⟨568, true, (32621/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [55, 64, 21, 77, 76, 70, 61], ⟨456, true, (132689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,1, false⟩, [2, 66, 28, 42, 4, 3], ⟨136, false, (46261/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [54, 66, 73, 43, 26, 18, 40], ⟨46, true, (143227/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,5, true⟩, [55, 67, 74, 44, 20, 81, 46], ⟨56, true, (461151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,7, true⟩, [56, 68, 75, 45, 33, 18, 38], ⟨67, true, (225723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [57, 69, 76, 46, 13, 72, 9], ⟨156, true, (444877/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, true, (444877/1000000)⟩, ⟨67, true, (225723/1000000)⟩, ⟨56, true, (461151/1000000)⟩, ⟨46, true, (143227/500000)⟩, ⟨136, false, (46261/200000)⟩, ⟨456, true, (132689/1000000)⟩, ⟨568, true, (32621/200000)⟩, ⟨237, false, (287719/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [58, 70, 77, 47, 78, 29, 28], ⟨567, true, (58333/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 67, 44, 35, 10, 56], ⟨137, false, (136363/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [58, 44, 45, 80, 20, 78, 77], ⟨347, true, (118693/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [59, 45, 46, 81, 19, 41, 15], ⟨378, true, (2377/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 46, 47, 82, 36, 9, 15], ⟨467, true, (179147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [60, 71, 18, 2, 29, 24], ⟨17, true, (172819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [61, 72, 19, 3, 24, 63], ⟨247, false, (13593/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 73, 20, 4, 16, 22], ⟨127, true, (291061/1000000)⟩⟩]
def state20 : List Endpoint := [⟨127, true, (291061/1000000)⟩, ⟨247, false, (13593/40000)⟩, ⟨17, true, (172819/1000000)⟩, ⟨467, true, (179147/1000000)⟩, ⟨378, true, (2377/12500)⟩, ⟨347, true, (118693/500000)⟩, ⟨137, false, (136363/250000)⟩, ⟨567, true, (58333/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [63, 74, 21, 5, 63], ⟨347, false, (77639/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [64, 75, 22, 6, 85, 63], ⟨357, false, (332493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [65, 76, 23, 7, 65], ⟨147, false, (243809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [66, 77, 24, 8, 84, 80], ⟨157, true, (129337/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [66, 12, 84, 57, 98, 35, 97], ⟨26, true, (124707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [67, 13, 85, 58, 97, 37], ⟨36, true, (53739/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 2, 27, 43, 100, 37, 99], ⟨27, true, (227773/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 3, 28, 44, 89, 82, 63], ⟨478, true, (34057/250000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (34057/250000)⟩, ⟨27, true, (227773/1000000)⟩, ⟨36, true, (53739/500000)⟩, ⟨26, true, (124707/1000000)⟩, ⟨157, true, (129337/1000000)⟩, ⟨147, false, (243809/1000000)⟩, ⟨357, false, (332493/1000000)⟩, ⟨347, false, (77639/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨478, true, (34057/250000)⟩, ⟨27, true, (227773/1000000)⟩, ⟨36, true, (53739/500000)⟩, ⟨26, true, (124707/1000000)⟩, ⟨157, true, (129337/1000000)⟩, ⟨147, false, (243809/1000000)⟩, ⟨357, false, (332493/1000000)⟩, ⟨347, false, (77639/200000)⟩, ⟨127, true, (291061/1000000)⟩, ⟨247, false, (13593/40000)⟩, ⟨17, true, (172819/1000000)⟩, ⟨467, true, (179147/1000000)⟩, ⟨378, true, (2377/12500)⟩, ⟨347, true, (118693/500000)⟩, ⟨137, false, (136363/250000)⟩, ⟨567, true, (58333/500000)⟩, ⟨67, true, (225723/1000000)⟩, ⟨56, true, (461151/1000000)⟩, ⟨46, true, (143227/500000)⟩, ⟨136, false, (46261/200000)⟩, ⟨456, true, (132689/1000000)⟩, ⟨568, true, (32621/200000)⟩, ⟨123, true, (455867/1000000)⟩, ⟨138, true, (215629/500000)⟩, ⟨137, true, (3953/10000)⟩, ⟨125, true, (235973/500000)⟩, ⟨124, true, (269059/500000)⟩, ⟨237, true, (46213/125000)⟩, ⟨14, true, (33337/100000)⟩, ⟨13, true, (105881/500000)⟩, ⟨168, true, (122629/500000)⟩, ⟨357, true, (84917/500000)⟩, ⟨246, true, (47433/250000)⟩, ⟨267, true, (162219/1000000)⟩, ⟨247, true, (189673/1000000)⟩, ⟨167, true, (2093/10000)⟩, ⟨256, true, (45303/200000)⟩, ⟨148, true, (316099/1000000)⟩, ⟨58, true, (397999/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (420806139/504008000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 28, 29, 30, 31, 33, 35, 40, 42, 45, 48, 49, 50, 52, 55, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [42, 4, 24, 31, 42], ⟨157, false, (311361/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [15, 36, 57, 58, 51, 29, 67], ⟨46, false, (95503/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [16, 37, 58, 59, 24, 29], ⟨236, true, (3519/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,4, false⟩, [17, 38, 59, 60, 50, 29, 37], ⟨246, false, (77711/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,5, false⟩, [18, 39, 60, 61, 50, 29, 67], ⟨256, false, (79979/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [19, 40, 61, 62, 65, 18], ⟨346, true, (79401/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [20, 41, 62, 63, 64, 37], ⟨356, true, (36821/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [21, 42, 63, 64, 30, 19], ⟨368, true, (3311/31250)⟩⟩]
def state22 : List Endpoint := [⟨368, true, (3311/31250)⟩, ⟨356, true, (36821/250000)⟩, ⟨346, true, (79401/500000)⟩, ⟨256, false, (79979/200000)⟩, ⟨246, false, (77711/250000)⟩, ⟨236, true, (3519/25000)⟩, ⟨46, false, (95503/200000)⟩, ⟨157, false, (311361/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [22, 43, 64, 65, 51, 13], ⟨146, false, (309589/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [23, 44, 65, 66, 68, 46, 9], ⟨468, true, (17301/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [24, 45, 66, 67, 52, 9], ⟨156, false, (78837/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [2, 46, 22, 64, 54, 30], ⟨137, false, (525991/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 47, 23, 65, 71, 35, 4], ⟨378, true, (192813/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 48, 28, 17, 67, 50, 3], ⟨478, true, (7179/50000)⟩⟩, ⟨.polynomial 53, [15, 79, 77], ⟨25, true, (413773/1000000)⟩⟩, ⟨.polynomial 54, [17, 33, 9], ⟨34, true, (276367/500000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (276367/500000)⟩, ⟨25, true, (413773/1000000)⟩, ⟨478, true, (7179/50000)⟩, ⟨378, true, (192813/1000000)⟩, ⟨137, false, (525991/1000000)⟩, ⟨156, false, (78837/125000)⟩, ⟨468, true, (17301/125000)⟩, ⟨146, false, (309589/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 83, [18, 33, 9], ⟨35, true, (715913/1000000)⟩⟩, ⟨.polynomial 55, [19, 33, 73], ⟨37, true, (426201/1000000)⟩⟩, ⟨.polynomial 56, [84, 28, 71], ⟨14, true, (358819/1000000)⟩⟩, ⟨.polynomial 57, [16, 51, 13], ⟨234, true, (244647/500000)⟩⟩, ⟨.polynomial 58, [17, 56, 13], ⟨235, true, (514559/1000000)⟩⟩, ⟨.polynomial 59, [18, 54, 77], ⟨237, true, (395979/1000000)⟩⟩, ⟨.polynomial 60, [19, 84, 14], ⟨238, true, (5308/15625)⟩⟩, ⟨.polynomial 84, [57, 31, 76], ⟨124, true, (286867/500000)⟩⟩]
def state24 : List Endpoint := [⟨124, true, (286867/500000)⟩, ⟨238, true, (5308/15625)⟩, ⟨237, true, (395979/1000000)⟩, ⟨235, true, (514559/1000000)⟩, ⟨234, true, (244647/500000)⟩, ⟨14, true, (358819/1000000)⟩, ⟨37, true, (426201/1000000)⟩, ⟨35, true, (715913/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 0, [37, 48, 77], ⟨134, true, (362843/500000)⟩⟩, ⟨.polynomial 85, [56, 49, 29], ⟨135, true, (694471/1000000)⟩⟩, ⟨.polynomial 61, [14, 83, 82], ⟨167, false, (339991/1000000)⟩⟩, ⟨.polynomial 86, [84, 19, 57], ⟨138, true, (44421/100000)⟩⟩, ⟨.polynomial 87, [81, 39, 63], ⟨146, true, (481447/1000000)⟩⟩, ⟨.polynomial 62, [82, 15, 80], ⟨148, true, (16479/50000)⟩⟩, ⟨.polynomial 88, [34, 45, 65], ⟨156, true, (455303/1000000)⟩⟩, ⟨.polynomial 89, [60, 87, 13, 88, 19], ⟨36, true, (112797/1000000)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (112797/1000000)⟩, ⟨156, true, (455303/1000000)⟩, ⟨148, true, (16479/50000)⟩, ⟨146, true, (481447/1000000)⟩, ⟨138, true, (44421/100000)⟩, ⟨167, false, (339991/1000000)⟩, ⟨135, true, (694471/1000000)⟩, ⟨134, true, (362843/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨36, true, (112797/1000000)⟩, ⟨156, true, (455303/1000000)⟩, ⟨148, true, (16479/50000)⟩, ⟨146, true, (481447/1000000)⟩, ⟨138, true, (44421/100000)⟩, ⟨167, false, (339991/1000000)⟩, ⟨135, true, (694471/1000000)⟩, ⟨134, true, (362843/500000)⟩, ⟨124, true, (286867/500000)⟩, ⟨238, true, (5308/15625)⟩, ⟨237, true, (395979/1000000)⟩, ⟨235, true, (514559/1000000)⟩, ⟨234, true, (244647/500000)⟩, ⟨14, true, (358819/1000000)⟩, ⟨37, true, (426201/1000000)⟩, ⟨35, true, (715913/1000000)⟩, ⟨34, true, (276367/500000)⟩, ⟨25, true, (413773/1000000)⟩, ⟨478, true, (7179/50000)⟩, ⟨378, true, (192813/1000000)⟩, ⟨137, false, (525991/1000000)⟩, ⟨468, true, (17301/125000)⟩, ⟨256, false, (79979/200000)⟩, ⟨246, false, (77711/250000)⟩, ⟨46, false, (95503/200000)⟩, ⟨26, true, (124707/1000000)⟩, ⟨357, false, (332493/1000000)⟩, ⟨347, false, (77639/200000)⟩, ⟨247, false, (13593/40000)⟩, ⟨467, true, (179147/1000000)⟩, ⟨347, true, (118693/500000)⟩, ⟨567, true, (58333/500000)⟩, ⟨56, true, (461151/1000000)⟩, ⟨456, true, (132689/1000000)⟩, ⟨568, true, (32621/200000)⟩, ⟨123, true, (455867/1000000)⟩, ⟨137, true, (3953/10000)⟩, ⟨58, true, (397999/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨139, false, (84550049059677/125500000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (27630781/50200000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 27, 28, 30, 35, 38, 39, 41, 43, 45, 47, 49, 52, 53, 54, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 63, [35, 52, 10, 53, 20], ⟨236, true, (75307/500000)⟩⟩, ⟨.polynomial 10, [8, 53, 31, 54, 21], ⟨346, true, (170279/1000000)⟩⟩, ⟨.polynomial 13, [14, 4, 10, 56, 44], ⟨248, true, (12243/50000)⟩⟩, ⟨.polynomial 66, [20, 58, 64, 14, 50], ⟨245, true, (44419/200000)⟩⟩, ⟨.polynomial 15, [66, 11, 17, 39, 47], ⟨13, true, (263621/1000000)⟩⟩, ⟨.polynomial 16, [0, 53, 63, 11, 44], ⟨15, true, (132257/1000000)⟩⟩, ⟨.polynomial 90, [41, 9, 14, 59, 48], ⟨126, true, (311277/1000000)⟩⟩, ⟨.polynomial 17, [42, 56, 15, 43, 49], ⟨127, true, (76781/250000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (76781/250000)⟩, ⟨126, true, (311277/1000000)⟩, ⟨15, true, (132257/1000000)⟩, ⟨13, true, (263621/1000000)⟩, ⟨245, true, (44419/200000)⟩, ⟨248, true, (12243/50000)⟩, ⟨346, true, (170279/1000000)⟩, ⟨236, true, (75307/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 91, [33, 42, 40, 64, 30], ⟨68, true, (158109/1000000)⟩⟩, ⟨.polynomial 92, [8, 30, 65, 7, 32], ⟨368, true, (14751/125000)⟩⟩, ⟨.polynomial 93, [63, 39, 62, 13, 15], ⟨346, true, (22587/125000)⟩⟩, ⟨.polynomial 94, [64, 42, 63, 12, 16], ⟨356, true, (78227/500000)⟩⟩, ⟨.polynomial 95, [26, 69, 71, 22, 38], ⟨27, true, (229967/1000000)⟩⟩, ⟨.polynomial 96, [27, 31, 73, 32, 40], ⟨78, true, (203829/1000000)⟩⟩, ⟨.polynomial 97, [24, 65, 71, 44, 42], ⟨357, true, (173333/1000000)⟩⟩, ⟨.polynomial 98, [0, 64, 51, 66, 42], ⟨157, true, (136227/1000000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (136227/1000000)⟩, ⟨357, true, (173333/1000000)⟩, ⟨78, true, (203829/1000000)⟩, ⟨27, true, (229967/1000000)⟩, ⟨356, true, (78227/500000)⟩, ⟨346, true, (22587/125000)⟩, ⟨368, true, (14751/125000)⟩, ⟨68, true, (158109/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 67, [51, 53, 20, 33, 25, 10, 63], ⟨128, true, (233981/500000)⟩⟩, ⟨.polynomial 22, [19, 32, 21, 78, 71, 11, 59], ⟨58, true, (424629/1000000)⟩⟩, ⟨.polynomial 99, [73, 9, 68, 18, 72, 50, 42], ⟨358, true, (76337/500000)⟩⟩, ⟨.polynomial 100, [18, 5, 9, 6, 75, 33, 63], ⟨67, true, (234553/1000000)⟩⟩, ⟨.polynomial 24, [35, 76, 1, 45, 2, 19, 66], ⟨256, true, (271749/1000000)⟩⟩, ⟨.polynomial 69, [76, 77, 71, 20, 75, 0, 44], ⟨358, true, (40829/250000)⟩⟩, ⟨.polynomial 25, [29, 78, 24, 21, 76, 15, 45], ⟨138, true, (29371/62500)⟩⟩, ⟨.polynomial 25, [30, 79, 25, 22, 77, 16, 63], ⟨246, true, (42341/200000)⟩⟩]
def state28 : List Endpoint := [⟨246, true, (42341/200000)⟩, ⟨138, true, (29371/62500)⟩, ⟨358, true, (40829/250000)⟩, ⟨256, true, (271749/1000000)⟩, ⟨67, true, (234553/1000000)⟩, ⟨358, true, (76337/500000)⟩, ⟨58, true, (424629/1000000)⟩, ⟨128, true, (233981/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨246, true, (42341/200000)⟩, ⟨138, true, (29371/62500)⟩, ⟨358, true, (40829/250000)⟩, ⟨67, true, (234553/1000000)⟩, ⟨128, true, (233981/500000)⟩, ⟨157, true, (136227/1000000)⟩, ⟨27, true, (229967/1000000)⟩, ⟨356, true, (78227/500000)⟩, ⟨346, true, (22587/125000)⟩, ⟨368, true, (14751/125000)⟩, ⟨127, true, (76781/250000)⟩, ⟨13, true, (263621/1000000)⟩, ⟨245, true, (44419/200000)⟩, ⟨248, true, (12243/50000)⟩, ⟨236, true, (75307/500000)⟩, ⟨36, true, (112797/1000000)⟩, ⟨156, true, (455303/1000000)⟩, ⟨148, true, (16479/50000)⟩, ⟨134, true, (362843/500000)⟩, ⟨237, true, (395979/1000000)⟩, ⟨234, true, (244647/500000)⟩, ⟨35, true, (715913/1000000)⟩, ⟨34, true, (276367/500000)⟩, ⟨25, true, (413773/1000000)⟩, ⟨468, true, (17301/125000)⟩, ⟨246, false, (77711/250000)⟩, ⟨46, false, (95503/200000)⟩, ⟨467, true, (179147/1000000)⟩, ⟨456, true, (132689/1000000)⟩, ⟨123, true, (455867/1000000)⟩, ⟨137, true, (3953/10000)⟩, ⟨23, false, (249/1000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨457, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 4, 7, 8, 11, 12, 13, 14, 16, 19, 20, 21, 23, 24, 25, 26, 31, 34, 36, 39, 40, 41, 45, 47, 48, 53, 57, 59, 60, 62, 64, 65, 66, 67, 68, 69, 71, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [22, 45, 43, 6, 47, 19, 38], ⟨247, true, (217097/1000000)⟩⟩, ⟨.polynomial 27, [18, 20, 2, 0, 43, 11, 35], ⟨278, true, (297881/1000000)⟩⟩, ⟨.polynomial 29, [43, 0, 42, 6, 32, 46, 38], ⟨167, true, (32481/125000)⟩⟩, ⟨.polynomial 70, [26, 33, 48, 14, 49, 32, 36], ⟨27, true, (262953/1000000)⟩⟩, ⟨.polynomial 71, [16, 34, 43, 33, 49, 22, 37], ⟨247, true, (225533/1000000)⟩⟩, ⟨.polynomial 72, [5, 35, 32, 34, 0, 46, 39], ⟨267, true, (26573/125000)⟩⟩, ⟨.polynomial 73, [30, 35, 50, 24, 19, 47, 38], ⟨246, true, (44451/200000)⟩⟩, ⟨.polynomial 73, [31, 36, 51, 25, 20, 48, 32], ⟨138, true, (246677/500000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (246677/500000)⟩, ⟨246, true, (44451/200000)⟩, ⟨267, true, (26573/125000)⟩, ⟨247, true, (225533/1000000)⟩, ⟨27, true, (262953/1000000)⟩, ⟨167, true, (32481/125000)⟩, ⟨278, true, (297881/1000000)⟩, ⟨247, true, (217097/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [57, 36, 29, 1, 31, 16, 34], ⟨235, true, (32227/62500)⟩⟩, ⟨.polynomial 33, [26, 16, 1, 37, 51, 25, 43], ⟨568, true, (90913/500000)⟩⟩, ⟨.polynomial 75, [30, 15, 28, 55, 39, 49, 45], ⟨357, true, (40283/200000)⟩⟩, ⟨.polynomial 35, [60, 1, 32, 55, 34, 20, 48], ⟨68, true, (43931/250000)⟩⟩, ⟨.polynomial 76, [43, 50, 3], ⟨25, false, (609863/1000000)⟩⟩, ⟨.polynomial 76, [44, 36, 51], ⟨235, false, (355861/500000)⟩⟩, ⟨.polynomial 77, [45, 62, 43], ⟨13, true, (299867/1000000)⟩⟩, ⟨.polynomial 39, [30, 18, 55], ⟨37, true, (8807/20000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (8807/20000)⟩, ⟨13, true, (299867/1000000)⟩, ⟨235, false, (355861/500000)⟩, ⟨25, false, (609863/1000000)⟩, ⟨68, true, (43931/250000)⟩, ⟨357, true, (40283/200000)⟩, ⟨568, true, (90913/500000)⟩, ⟨235, true, (32227/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨37, true, (8807/20000)⟩, ⟨13, true, (299867/1000000)⟩, ⟨235, false, (355861/500000)⟩, ⟨25, false, (609863/1000000)⟩, ⟨68, true, (43931/250000)⟩, ⟨357, true, (40283/200000)⟩, ⟨246, true, (44451/200000)⟩, ⟨267, true, (26573/125000)⟩, ⟨27, true, (262953/1000000)⟩, ⟨167, true, (32481/125000)⟩, ⟨358, true, (40829/250000)⟩, ⟨346, true, (22587/125000)⟩, ⟨368, true, (14751/125000)⟩, ⟨236, true, (75307/500000)⟩, ⟨36, true, (112797/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨135, false, (220/251)⟩, ⟨238, false, (104308911/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 9, 10, 12, 13, 18, 24, 25, 30, 31, 47, 49, 52, 54, 56, 57, 60, 61, 62] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [14, 4, 12], ⟨38, true, (406529/1000000)⟩⟩, ⟨.polynomial 42, [14, 7, 12], ⟨234, true, (110713/200000)⟩⟩, ⟨.polynomial 79, [15, 9, 21], ⟨237, true, (228099/500000)⟩⟩, ⟨.polynomial 80, [16, 24, 15], ⟨238, true, (180811/500000)⟩⟩, ⟨.polynomial 48, [2], ⟨123, true, (110713/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [8, 27, 28, 13, 6, 0, 21], ⟨137, false, (479033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [9, 28, 29, 14, 5, 2, 16], ⟨378, true, (57661/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [25, 12, 30, 7, 22, 9], ⟨237, false, (264937/500000)⟩⟩]
def state31 : List Endpoint := [⟨237, false, (264937/500000)⟩, ⟨378, true, (57661/250000)⟩, ⟨137, false, (479033/1000000)⟩, ⟨123, true, (110713/200000)⟩, ⟨238, true, (180811/500000)⟩, ⟨237, true, (228099/500000)⟩, ⟨234, true, (110713/200000)⟩, ⟨38, true, (406529/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 3,8, false⟩, [0, 27, 15, 21, 4, 1], ⟨368, true, (32257/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 2,3, true⟩, [26, 0, 30, 22, 26], ⟨236, false, (96773/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [4, 19, 29, 30, 5, 7], ⟨236, true, (49009/250000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (49009/250000)⟩, ⟨236, false, (96773/500000)⟩, ⟨368, true, (32257/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  exact false_of_endpoints (index := areaIndex (2,3,6))
    (l := 0) (u := 1) (low := (49009/250000)) (high := (96773/500000))
    hstate32 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRppmmmppmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppmpp
