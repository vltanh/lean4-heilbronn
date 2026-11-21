module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmppp

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppm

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9754298391/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1581200869/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((30239085641/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-17821887/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-76944146963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((113060904273/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨459, false, (233340848779/500000000000)⟩, ⟨358, false, (5838730077/11000000000)⟩, ⟨349, false, (165160356611/200000000000)⟩, ⟨128, false, (839139729989/1000000000000)⟩, ⟨259, false, (375899/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨123, false, (329399166003/500000000000)⟩, ⟨235, false, (375899/500000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (6240625790217/11000000000000)⟩, ⟨13, false, (329395718217/500000000000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (19208490207/200000000000)⟩, ⟨145, true, (15512543021/125000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13676429729/31250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (707961181/2500000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (233340848779/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((233340848779/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (5838730077/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((5838730077/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (165160356611/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((165160356611/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (839139729989/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((839139729989/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (375899/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((375899/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876437/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876437/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109522668129/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109522668129/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (375899/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((375899/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (329399166003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((329399166003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (375899/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((375899/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (329395718217/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((329395718217/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376297/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376297/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (6240625790217/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((6240625790217/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (329395718217/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((329395718217/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875361/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875361/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5971069961171/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5971069961171/11000000000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (19208490207/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-19208490207/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (15512543021/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-15512543021/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (87507908883/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-87507908883/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (13676429729/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-13676429729/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (707961181/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-707961181/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 66, 61], ⟨357, false, (503361/1000000)⟩⟩, ⟨.polynomial 1, [52, 47, 33], ⟨245, true, (141021/500000)⟩⟩, ⟨.polynomial 2, [8, 53, 45], ⟨146, false, (345091/500000)⟩⟩, ⟨.polynomial 3, [8, 54, 42], ⟨469, false, (690437/1000000)⟩⟩, ⟨.polynomial 4, [77, 46, 75, 52, 10], ⟨29, true, (25819/250000)⟩⟩, ⟨.polynomial 5, [61, 54, 58, 57, 8], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [58, 52, 57, 53, 13], ⟨126, true, (131707/1000000)⟩⟩, ⟨.polynomial 7, [58, 51, 55, 53, 14], ⟨269, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (131143/1000000)⟩, ⟨126, true, (131707/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (25819/250000)⟩, ⟨469, false, (690437/1000000)⟩, ⟨146, false, (345091/500000)⟩, ⟨245, true, (141021/500000)⟩, ⟨357, false, (503361/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 43, 75, 44, 23], ⟨356, true, (19967/125000)⟩⟩, ⟨.polynomial 9, [61, 40, 58, 42, 16], ⟨148, true, (22053/200000)⟩⟩, ⟨.polynomial 10, [59, 40, 58, 41, 17], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [82, 39, 70, 63, 23], ⟨129, true, (97251/1000000)⟩⟩, ⟨.polynomial 12, [80, 37, 71, 48, 23], ⟨139, true, (3161/31250)⟩⟩, ⟨.polynomial 13, [79, 58, 74, 67, 12], ⟨27, true, (51547/500000)⟩⟩, ⟨.polynomial 14, [79, 45, 74, 51, 15], ⟨48, true, (48883/500000)⟩⟩, ⟨.polynomial 15, [63, 40, 3, 45, 19], ⟨149, true, (2447/25000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (2447/25000)⟩, ⟨48, true, (48883/500000)⟩, ⟨27, true, (51547/500000)⟩, ⟨139, true, (3161/31250)⟩, ⟨129, true, (97251/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (22053/200000)⟩, ⟨356, true, (19967/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [51, 64, 37, 10, 3, 67, 22], ⟨369, true, (19169/200000)⟩⟩, ⟨.polynomial 17, [85, 63, 52, 89, 84, 64, 27], ⟨16, true, (104057/1000000)⟩⟩, ⟨.polynomial 18, [45, 89, 75, 70, 3, 11, 21], ⟨46, true, (51283/500000)⟩⟩, ⟨.polynomial 19, [17, 54, 65, 57, 70, 55, 28], ⟨456, true, (163361/1000000)⟩⟩, ⟨.polynomial 20, [71, 54, 61, 58, 70, 55, 29], ⟨467, true, (57147/500000)⟩⟩, ⟨.polynomial 21, [62, 5, 41, 73, 13, 50, 18], ⟨279, true, (62187/500000)⟩⟩, ⟨.polynomial 22, [74, 42, 6, 63, 10, 1, 27], ⟨167, true, (96709/1000000)⟩⟩, ⟨.polynomial 23, [75, 43, 52, 15, 73, 44, 19], ⟨127, true, (5949/40000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (5949/40000)⟩, ⟨167, true, (96709/1000000)⟩, ⟨279, true, (62187/500000)⟩, ⟨467, true, (57147/500000)⟩, ⟨456, true, (163361/1000000)⟩, ⟨46, true, (51283/500000)⟩, ⟨16, true, (104057/1000000)⟩, ⟨369, true, (19169/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 85, 69], ⟨25, true, (144547/500000)⟩⟩, ⟨.polynomial 25, [92, 7, 60], ⟨13, true, (290057/1000000)⟩⟩, ⟨.polynomial 26, [81, 72, 17], ⟨235, true, (43217/125000)⟩⟩, ⟨.polynomial 27, [78, 73, 7], ⟨245, true, (349361/1000000)⟩⟩, ⟨.polynomial 28, [79, 69, 7], ⟨247, true, (150147/500000)⟩⟩, ⟨.polynomial 29, [74, 5, 55], ⟨125, true, (13389/40000)⟩⟩, ⟨.polynomial 30, [75, 8, 52], ⟨259, true, (155187/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [50, 82, 12, 101, 49, 44], ⟨56, false, (597/1000)⟩⟩]
def state3 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨259, true, (155187/500000)⟩, ⟨125, true, (13389/40000)⟩, ⟨247, true, (150147/500000)⟩, ⟨245, true, (349361/1000000)⟩, ⟨235, true, (43217/125000)⟩, ⟨13, true, (290057/1000000)⟩, ⟨25, true, (144547/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 83, 13, 102, 97, 85, 69], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 78, 94, 19, 102, 6], ⟨357, true, (70069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 79, 95, 20, 19, 83, 65], ⟨478, true, (46821/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 75, 92, 105, 99, 7, 66], ⟨456, true, (168787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [53, 76, 93, 106, 99, 7, 1], ⟨467, true, (8039/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 3, 98, 103, 96, 24, 62], ⟨179, true, (46933/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 73, 20, 105, 23, 75, 28], ⟨468, true, (9611/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 22, 31, 94, 110, 13, 98], ⟨16, true, (63687/500000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (63687/500000)⟩, ⟨468, true, (9611/100000)⟩, ⟨179, true, (46933/500000)⟩, ⟨467, true, (8039/62500)⟩, ⟨456, true, (168787/1000000)⟩, ⟨478, true, (46821/500000)⟩, ⟨357, true, (70069/500000)⟩, ⟨368, true, (118069/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (63687/500000)⟩, ⟨468, true, (9611/100000)⟩, ⟨179, true, (46933/500000)⟩, ⟨467, true, (8039/62500)⟩, ⟨456, true, (168787/1000000)⟩, ⟨357, true, (70069/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨259, true, (155187/500000)⟩, ⟨125, true, (13389/40000)⟩, ⟨247, true, (150147/500000)⟩, ⟨25, true, (144547/500000)⟩, ⟨127, true, (5949/40000)⟩, ⟨167, true, (96709/1000000)⟩, ⟨149, true, (2447/25000)⟩, ⟨129, true, (97251/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (19967/125000)⟩, ⟨29, true, (25819/250000)⟩, ⟨459, false, (233340848779/500000000000)⟩, ⟨358, false, (5838730077/11000000000)⟩, ⟨349, false, (165160356611/200000000000)⟩, ⟨128, false, (839139729989/1000000000000)⟩, ⟨259, false, (375899/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨123, false, (329399166003/500000000000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨38, false, (6240625790217/11000000000000)⟩, ⟨13, false, (329395718217/500000000000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15512543021/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13676429729/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 15, 16, 17, 24, 28, 29, 31, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 69, 70, 71, 73, 75, 76, 77, 78, 80, 81, 85, 86, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 106, 107, 109, 110, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [26, 4, 53, 56, 57, 9], ⟨126, true, (69327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [27, 5, 54, 57, 55, 9], ⟨269, true, (33843/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [28, 6, 55, 58, 27, 47], ⟨146, false, (623267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [29, 7, 56, 59, 27, 46], ⟨469, false, (313823/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,9, true⟩, [30, 8, 57, 60, 27, 23], ⟨569, false, (15301/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [30, 47, 17, 15, 59, 19], ⟨479, true, (107209/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 19, 9, 48, 49, 46, 44], ⟨579, true, (120753/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 44, 1, 10, 64, 6, 22], ⟨127, true, (38549/200000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (38549/200000)⟩, ⟨579, true, (120753/1000000)⟩, ⟨479, true, (107209/1000000)⟩, ⟨569, false, (15301/25000)⟩, ⟨469, false, (313823/500000)⟩, ⟨146, false, (623267/1000000)⟩, ⟨269, true, (33843/250000)⟩, ⟨126, true, (69327/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [4, 45, 2, 11, 62, 6], ⟨279, true, (62977/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [4, 46, 2, 48, 20, 79, 27], ⟨27, true, (62179/500000)⟩⟩, ⟨.polynomial 31, [79, 41], ⟨58, true, (194451/500000)⟩⟩, ⟨.polynomial 32, [62, 24], ⟨124, true, (696559/1000000)⟩⟩, ⟨.polynomial 33, [80, 12, 58], ⟨13, true, (156687/500000)⟩⟩, ⟨.polynomial 34, [81, 74, 19], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 1, [70, 67, 18], ⟨245, true, (354787/1000000)⟩⟩, ⟨.polynomial 35, [40, 7, 57], ⟨247, false, (590437/1000000)⟩⟩]
def state6 : List Endpoint := [⟨247, false, (590437/1000000)⟩, ⟨245, true, (354787/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨13, true, (156687/500000)⟩, ⟨124, true, (696559/1000000)⟩, ⟨58, true, (194451/500000)⟩, ⟨27, true, (62179/500000)⟩, ⟨279, true, (62977/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [72, 67, 19], ⟨247, true, (4916/15625)⟩⟩, ⟨.polynomial 37, [69, 9, 58], ⟨125, true, (75749/200000)⟩⟩, ⟨.polynomial 38, [70, 9, 11], ⟨259, true, (339707/1000000)⟩⟩, ⟨.polynomial 39, [58, 12, 56], ⟨569, true, (306753/1000000)⟩⟩, ⟨.polynomial 6, [8, 73, 76, 2, 46], ⟨126, true, (36233/250000)⟩⟩, ⟨.polynomial 7, [77, 2, 75, 74, 47], ⟨269, true, (5573/40000)⟩⟩, ⟨.polynomial 9, [10, 66, 77, 67, 48], ⟨148, true, (11061/100000)⟩⟩, ⟨.polynomial 11, [94, 37, 86, 11, 53], ⟨129, true, (9817/100000)⟩⟩]
def state7 : List Endpoint := [⟨129, true, (9817/100000)⟩, ⟨148, true, (11061/100000)⟩, ⟨269, true, (5573/40000)⟩, ⟨126, true, (36233/250000)⟩, ⟨569, true, (306753/1000000)⟩, ⟨259, true, (339707/1000000)⟩, ⟨125, true, (75749/200000)⟩, ⟨247, true, (4916/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [11, 64, 87, 71, 53], ⟨139, true, (26501/250000)⟩⟩, ⟨.polynomial 14, [11, 69, 14, 73, 45], ⟨48, true, (60707/500000)⟩⟩, ⟨.polynomial 15, [80, 66, 2, 69, 49], ⟨149, true, (48997/500000)⟩⟩, ⟨.polynomial 18, [28, 98, 88, 15, 1, 6, 49], ⟨46, true, (108819/1000000)⟩⟩, ⟨.polynomial 19, [13, 74, 81, 77, 84, 75, 56], ⟨456, true, (17363/100000)⟩⟩, ⟨.polynomial 40, [17, 35, 6, 89, 84, 75, 51], ⟨346, true, (120573/1000000)⟩⟩, ⟨.polynomial 41, [3, 90, 6, 0, 84, 76, 55], ⟨369, true, (97573/1000000)⟩⟩, ⟨.polynomial 21, [82, 4, 68, 19, 9, 73, 28], ⟨279, true, (139347/1000000)⟩⟩]
def state8 : List Endpoint := [⟨279, true, (139347/1000000)⟩, ⟨369, true, (97573/1000000)⟩, ⟨346, true, (120573/1000000)⟩, ⟨456, true, (17363/100000)⟩, ⟨46, true, (108819/1000000)⟩, ⟨149, true, (48997/500000)⟩, ⟨48, true, (60707/500000)⟩, ⟨139, true, (26501/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [17, 34, 75, 24, 13, 74, 56], ⟨157, true, (2953/31250)⟩⟩, ⟨.polynomial 22, [21, 70, 6, 84, 9, 36, 57], ⟨167, true, (49359/500000)⟩⟩, ⟨.polynomial 27, [90, 87, 5], ⟨245, true, (35963/100000)⟩⟩, ⟨.polynomial 29, [87, 27, 2], ⟨125, true, (380241/1000000)⟩⟩, ⟨.polynomial 43, [95, 20], ⟨234, true, (117971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 93, 9, 107, 23, 95, 85], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 90, 102, 28, 12, 93, 82], ⟨478, true, (96829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 89, 100, 109, 105, 22, 0], ⟨467, true, (1053/8000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (1053/8000)⟩, ⟨478, true, (96829/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (117971/1000000)⟩, ⟨125, true, (380241/1000000)⟩, ⟨245, true, (35963/100000)⟩, ⟨167, true, (49359/500000)⟩, ⟨157, true, (2953/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨467, true, (1053/8000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (117971/1000000)⟩, ⟨125, true, (380241/1000000)⟩, ⟨245, true, (35963/100000)⟩, ⟨167, true, (49359/500000)⟩, ⟨157, true, (2953/31250)⟩, ⟨279, true, (139347/1000000)⟩, ⟨369, true, (97573/1000000)⟩, ⟨456, true, (17363/100000)⟩, ⟨149, true, (48997/500000)⟩, ⟨48, true, (60707/500000)⟩, ⟨139, true, (26501/250000)⟩, ⟨129, true, (9817/100000)⟩, ⟨148, true, (11061/100000)⟩, ⟨269, true, (5573/40000)⟩, ⟨569, true, (306753/1000000)⟩, ⟨247, true, (4916/15625)⟩, ⟨13, true, (156687/500000)⟩, ⟨124, true, (696559/1000000)⟩, ⟨58, true, (194451/500000)⟩, ⟨127, true, (38549/200000)⟩, ⟨469, false, (313823/500000)⟩, ⟨146, false, (623267/1000000)⟩, ⟨16, true, (63687/500000)⟩, ⟨357, true, (70069/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (19967/125000)⟩, ⟨358, false, (5838730077/11000000000)⟩, ⟨349, false, (165160356611/200000000000)⟩, ⟨128, false, (839139729989/1000000000000)⟩, ⟨259, false, (375899/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨123, false, (329399166003/500000000000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨13, false, (329395718217/500000000000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15512543021/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13676429729/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 20, 23, 27, 28, 29, 32, 36, 37, 40, 45, 47, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [41, 28, 68, 71, 66, 12, 46], ⟨169, true, (12143/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 26, 68, 71, 67, 13, 47], ⟨179, true, (94381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [42, 53, 26, 73, 13, 55, 16], ⟨468, true, (99497/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [29, 48, 68, 70, 14, 52, 0], ⟨478, true, (49219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [40, 12, 19, 67, 77, 22, 70], ⟨16, true, (1673/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [40, 14, 63, 65, 24, 8], ⟨126, true, (145133/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [40, 53, 27, 23, 65, 16], ⟨479, true, (108851/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [30, 12, 7, 54, 55, 53, 23], ⟨579, true, (62447/500000)⟩⟩]
def state10 : List Endpoint := [⟨579, true, (62447/500000)⟩, ⟨479, true, (108851/1000000)⟩, ⟨126, true, (145133/1000000)⟩, ⟨16, true, (1673/12500)⟩, ⟨478, true, (49219/500000)⟩, ⟨468, true, (99497/1000000)⟩, ⟨179, true, (94381/1000000)⟩, ⟨169, true, (12143/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [30, 52, 1, 8, 27, 2, 21], ⟨127, true, (194979/1000000)⟩⟩, ⟨.polynomial 32, [65, 14], ⟨124, true, (87321/125000)⟩⟩, ⟨.polynomial 33, [81, 5, 61], ⟨13, true, (1999/6250)⟩⟩, ⟨.polynomial 34, [82, 75, 12], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 35, [46, 3, 59], ⟨247, false, (588203/1000000)⟩⟩, ⟨.polynomial 36, [73, 69, 13], ⟨247, true, (2541/8000)⟩⟩, ⟨.polynomial 37, [71, 5, 20], ⟨125, true, (15299/40000)⟩⟩, ⟨.polynomial 38, [72, 22, 7], ⟨259, true, (357241/1000000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (357241/1000000)⟩, ⟨125, true, (15299/40000)⟩, ⟨247, true, (2541/8000)⟩, ⟨247, false, (588203/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (1999/6250)⟩, ⟨124, true, (87321/125000)⟩, ⟨127, true, (194979/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 39, [61, 8, 60], ⟨569, true, (155447/500000)⟩⟩, ⟨.polynomial 6, [7, 75, 77, 2, 52], ⟨126, true, (29141/200000)⟩⟩, ⟨.polynomial 7, [78, 2, 77, 76, 53], ⟨269, true, (141689/1000000)⟩⟩, ⟨.polynomial 44, [21, 46, 78, 72, 49], ⟨248, true, (93309/1000000)⟩⟩, ⟨.polynomial 9, [10, 69, 0, 70, 55], ⟨148, true, (13867/125000)⟩⟩, ⟨.polynomial 10, [1, 69, 80, 70, 56], ⟨489, true, (21223/200000)⟩⟩, ⟨.polynomial 11, [95, 32, 88, 12, 61], ⟨129, true, (98433/1000000)⟩⟩, ⟨.polynomial 12, [12, 69, 89, 75, 61], ⟨139, true, (106917/1000000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (106917/1000000)⟩, ⟨129, true, (98433/1000000)⟩, ⟨489, true, (21223/200000)⟩, ⟨148, true, (13867/125000)⟩, ⟨248, true, (93309/1000000)⟩, ⟨269, true, (141689/1000000)⟩, ⟨126, true, (29141/200000)⟩, ⟨569, true, (155447/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [12, 73, 44, 77, 53], ⟨48, true, (122007/1000000)⟩⟩, ⟨.polynomial 15, [84, 71, 2, 73, 57], ⟨149, true, (49013/500000)⟩⟩, ⟨.polynomial 16, [77, 85, 25, 28, 2, 86, 60], ⟨369, true, (9809/100000)⟩⟩, ⟨.polynomial 18, [24, 100, 91, 17, 2, 9, 58], ⟨46, true, (1713/15625)⟩⟩, ⟨.polynomial 19, [32, 79, 86, 82, 88, 80, 65], ⟨456, true, (87157/500000)⟩⟩, ⟨.polynomial 21, [85, 3, 73, 19, 10, 76, 52], ⟨279, true, (35001/250000)⟩⟩, ⟨.polynomial 42, [34, 28, 78, 21, 14, 77, 63], ⟨157, true, (24331/250000)⟩⟩, ⟨.polynomial 22, [21, 75, 5, 87, 8, 31, 64], ⟨167, true, (9931/100000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (9931/100000)⟩, ⟨157, true, (24331/250000)⟩, ⟨279, true, (35001/250000)⟩, ⟨456, true, (87157/500000)⟩, ⟨46, true, (1713/15625)⟩, ⟨369, true, (9809/100000)⟩, ⟨149, true, (49013/500000)⟩, ⟨48, true, (122007/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨167, true, (9931/100000)⟩, ⟨157, true, (24331/250000)⟩, ⟨279, true, (35001/250000)⟩, ⟨456, true, (87157/500000)⟩, ⟨46, true, (1713/15625)⟩, ⟨369, true, (9809/100000)⟩, ⟨149, true, (49013/500000)⟩, ⟨48, true, (122007/1000000)⟩, ⟨139, true, (106917/1000000)⟩, ⟨129, true, (98433/1000000)⟩, ⟨489, true, (21223/200000)⟩, ⟨148, true, (13867/125000)⟩, ⟨269, true, (141689/1000000)⟩, ⟨569, true, (155447/500000)⟩, ⟨247, true, (2541/8000)⟩, ⟨247, false, (588203/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (1999/6250)⟩, ⟨124, true, (87321/125000)⟩, ⟨127, true, (194979/1000000)⟩, ⟨16, true, (1673/12500)⟩, ⟨478, true, (49219/500000)⟩, ⟨58, true, (194451/500000)⟩, ⟨469, false, (313823/500000)⟩, ⟨146, false, (623267/1000000)⟩, ⟨357, true, (70069/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨356, true, (19967/125000)⟩, ⟨358, false, (5838730077/11000000000)⟩, ⟨349, false, (165160356611/200000000000)⟩, ⟨128, false, (839139729989/1000000000000)⟩, ⟨259, false, (375899/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨123, false, (329399166003/500000000000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨13, false, (329395718217/500000000000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15512543021/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13676429729/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 21, 22, 23, 27, 28, 52, 54, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [59, 57, 3], ⟨245, true, (180157/500000)⟩⟩, ⟨.polynomial 29, [57, 20, 2], ⟨125, true, (385303/1000000)⟩⟩, ⟨.polynomial 43, [63, 17], ⟨234, true, (118581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 62, 7, 74, 19, 63, 55], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 58, 67, 75, 72, 18, 25], ⟨467, true, (26483/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 32, 72, 75, 70, 13, 50], ⟨169, true, (19487/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 31, 72, 75, 71, 14, 51], ⟨179, true, (47239/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 57, 27, 77, 14, 59, 18], ⟨468, true, (49813/500000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (49813/500000)⟩, ⟨179, true, (47239/500000)⟩, ⟨169, true, (19487/200000)⟩, ⟨467, true, (26483/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (118581/1000000)⟩, ⟨125, true, (385303/1000000)⟩, ⟨245, true, (180157/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 52, 72, 74, 15, 56, 0], ⟨478, true, (1971/20000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 14, 21, 71, 81, 26, 74], ⟨16, true, (135751/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [44, 13, 67, 69, 28, 8], ⟨126, true, (73043/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [44, 57, 30, 25, 69, 17], ⟨479, true, (54599/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [36, 12, 7, 58, 59, 57, 25], ⟨579, true, (15689/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [36, 56, 1, 8, 31, 2, 22], ⟨127, true, (195647/1000000)⟩⟩, ⟨.polynomial 32, [69, 14], ⟨124, true, (17479/25000)⟩⟩, ⟨.polynomial 33, [85, 5, 65], ⟨13, true, (321751/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (321751/1000000)⟩, ⟨124, true, (17479/25000)⟩, ⟨127, true, (195647/1000000)⟩, ⟨579, true, (15689/125000)⟩, ⟨479, true, (54599/500000)⟩, ⟨126, true, (73043/500000)⟩, ⟨16, true, (135751/1000000)⟩, ⟨478, true, (1971/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [86, 79, 12], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 35, [50, 3, 63], ⟨247, false, (117507/200000)⟩⟩, ⟨.polynomial 36, [77, 73, 13], ⟨247, true, (63683/200000)⟩⟩, ⟨.polynomial 37, [75, 5, 20], ⟨125, true, (385971/1000000)⟩⟩, ⟨.polynomial 38, [76, 22, 7], ⟨259, true, (89629/250000)⟩⟩, ⟨.polynomial 39, [65, 8, 64], ⟨569, true, (38939/125000)⟩⟩, ⟨.polynomial 6, [7, 79, 81, 2, 56], ⟨126, true, (9141/62500)⟩⟩, ⟨.polynomial 7, [82, 2, 81, 80, 57], ⟨269, true, (7093/50000)⟩⟩]
def state16 : List Endpoint := [⟨269, true, (7093/50000)⟩, ⟨126, true, (9141/62500)⟩, ⟨569, true, (38939/125000)⟩, ⟨259, true, (89629/250000)⟩, ⟨125, true, (385971/1000000)⟩, ⟨247, true, (63683/200000)⟩, ⟨247, false, (117507/200000)⟩, ⟨38, true, (307903/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [21, 34, 82, 76, 53], ⟨248, true, (46697/500000)⟩⟩, ⟨.polynomial 9, [10, 73, 0, 74, 59], ⟨148, true, (13879/125000)⟩⟩, ⟨.polynomial 10, [1, 73, 84, 74, 60], ⟨489, true, (106127/1000000)⟩⟩, ⟨.polynomial 11, [99, 33, 92, 12, 65], ⟨129, true, (9851/100000)⟩⟩, ⟨.polynomial 12, [12, 73, 93, 79, 65], ⟨139, true, (107187/1000000)⟩⟩, ⟨.polynomial 14, [12, 77, 51, 81, 57], ⟨48, true, (61043/500000)⟩⟩, ⟨.polynomial 15, [88, 75, 2, 77, 61], ⟨149, true, (24509/250000)⟩⟩, ⟨.polynomial 16, [81, 89, 25, 28, 2, 90, 64], ⟨369, true, (49113/500000)⟩⟩]
def state17 : List Endpoint := [⟨369, true, (49113/500000)⟩, ⟨149, true, (24509/250000)⟩, ⟨48, true, (61043/500000)⟩, ⟨139, true, (107187/1000000)⟩, ⟨129, true, (9851/100000)⟩, ⟨489, true, (106127/1000000)⟩, ⟨148, true, (13879/125000)⟩, ⟨248, true, (46697/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 18, [24, 104, 95, 17, 2, 9, 62], ⟨46, true, (54903/500000)⟩⟩, ⟨.polynomial 19, [32, 83, 90, 86, 92, 84, 69], ⟨456, true, (17441/100000)⟩⟩, ⟨.polynomial 21, [89, 3, 77, 19, 10, 80, 58], ⟨279, true, (3503/25000)⟩⟩, ⟨.polynomial 42, [34, 28, 82, 21, 14, 81, 67], ⟨157, true, (24411/250000)⟩⟩, ⟨.polynomial 22, [21, 79, 5, 91, 8, 31, 68], ⟨167, true, (49737/500000)⟩⟩, ⟨.polynomial 27, [96, 94, 3], ⟨245, true, (36041/100000)⟩⟩, ⟨.polynomial 29, [94, 24, 2], ⟨125, true, (386291/1000000)⟩⟩, ⟨.polynomial 43, [100, 21], ⟨234, true, (118763/1000000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (118763/1000000)⟩, ⟨125, true, (386291/1000000)⟩, ⟨245, true, (36041/100000)⟩, ⟨167, true, (49737/500000)⟩, ⟨157, true, (24411/250000)⟩, ⟨279, true, (3503/25000)⟩, ⟨456, true, (17441/100000)⟩, ⟨46, true, (54903/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨234, true, (118763/1000000)⟩, ⟨125, true, (386291/1000000)⟩, ⟨245, true, (36041/100000)⟩, ⟨167, true, (49737/500000)⟩, ⟨157, true, (24411/250000)⟩, ⟨279, true, (3503/25000)⟩, ⟨456, true, (17441/100000)⟩, ⟨46, true, (54903/500000)⟩, ⟨369, true, (49113/500000)⟩, ⟨149, true, (24509/250000)⟩, ⟨48, true, (61043/500000)⟩, ⟨139, true, (107187/1000000)⟩, ⟨129, true, (9851/100000)⟩, ⟨489, true, (106127/1000000)⟩, ⟨148, true, (13879/125000)⟩, ⟨269, true, (7093/50000)⟩, ⟨569, true, (38939/125000)⟩, ⟨247, true, (63683/200000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (321751/1000000)⟩, ⟨124, true, (17479/25000)⟩, ⟨127, true, (195647/1000000)⟩, ⟨16, true, (135751/1000000)⟩, ⟨478, true, (1971/20000)⟩, ⟨58, true, (194451/500000)⟩, ⟨469, false, (313823/500000)⟩, ⟨146, false, (623267/1000000)⟩, ⟨357, true, (70069/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨356, true, (19967/125000)⟩, ⟨358, false, (5838730077/11000000000)⟩, ⟨349, false, (165160356611/200000000000)⟩, ⟨128, false, (839139729989/1000000000000)⟩, ⟨259, false, (375899/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨123, false, (329399166003/500000000000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨13, false, (329395718217/500000000000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15512543021/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13676429729/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 21, 23, 24, 25, 26, 30, 31, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [44, 61, 7, 73, 18, 62, 54], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [44, 57, 66, 74, 71, 18, 24], ⟨467, true, (13257/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [44, 31, 71, 74, 69, 13, 49], ⟨169, true, (97521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [45, 30, 71, 74, 70, 14, 50], ⟨179, true, (94507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [45, 56, 26, 76, 14, 58, 18], ⟨468, true, (99651/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [33, 51, 71, 73, 15, 55, 0], ⟨478, true, (98567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 14, 21, 70, 80, 25, 73], ⟨16, true, (34041/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [43, 13, 66, 68, 27, 8], ⟨126, true, (146299/1000000)⟩⟩]
def state19 : List Endpoint := [⟨126, true, (146299/1000000)⟩, ⟨16, true, (34041/250000)⟩, ⟨478, true, (98567/1000000)⟩, ⟨468, true, (99651/1000000)⟩, ⟨179, true, (94507/1000000)⟩, ⟨169, true, (97521/1000000)⟩, ⟨467, true, (13257/100000)⟩, ⟨368, true, (24393/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [43, 56, 29, 25, 68, 17], ⟨479, true, (10929/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [35, 12, 7, 57, 58, 56, 25], ⟨579, true, (31401/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [35, 55, 1, 8, 30, 2, 22], ⟨127, true, (195831/1000000)⟩⟩, ⟨.polynomial 32, [68, 14], ⟨124, true, (174831/250000)⟩⟩, ⟨.polynomial 33, [84, 5, 64], ⟨13, true, (80541/250000)⟩⟩, ⟨.polynomial 34, [85, 78, 12], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 35, [49, 3, 62], ⟨247, false, (587351/1000000)⟩⟩, ⟨.polynomial 36, [76, 72, 13], ⟨247, true, (31857/100000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (31857/100000)⟩, ⟨247, false, (587351/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (80541/250000)⟩, ⟨124, true, (174831/250000)⟩, ⟨127, true, (195831/1000000)⟩, ⟨579, true, (31401/250000)⟩, ⟨479, true, (10929/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 37, [74, 5, 20], ⟨125, true, (15459/40000)⟩⟩, ⟨.polynomial 38, [75, 22, 7], ⟨259, true, (89681/250000)⟩⟩, ⟨.polynomial 39, [64, 8, 63], ⟨569, true, (77901/250000)⟩⟩, ⟨.polynomial 6, [7, 78, 80, 2, 55], ⟨126, true, (73173/500000)⟩⟩, ⟨.polynomial 7, [81, 2, 80, 79, 56], ⟨269, true, (2217/15625)⟩⟩, ⟨.polynomial 44, [21, 34, 81, 75, 52], ⟨248, true, (93419/1000000)⟩⟩, ⟨.polynomial 9, [10, 72, 0, 73, 58], ⟨148, true, (55529/500000)⟩⟩, ⟨.polynomial 10, [1, 72, 83, 73, 59], ⟨489, true, (10613/100000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (10613/100000)⟩, ⟨148, true, (55529/500000)⟩, ⟨248, true, (93419/1000000)⟩, ⟨269, true, (2217/15625)⟩, ⟨126, true, (73173/500000)⟩, ⟨569, true, (77901/250000)⟩, ⟨259, true, (89681/250000)⟩, ⟨125, true, (15459/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 11, [98, 33, 91, 12, 64], ⟨129, true, (98531/1000000)⟩⟩, ⟨.polynomial 12, [12, 72, 92, 78, 64], ⟨139, true, (21449/200000)⟩⟩, ⟨.polynomial 14, [12, 76, 50, 80, 56], ⟨48, true, (122097/1000000)⟩⟩, ⟨.polynomial 15, [87, 74, 2, 76, 60], ⟨149, true, (49019/500000)⟩⟩, ⟨.polynomial 16, [80, 88, 25, 28, 2, 89, 63], ⟨369, true, (12283/125000)⟩⟩, ⟨.polynomial 18, [24, 103, 94, 17, 2, 9, 61], ⟨46, true, (54921/500000)⟩⟩, ⟨.polynomial 19, [32, 82, 89, 85, 91, 83, 68], ⟨456, true, (21803/125000)⟩⟩, ⟨.polynomial 21, [88, 3, 76, 19, 10, 79, 57], ⟨279, true, (140149/1000000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (140149/1000000)⟩, ⟨456, true, (21803/125000)⟩, ⟨46, true, (54921/500000)⟩, ⟨369, true, (12283/125000)⟩, ⟨149, true, (49019/500000)⟩, ⟨48, true, (122097/1000000)⟩, ⟨139, true, (21449/200000)⟩, ⟨129, true, (98531/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨279, true, (140149/1000000)⟩, ⟨456, true, (21803/125000)⟩, ⟨46, true, (54921/500000)⟩, ⟨369, true, (12283/125000)⟩, ⟨149, true, (49019/500000)⟩, ⟨48, true, (122097/1000000)⟩, ⟨139, true, (21449/200000)⟩, ⟨129, true, (98531/1000000)⟩, ⟨489, true, (10613/100000)⟩, ⟨148, true, (55529/500000)⟩, ⟨269, true, (2217/15625)⟩, ⟨569, true, (77901/250000)⟩, ⟨259, true, (89681/250000)⟩, ⟨247, true, (31857/100000)⟩, ⟨247, false, (587351/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (80541/250000)⟩, ⟨124, true, (174831/250000)⟩, ⟨127, true, (195831/1000000)⟩, ⟨16, true, (34041/250000)⟩, ⟨478, true, (98567/1000000)⟩, ⟨179, true, (94507/1000000)⟩, ⟨467, true, (13257/100000)⟩, ⟨245, true, (36041/100000)⟩, ⟨58, true, (194451/500000)⟩, ⟨469, false, (313823/500000)⟩, ⟨146, false, (623267/1000000)⟩, ⟨357, true, (70069/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨356, true, (19967/125000)⟩, ⟨358, false, (5838730077/11000000000)⟩, ⟨349, false, (165160356611/200000000000)⟩, ⟨128, false, (839139729989/1000000000000)⟩, ⟨259, false, (375899/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨123, false, (329399166003/500000000000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨13, false, (329395718217/500000000000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15512543021/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13676429729/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 25, 26, 28, 30, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [23, 21, 49, 18, 12, 48, 34], ⟨157, true, (97707/1000000)⟩⟩, ⟨.polynomial 22, [18, 46, 5, 58, 8, 23, 35], ⟨167, true, (99513/1000000)⟩⟩, ⟨.polynomial 27, [63, 61, 3], ⟨245, true, (45053/125000)⟩⟩, ⟨.polynomial 29, [61, 21, 2], ⟨125, true, (193269/500000)⟩⟩, ⟨.polynomial 43, [67, 18], ⟨234, true, (118813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [49, 66, 7, 78, 20, 67, 59], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 62, 71, 79, 76, 19, 26], ⟨467, true, (132599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 36, 76, 79, 74, 13, 54], ⟨169, true, (4877/50000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (4877/50000)⟩, ⟨467, true, (132599/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨234, true, (118813/1000000)⟩, ⟨125, true, (193269/500000)⟩, ⟨245, true, (45053/125000)⟩, ⟨167, true, (99513/1000000)⟩, ⟨157, true, (97707/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 35, 76, 79, 75, 14, 55], ⟨179, true, (94513/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 61, 28, 81, 14, 63, 18], ⟨468, true, (12457/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [38, 56, 76, 78, 15, 60, 0], ⟨478, true, (98569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [48, 14, 21, 75, 85, 27, 78], ⟨16, true, (109/800)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [48, 13, 71, 73, 29, 8], ⟨126, true, (29271/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [48, 61, 31, 26, 73, 17], ⟨479, true, (27327/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 12, 7, 62, 63, 61, 25], ⟨579, true, (62809/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [40, 60, 1, 8, 32, 2, 22], ⟨127, true, (4897/25000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (4897/25000)⟩, ⟨579, true, (62809/500000)⟩, ⟨479, true, (27327/250000)⟩, ⟨126, true, (29271/200000)⟩, ⟨16, true, (109/800)⟩, ⟨478, true, (98569/1000000)⟩, ⟨468, true, (12457/125000)⟩, ⟨179, true, (94513/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [73, 14], ⟨124, true, (699363/1000000)⟩⟩, ⟨.polynomial 33, [89, 5, 69], ⟨13, true, (1289/4000)⟩⟩, ⟨.polynomial 34, [90, 83, 12], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 35, [54, 3, 67], ⟨247, false, (293651/500000)⟩⟩, ⟨.polynomial 36, [81, 77, 13], ⟨247, true, (318599/1000000)⟩⟩, ⟨.polynomial 37, [79, 5, 20], ⟨125, true, (386587/1000000)⟩⟩, ⟨.polynomial 38, [80, 22, 7], ⟨259, true, (358767/1000000)⟩⟩, ⟨.polynomial 39, [69, 8, 68], ⟨569, true, (155809/500000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (155809/500000)⟩, ⟨259, true, (358767/1000000)⟩, ⟨125, true, (386587/1000000)⟩, ⟨247, true, (318599/1000000)⟩, ⟨247, false, (293651/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (1289/4000)⟩, ⟨124, true, (699363/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [7, 83, 85, 2, 60], ⟨126, true, (146367/1000000)⟩⟩, ⟨.polynomial 7, [86, 2, 85, 84, 61], ⟨269, true, (70947/500000)⟩⟩, ⟨.polynomial 44, [21, 34, 86, 80, 57], ⟨248, true, (46713/500000)⟩⟩, ⟨.polynomial 9, [10, 77, 0, 78, 63], ⟨148, true, (22213/200000)⟩⟩, ⟨.polynomial 45, [7, 32, 88, 76, 63], ⟨479, true, (109311/1000000)⟩⟩, ⟨.polynomial 11, [103, 33, 96, 12, 69], ⟨129, true, (12317/125000)⟩⟩, ⟨.polynomial 12, [12, 77, 97, 83, 69], ⟨139, true, (107257/1000000)⟩⟩, ⟨.polynomial 14, [12, 81, 55, 85, 61], ⟨48, true, (122099/1000000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (122099/1000000)⟩, ⟨139, true, (107257/1000000)⟩, ⟨129, true, (12317/125000)⟩, ⟨479, true, (109311/1000000)⟩, ⟨148, true, (22213/200000)⟩, ⟨248, true, (46713/500000)⟩, ⟨269, true, (70947/500000)⟩, ⟨126, true, (146367/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨48, true, (122099/1000000)⟩, ⟨139, true, (107257/1000000)⟩, ⟨129, true, (12317/125000)⟩, ⟨479, true, (109311/1000000)⟩, ⟨148, true, (22213/200000)⟩, ⟨269, true, (70947/500000)⟩, ⟨126, true, (146367/1000000)⟩, ⟨569, true, (155809/500000)⟩, ⟨259, true, (358767/1000000)⟩, ⟨247, true, (318599/1000000)⟩, ⟨247, false, (293651/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (1289/4000)⟩, ⟨124, true, (699363/1000000)⟩, ⟨127, true, (4897/25000)⟩, ⟨579, true, (62809/500000)⟩, ⟨16, true, (109/800)⟩, ⟨478, true, (98569/1000000)⟩, ⟨468, true, (12457/125000)⟩, ⟨179, true, (94513/1000000)⟩, ⟨169, true, (4877/50000)⟩, ⟨467, true, (132599/1000000)⟩, ⟨234, true, (118813/1000000)⟩, ⟨245, true, (45053/125000)⟩, ⟨469, false, (313823/500000)⟩, ⟨146, false, (623267/1000000)⟩, ⟨357, true, (70069/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨356, true, (19967/125000)⟩, ⟨128, false, (839139729989/1000000000000)⟩, ⟨259, false, (375899/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨123, false, (329399166003/500000000000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨13, false, (329395718217/500000000000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (13676429729/31250000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 27, 29, 57, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [56, 44, 2, 46, 30], ⟨149, true, (98039/1000000)⟩⟩, ⟨.polynomial 16, [49, 57, 21, 23, 2, 58, 33], ⟨369, true, (49137/500000)⟩⟩, ⟨.polynomial 18, [20, 72, 63, 15, 2, 8, 31], ⟨46, true, (2197/20000)⟩⟩, ⟨.polynomial 19, [26, 51, 58, 54, 60, 52, 38], ⟨456, true, (87213/500000)⟩⟩, ⟨.polynomial 21, [57, 3, 46, 17, 9, 49, 29], ⟨279, true, (28031/200000)⟩⟩, ⟨.polynomial 42, [28, 24, 51, 19, 13, 50, 36], ⟨157, true, (97721/1000000)⟩⟩, ⟨.polynomial 22, [19, 48, 5, 59, 8, 27, 37], ⟨167, true, (99521/1000000)⟩⟩, ⟨.polynomial 27, [64, 62, 3], ⟨245, true, (180213/500000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (180213/500000)⟩, ⟨167, true, (99521/1000000)⟩, ⟨157, true, (97721/1000000)⟩, ⟨279, true, (28031/200000)⟩, ⟨456, true, (87213/500000)⟩, ⟨46, true, (2197/20000)⟩, ⟨369, true, (49137/500000)⟩, ⟨149, true, (98039/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 29, [62, 22, 2], ⟨125, true, (386601/1000000)⟩⟩, ⟨.polynomial 30, [63, 4, 24], ⟨259, true, (358773/1000000)⟩⟩, ⟨.polynomial 43, [69, 20], ⟨234, true, (59413/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [52, 68, 8, 80, 22, 69, 61], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 64, 73, 81, 78, 21, 29], ⟨467, true, (26521/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 41, 78, 81, 76, 14, 57], ⟨169, true, (12193/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 40, 78, 81, 77, 15, 58], ⟨179, true, (47257/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 63, 31, 83, 15, 65, 19], ⟨468, true, (49829/500000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (49829/500000)⟩, ⟨179, true, (47257/500000)⟩, ⟨169, true, (12193/125000)⟩, ⟨467, true, (26521/200000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (59413/500000)⟩, ⟨259, true, (358773/1000000)⟩, ⟨125, true, (386601/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 59, 78, 80, 16, 63, 0], ⟨478, true, (9857/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [51, 15, 22, 77, 87, 29, 80], ⟨16, true, (34067/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [51, 14, 73, 75, 31, 9], ⟨126, true, (146369/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [52, 15, 74, 76, 75, 9], ⟨269, true, (28379/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [45, 13, 7, 65, 66, 64, 27], ⟨579, true, (6281/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [45, 63, 24, 8, 34, 2, 23], ⟨127, true, (48973/250000)⟩⟩, ⟨.polynomial 32, [75, 15], ⟨124, true, (699371/1000000)⟩⟩, ⟨.polynomial 33, [91, 5, 71], ⟨13, true, (80567/250000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (80567/250000)⟩, ⟨124, true, (699371/1000000)⟩, ⟨127, true, (48973/250000)⟩, ⟨579, true, (6281/50000)⟩, ⟨269, true, (28379/200000)⟩, ⟨126, true, (146369/1000000)⟩, ⟨16, true, (34067/250000)⟩, ⟨478, true, (9857/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (80567/250000)⟩, ⟨124, true, (699371/1000000)⟩, ⟨127, true, (48973/250000)⟩, ⟨579, true, (6281/50000)⟩, ⟨269, true, (28379/200000)⟩, ⟨478, true, (9857/100000)⟩, ⟨179, true, (47257/500000)⟩, ⟨169, true, (12193/125000)⟩, ⟨467, true, (26521/200000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (59413/500000)⟩, ⟨245, true, (180213/500000)⟩, ⟨279, true, (28031/200000)⟩, ⟨456, true, (87213/500000)⟩, ⟨149, true, (98039/1000000)⟩, ⟨469, false, (313823/500000)⟩, ⟨146, false, (623267/1000000)⟩, ⟨357, true, (70069/500000)⟩, ⟨249, false, (876437/1000000)⟩, ⟨124, false, (109522668129/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨15, false, (329395718217/500000000000)⟩, ⟨14, false, (376297/500000)⟩, ⟨35, false, (875361/1000000)⟩, ⟨28, false, (5971069961171/11000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87507908883/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 16, 19, 20, 23, 48, 49, 50, 55, 56, 57, 58, 60, 61, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [47, 42, 9], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 36, [40, 36, 9], ⟨247, true, (63721/200000)⟩⟩, ⟨.polynomial 38, [38, 14, 5], ⟨259, true, (14351/40000)⟩⟩, ⟨.polynomial 39, [30, 6, 29], ⟨569, true, (15581/50000)⟩⟩, ⟨.polynomial 45, [2, 18, 42, 33, 23], ⟨479, true, (1708/15625)⟩⟩, ⟨.polynomial 11, [54, 19, 48, 6, 28], ⟨129, true, (49269/500000)⟩⟩, ⟨.polynomial 12, [6, 34, 49, 38, 28], ⟨139, true, (5363/50000)⟩⟩, ⟨.polynomial 16, [38, 45, 14, 17, 0, 46, 26], ⟨369, true, (24569/250000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (24569/250000)⟩, ⟨139, true, (5363/50000)⟩, ⟨129, true, (49269/500000)⟩, ⟨479, true, (1708/15625)⟩, ⟨569, true, (15581/50000)⟩, ⟨259, true, (14351/40000)⟩, ⟨247, true, (63721/200000)⟩, ⟨38, true, (153987/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 21, [43, 22, 34, 9, 12, 37, 24], ⟨279, true, (140157/1000000)⟩⟩, ⟨.polynomial 42, [20, 15, 39, 11, 6, 38, 27], ⟨157, true, (24431/250000)⟩⟩, ⟨.polynomial 22, [11, 36, 24, 45, 4, 18, 28], ⟨167, true, (99523/1000000)⟩⟩, ⟨.polynomial 29, [47, 13, 1], ⟨125, true, (48327/125000)⟩⟩, ⟨.polynomial 30, [48, 3, 15], ⟨259, true, (358777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [38, 47, 55, 61, 58, 11, 18], ⟨467, true, (66303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [38, 31, 58, 60, 57, 7, 42], ⟨179, true, (18903/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [36, 7, 19, 56, 64, 15, 58], ⟨16, true, (8517/62500)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (8517/62500)⟩, ⟨179, true, (18903/200000)⟩, ⟨467, true, (66303/500000)⟩, ⟨259, true, (358777/1000000)⟩, ⟨125, true, (48327/125000)⟩, ⟨167, true, (99523/1000000)⟩, ⟨157, true, (24431/250000)⟩, ⟨279, true, (140157/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [36, 29, 53, 55, 17, 4], ⟨126, true, (36593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [37, 30, 54, 56, 55, 4], ⟨269, true, (17737/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 7, 4, 47, 48, 46, 14], ⟨579, true, (125621/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [34, 45, 14, 5, 20, 2, 13], ⟨127, true, (39179/200000)⟩⟩, ⟨.polynomial 32, [55, 9], ⟨124, true, (699373/1000000)⟩⟩, ⟨.polynomial 33, [68, 5, 52], ⟨13, true, (10071/31250)⟩⟩, ⟨.polynomial 38, [58, 13, 3], ⟨259, true, (179389/500000)⟩⟩, ⟨.polynomial 42, [34, 8, 53, 3, 0, 52, 41], ⟨157, true, (3909/40000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (3909/40000)⟩, ⟨259, true, (179389/500000)⟩, ⟨13, true, (10071/31250)⟩, ⟨124, true, (699373/1000000)⟩, ⟨127, true, (39179/200000)⟩, ⟨579, true, (125621/1000000)⟩, ⟨269, true, (17737/125000)⟩, ⟨126, true, (36593/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨157, true, (3909/40000)⟩, ⟨259, true, (179389/500000)⟩, ⟨13, true, (10071/31250)⟩, ⟨124, true, (699373/1000000)⟩, ⟨269, true, (17737/125000)⟩, ⟨126, true, (36593/250000)⟩, ⟨467, true, (66303/500000)⟩, ⟨279, true, (140157/1000000)⟩, ⟨369, true, (24569/250000)⟩, ⟨129, true, (49269/500000)⟩, ⟨479, true, (1708/15625)⟩, ⟨38, true, (153987/500000)⟩, ⟨469, false, (313823/500000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375899/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 6, 7, 10, 15, 16, 18, 19, 23, 39, 44, 45, 50, 51, 53, 55, 57, 60, 61, 62, 63, 64, 65, 66, 67, 71, 73] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [14, 8, 4, 25, 29, 2, 27], ⟨16, true, (136273/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [13, 16, 11, 7, 4, 6, 10], ⟨127, true, (24487/125000)⟩⟩, ⟨.polynomial 33, [30, 1, 20], ⟨13, true, (322273/1000000)⟩⟩, ⟨.polynomial 37, [23, 1, 3], ⟨125, true, (386621/1000000)⟩⟩, ⟨.polynomial 6, [7, 25, 27, 0, 17], ⟨126, true, (146373/1000000)⟩⟩, ⟨.polynomial 46, [30, 0, 23], ⟨123, true, (332373/1000000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (332373/1000000)⟩, ⟨126, true, (146373/1000000)⟩, ⟨125, true, (386621/1000000)⟩, ⟨13, true, (322273/1000000)⟩, ⟨127, true, (24487/125000)⟩, ⟨16, true, (136273/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-322273/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-332373/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-179389/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-17737/125000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-140157/1000000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (322273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((322273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (332373/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((332373/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (179389/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((179389/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨269, true, (17737/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((17737/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (140157/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((140157/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((61867/500000),(508027/1000000)), ((61791/500000),(247933/500000)), ((132463/250000),(13674/15625)), ((212227/500000),(13674/15625)), ((477373/1000000),(13674/15625)), ((66317/125000),(438133/500000)), ((132739/500000),(64543/100000)), ((61867/500000),(458629/1000000)), ((263739/1000000),(139971/200000)), ((37123/100000),(391489/500000)), ((706149/1000000),1), ((26073/200000),(31657/55000)), ((61791/500000),(258197/500000)), ((22823/31250),1)]

def box0 : Box := [((123703/1000000),(508137/1000000)), ((123563/1000000),(496069/1000000)), ((264909/500000),(875361/1000000)), ((10611/25000),(875361/1000000)), ((238633/500000),(875361/1000000)), ((66299/125000),(876297/1000000)), ((265459/1000000),(129133/200000)), ((123703/1000000),(459131/1000000)), ((256771/1000000),(712387/1000000)), ((371101/1000000),(78307/100000)), ((17637/25000),1), ((32311/250000),(31657/55000)), ((123563/1000000),(516583/1000000)), ((146021/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(32311/250000)⟩, ⟨1,0,false,(508137/1000000)⟩, ⟨2,1,false,(496069/1000000)⟩, ⟨3,13,true,(146021/200000)⟩, ⟨4,4,true,(238633/500000)⟩, ⟨4,12,false,(516583/1000000)⟩, ⟨5,10,true,(17637/25000)⟩, ⟨6,6,true,(265459/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123703/1000000),(508137/1000000)), ((123563/1000000),(496069/1000000)), ((264909/500000),(218793/250000)), ((10611/25000),(875361/1000000)), ((238633/500000),(875361/1000000)), ((66299/125000),(876297/1000000)), ((265459/1000000),(129133/200000)), ((123703/1000000),(114671/250000)), ((6593/25000),(350037/500000)), ((371101/1000000),(783051/1000000)), ((706069/1000000),1), ((130341/1000000),(31657/55000)), ((123563/1000000),(516583/1000000)), ((146021/200000),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(6593/25000)⟩, ⟨8,8,false,(712371/1000000)⟩, ⟨9,9,false,(783051/1000000)⟩, ⟨10,7,false,(114671/250000)⟩, ⟨11,8,false,(350037/500000)⟩, ⟨0,11,true,(130341/1000000)⟩, ⟨5,2,false,(218793/250000)⟩, ⟨5,10,true,(706069/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61867/500000),(508137/1000000)), ((123563/1000000),(496069/1000000)), ((264909/500000),(218793/250000)), ((10611/25000),(875361/1000000)), ((238633/500000),(218793/250000)), ((66299/125000),(438133/500000)), ((265459/1000000),(645469/1000000)), ((61867/500000),(458671/1000000)), ((6593/25000),(350037/500000)), ((371203/1000000),(783051/1000000)), ((706069/1000000),1), ((130341/1000000),(31657/55000)), ((61791/500000),(516583/1000000)), ((146021/200000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(61867/500000)⟩, ⟨13,6,false,(645469/1000000)⟩, ⟨14,9,true,(371203/1000000)⟩, ⟨10,7,false,(458671/1000000)⟩, ⟨15,4,false,(218793/250000)⟩, ⟨16,0,true,(61867/500000)⟩, ⟨17,5,false,(438133/500000)⟩, ⟨18,12,true,(61791/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((61867/500000),(508027/1000000)), ((61791/500000),(247933/500000)), ((132463/250000),(218793/250000)), ((212227/500000),(218793/250000)), ((238633/500000),(218793/250000)), ((265257/500000),(438133/500000)), ((265459/1000000),(645469/1000000)), ((61867/500000),(458671/1000000)), ((6593/25000),(350037/500000)), ((371203/1000000),(783051/1000000)), ((706069/1000000),1), ((26073/200000),(31657/55000)), ((61791/500000),(516583/1000000)), ((146021/200000),1)]
def cutGroup3 : List Cut := [⟨19,1,true,(61791/500000)⟩, ⟨20,3,false,(218793/250000)⟩, ⟨21,3,true,(212227/500000)⟩, ⟨22,2,true,(132463/250000)⟩, ⟨22,5,true,(265257/500000)⟩, ⟨0,11,true,(26073/200000)⟩, ⟨1,0,false,(508027/1000000)⟩, ⟨2,1,false,(247933/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((61867/500000),(508027/1000000)), ((61791/500000),(247933/500000)), ((132463/250000),(13674/15625)), ((212227/500000),(218793/250000)), ((477373/1000000),(218793/250000)), ((265257/500000),(438133/500000)), ((132739/500000),(64543/100000)), ((61867/500000),(458671/1000000)), ((6593/25000),(350037/500000)), ((37123/100000),(783051/1000000)), ((706149/1000000),1), ((26073/200000),(31657/55000)), ((61791/500000),(258197/500000)), ((22823/31250),1)]
def cutGroup4 : List Cut := [⟨3,13,true,(22823/31250)⟩, ⟨4,4,true,(477373/1000000)⟩, ⟨4,12,false,(258197/500000)⟩, ⟨5,2,false,(13674/15625)⟩, ⟨5,10,true,(706149/1000000)⟩, ⟨13,6,false,(64543/100000)⟩, ⟨6,6,true,(132739/500000)⟩, ⟨14,9,true,(37123/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨7,8,true,(263739/1000000)⟩, ⟨9,9,false,(391489/500000)⟩, ⟨10,7,false,(458629/1000000)⟩, ⟨11,8,false,(139971/200000)⟩, ⟨15,4,false,(13674/15625)⟩, ⟨20,3,false,(13674/15625)⟩, ⟨22,5,true,(66317/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  exact coordinate_bounds p hbox hs hstate33


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14270553561/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5949141437/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9662331301/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-171924737/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7850499559/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((278223878181/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: tb14
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb17 := (Bracket.fact (5,2,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨459, false, (23311261209/50000000000)⟩, ⟨358, false, (27519467703/55000000000)⟩, ⟨349, false, (161267481/195312500)⟩, ⟨128, false, (2307543830467/2750000000000)⟩, ⟨259, false, (375777/500000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨235, false, (375777/500000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (97478331047/171875000000)⟩, ⟨13, false, (1286265321/1953125000)⟩, ⟨35, false, (13674/15625)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨25, false, (68854540029/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1504371227/15625000000)⟩, ⟨145, true, (12427343149/100000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (38910107747/125000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (23311261209/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((23311261209/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (27519467703/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((27519467703/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (161267481/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((161267481/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2307543830467/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2307543830467/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (375777/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((375777/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438209/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438209/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43806317617/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43806317617/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (375777/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((375777/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (164640304341/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((164640304341/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (375777/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((375777/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (1286265321/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((1286265321/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (188133/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((188133/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (97478331047/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((97478331047/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (1286265321/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((1286265321/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13674/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13674/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (2978388256099/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2978388256099/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (68854540029/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((68854540029/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1504371227/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1504371227/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (12427343149/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-12427343149/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (241933218293/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-241933218293/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (1709764933/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-1709764933/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (38910107747/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-38910107747/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 66, 61], ⟨357, false, (15723/31250)⟩⟩, ⟨.polynomial 1, [52, 47, 33], ⟨245, true, (282279/1000000)⟩⟩, ⟨.polynomial 2, [8, 53, 45], ⟨146, false, (690127/1000000)⟩⟩, ⟨.polynomial 3, [8, 54, 42], ⟨469, false, (345209/500000)⟩⟩, ⟨.polynomial 4, [77, 46, 75, 52, 10], ⟨29, true, (103283/1000000)⟩⟩, ⟨.polynomial 5, [61, 54, 58, 57, 8], ⟨234, true, (107839/1000000)⟩⟩, ⟨.polynomial 6, [58, 52, 57, 53, 13], ⟨126, true, (67747/500000)⟩⟩, ⟨.polynomial 7, [58, 51, 55, 53, 14], ⟨269, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨269, true, (131143/1000000)⟩, ⟨126, true, (67747/500000)⟩, ⟨234, true, (107839/1000000)⟩, ⟨29, true, (103283/1000000)⟩, ⟨469, false, (345209/500000)⟩, ⟨146, false, (690127/1000000)⟩, ⟨245, true, (282279/1000000)⟩, ⟨357, false, (15723/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [77, 43, 75, 44, 23], ⟨356, true, (166333/1000000)⟩⟩, ⟨.polynomial 9, [61, 40, 58, 42, 16], ⟨148, true, (110289/1000000)⟩⟩, ⟨.polynomial 10, [59, 40, 58, 41, 17], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [82, 39, 70, 63, 23], ⟨129, true, (97259/1000000)⟩⟩, ⟨.polynomial 12, [80, 37, 71, 48, 23], ⟨139, true, (6733/62500)⟩⟩, ⟨.polynomial 13, [79, 58, 74, 67, 12], ⟨27, true, (103141/1000000)⟩⟩, ⟨.polynomial 14, [79, 45, 74, 51, 15], ⟨48, true, (51857/500000)⟩⟩, ⟨.polynomial 15, [63, 40, 3, 45, 19], ⟨149, true, (97913/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (97913/1000000)⟩, ⟨48, true, (51857/500000)⟩, ⟨27, true, (103141/1000000)⟩, ⟨139, true, (6733/62500)⟩, ⟨129, true, (97259/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨148, true, (110289/1000000)⟩, ⟨356, true, (166333/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [51, 64, 37, 10, 3, 67, 22], ⟨369, true, (96549/1000000)⟩⟩, ⟨.polynomial 17, [85, 63, 52, 89, 84, 64, 27], ⟨16, true, (107567/1000000)⟩⟩, ⟨.polynomial 18, [45, 89, 75, 70, 3, 11, 21], ⟨46, true, (25993/250000)⟩⟩, ⟨.polynomial 19, [17, 54, 65, 57, 70, 55, 28], ⟨456, true, (170003/1000000)⟩⟩, ⟨.polynomial 20, [71, 54, 61, 58, 70, 55, 29], ⟨467, true, (114343/1000000)⟩⟩, ⟨.polynomial 21, [62, 5, 41, 73, 13, 50, 18], ⟨279, true, (124389/1000000)⟩⟩, ⟨.polynomial 22, [74, 42, 6, 63, 10, 1, 27], ⟨167, true, (96721/1000000)⟩⟩, ⟨.polynomial 23, [75, 43, 52, 15, 73, 44, 19], ⟨127, true, (148729/1000000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (148729/1000000)⟩, ⟨167, true, (96721/1000000)⟩, ⟨279, true, (124389/1000000)⟩, ⟨467, true, (114343/1000000)⟩, ⟨456, true, (170003/1000000)⟩, ⟨46, true, (25993/250000)⟩, ⟨16, true, (107567/1000000)⟩, ⟨369, true, (96549/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 85, 69], ⟨25, true, (289141/1000000)⟩⟩, ⟨.polynomial 25, [92, 7, 60], ⟨13, true, (293567/1000000)⟩⟩, ⟨.polynomial 26, [81, 72, 17], ⟨235, true, (352333/1000000)⟩⟩, ⟨.polynomial 27, [78, 73, 7], ⟨245, true, (356003/1000000)⟩⟩, ⟨.polynomial 28, [79, 69, 7], ⟨247, true, (300343/1000000)⟩⟩, ⟨.polynomial 29, [74, 5, 55], ⟨125, true, (334729/1000000)⟩⟩, ⟨.polynomial 30, [75, 8, 52], ⟨259, true, (310389/1000000)⟩⟩, ⟨.polynomial 31, [4, 38], ⟨234, true, (114689/1000000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (114689/1000000)⟩, ⟨259, true, (310389/1000000)⟩, ⟨125, true, (334729/1000000)⟩, ⟨247, true, (300343/1000000)⟩, ⟨245, true, (356003/1000000)⟩, ⟨235, true, (352333/1000000)⟩, ⟨13, true, (293567/1000000)⟩, ⟨25, true, (289141/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 83, 13, 102, 97, 85, 69], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 78, 94, 19, 102, 6], ⟨357, true, (5653/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 79, 95, 20, 19, 83, 65], ⟨478, true, (94447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 75, 92, 105, 99, 7, 66], ⟨456, true, (17011/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [53, 76, 93, 106, 99, 7, 1], ⟨467, true, (128857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 28, 99, 104, 96, 24, 62], ⟨169, true, (19539/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 4, 99, 104, 97, 25, 63], ⟨179, true, (18913/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 74, 21, 106, 24, 76, 29], ⟨468, true, (48477/500000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (48477/500000)⟩, ⟨179, true, (18913/200000)⟩, ⟨169, true, (19539/200000)⟩, ⟨467, true, (128857/1000000)⟩, ⟨456, true, (17011/100000)⟩, ⟨478, true, (94447/1000000)⟩, ⟨357, true, (5653/40000)⟩, ⟨368, true, (118069/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (48477/500000)⟩, ⟨179, true, (18913/200000)⟩, ⟨169, true, (19539/200000)⟩, ⟨467, true, (128857/1000000)⟩, ⟨456, true, (17011/100000)⟩, ⟨357, true, (5653/40000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨234, true, (114689/1000000)⟩, ⟨259, true, (310389/1000000)⟩, ⟨125, true, (334729/1000000)⟩, ⟨247, true, (300343/1000000)⟩, ⟨13, true, (293567/1000000)⟩, ⟨25, true, (289141/1000000)⟩, ⟨127, true, (148729/1000000)⟩, ⟨167, true, (96721/1000000)⟩, ⟨369, true, (96549/1000000)⟩, ⟨149, true, (97913/1000000)⟩, ⟨129, true, (97259/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (166333/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103283/1000000)⟩, ⟨459, false, (23311261209/50000000000)⟩, ⟨358, false, (27519467703/55000000000)⟩, ⟨349, false, (161267481/195312500)⟩, ⟨128, false, (2307543830467/2750000000000)⟩, ⟨259, false, (375777/500000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (97478331047/171875000000)⟩, ⟨13, false, (1286265321/1953125000)⟩, ⟨35, false, (13674/15625)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨25, false, (68854540029/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12427343149/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 23, 24, 28, 29, 31, 32, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 69, 70, 71, 73, 75, 76, 77, 78, 80, 81, 85, 86, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 106, 107, 109, 110, 111] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [30, 15, 20, 64, 75, 11, 67], ⟨16, true, (63999/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [30, 5, 58, 61, 40, 35], ⟨56, false, (298321/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [31, 6, 59, 62, 63, 11], ⟨126, true, (69327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [32, 7, 60, 63, 61, 11], ⟨269, true, (67687/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [33, 8, 61, 64, 32, 53], ⟨146, false, (155801/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [34, 9, 62, 65, 32, 52], ⟨469, false, (39227/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,9, true⟩, [35, 10, 63, 66, 32, 28], ⟨569, false, (611801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [35, 53, 20, 17, 65, 23], ⟨479, true, (3351/31250)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (3351/31250)⟩, ⟨569, false, (611801/1000000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (155801/250000)⟩, ⟨269, true, (67687/500000)⟩, ⟨126, true, (69327/500000)⟩, ⟨56, false, (298321/500000)⟩, ⟨16, true, (63999/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 22, 11, 54, 55, 52, 50], ⟨579, true, (30189/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 50, 1, 12, 70, 6, 26], ⟨127, true, (96377/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [4, 51, 2, 13, 68, 6], ⟨279, true, (125963/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,2, false⟩, [4, 52, 2, 54, 23, 85, 32], ⟨27, true, (62189/500000)⟩⟩, ⟨.polynomial 32, [85, 47], ⟨58, true, (389001/1000000)⟩⟩, ⟨.polynomial 33, [68, 27], ⟨124, true, (696571/1000000)⟩⟩, ⟨.polynomial 34, [86, 13, 64], ⟨13, true, (156999/500000)⟩⟩, ⟨.polynomial 35, [87, 80, 21], ⟨38, true, (304069/1000000)⟩⟩]
def state6 : List Endpoint := [⟨38, true, (304069/1000000)⟩, ⟨13, true, (156999/500000)⟩, ⟨124, true, (696571/1000000)⟩, ⟨58, true, (389001/1000000)⟩, ⟨27, true, (62189/500000)⟩, ⟨279, true, (125963/1000000)⟩, ⟨127, true, (96377/500000)⟩, ⟨579, true, (30189/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 1, [76, 73, 20], ⟨245, true, (35611/100000)⟩⟩, ⟨.polynomial 36, [45, 7, 63], ⟨247, false, (590373/1000000)⟩⟩, ⟨.polynomial 37, [78, 73, 21], ⟨247, true, (314857/1000000)⟩⟩, ⟨.polynomial 38, [75, 9, 64], ⟨125, true, (189377/500000)⟩⟩, ⟨.polynomial 39, [76, 9, 11], ⟨259, true, (339719/1000000)⟩⟩, ⟨.polynomial 40, [64, 12, 62], ⟨569, true, (76689/250000)⟩⟩, ⟨.polynomial 6, [8, 79, 82, 2, 51], ⟨126, true, (28987/200000)⟩⟩, ⟨.polynomial 7, [83, 2, 81, 80, 52], ⟨269, true, (139327/1000000)⟩⟩]
def state7 : List Endpoint := [⟨269, true, (139327/1000000)⟩, ⟨126, true, (28987/200000)⟩, ⟨569, true, (76689/250000)⟩, ⟨259, true, (339719/1000000)⟩, ⟨125, true, (189377/500000)⟩, ⟨247, true, (314857/1000000)⟩, ⟨247, false, (590373/1000000)⟩, ⟨245, true, (35611/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 9, [10, 72, 83, 73, 53], ⟨148, true, (22127/200000)⟩⟩, ⟨.polynomial 11, [100, 41, 92, 11, 58], ⟨129, true, (12273/125000)⟩⟩, ⟨.polynomial 12, [11, 70, 93, 77, 58], ⟨139, true, (11267/100000)⟩⟩, ⟨.polynomial 14, [11, 75, 14, 79, 50], ⟨48, true, (128819/1000000)⟩⟩, ⟨.polynomial 15, [86, 72, 2, 75, 54], ⟨149, true, (98027/1000000)⟩⟩, ⟨.polynomial 16, [79, 87, 31, 36, 2, 89, 57], ⟨369, true, (6151/62500)⟩⟩, ⟨.polynomial 18, [30, 105, 95, 16, 2, 7, 55], ⟨46, true, (55099/500000)⟩⟩, ⟨.polynomial 19, [14, 81, 88, 84, 91, 82, 62], ⟨456, true, (180429/1000000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (180429/1000000)⟩, ⟨46, true, (55099/500000)⟩, ⟨369, true, (6151/62500)⟩, ⟨149, true, (98027/1000000)⟩, ⟨48, true, (128819/1000000)⟩, ⟨139, true, (11267/100000)⟩, ⟨129, true, (12273/125000)⟩, ⟨148, true, (22127/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 21, [87, 3, 73, 18, 8, 78, 27], ⟨279, true, (17421/125000)⟩⟩, ⟨.polynomial 41, [16, 34, 80, 23, 12, 79, 60], ⟨157, true, (47463/500000)⟩⟩, ⟨.polynomial 22, [20, 75, 5, 89, 8, 37, 61], ⟨167, true, (98753/1000000)⟩⟩, ⟨.polynomial 27, [95, 92, 3], ⟨245, true, (366429/1000000)⟩⟩, ⟨.polynomial 29, [92, 26, 2], ⟨125, true, (9517/25000)⟩⟩, ⟨.polynomial 42, [100, 19], ⟨234, true, (117989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 98, 7, 112, 22, 100, 90], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [78, 95, 107, 27, 11, 98, 87], ⟨478, true, (97837/1000000)⟩⟩]
def state9 : List Endpoint := [⟨478, true, (97837/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (117989/1000000)⟩, ⟨125, true, (9517/25000)⟩, ⟨245, true, (366429/1000000)⟩, ⟨167, true, (98753/1000000)⟩, ⟨157, true, (47463/500000)⟩, ⟨279, true, (17421/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨478, true, (97837/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨234, true, (117989/1000000)⟩, ⟨125, true, (9517/25000)⟩, ⟨245, true, (366429/1000000)⟩, ⟨167, true, (98753/1000000)⟩, ⟨157, true, (47463/500000)⟩, ⟨279, true, (17421/125000)⟩, ⟨456, true, (180429/1000000)⟩, ⟨369, true, (6151/62500)⟩, ⟨149, true, (98027/1000000)⟩, ⟨48, true, (128819/1000000)⟩, ⟨139, true, (11267/100000)⟩, ⟨129, true, (12273/125000)⟩, ⟨148, true, (22127/200000)⟩, ⟨269, true, (139327/1000000)⟩, ⟨569, true, (76689/250000)⟩, ⟨247, true, (314857/1000000)⟩, ⟨13, true, (156999/500000)⟩, ⟨124, true, (696571/1000000)⟩, ⟨58, true, (389001/1000000)⟩, ⟨127, true, (96377/500000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (155801/250000)⟩, ⟨56, false, (298321/500000)⟩, ⟨16, true, (63999/500000)⟩, ⟨357, true, (5653/40000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (166333/1000000)⟩, ⟨358, false, (27519467703/55000000000)⟩, ⟨349, false, (161267481/195312500)⟩, ⟨128, false, (2307543830467/2750000000000)⟩, ⟨259, false, (375777/500000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (1286265321/1953125000)⟩, ⟨35, false, (13674/15625)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨25, false, (68854540029/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12427343149/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 21, 25, 26, 27, 30, 34, 35, 38, 39, 45, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [43, 57, 66, 74, 71, 17, 0], ⟨467, true, (131931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 29, 71, 74, 69, 13, 49], ⟨169, true, (9927/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 28, 71, 74, 70, 14, 50], ⟨179, true, (9509/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [44, 56, 28, 76, 14, 58, 17], ⟨468, true, (25137/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [28, 51, 71, 73, 15, 55, 0], ⟨478, true, (99759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 14, 20, 70, 80, 23, 73], ⟨16, true, (133969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [41, 14, 66, 68, 50, 46], ⟨56, false, (29831/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [42, 15, 67, 69, 26, 10], ⟨126, true, (72597/500000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (72597/500000)⟩, ⟨56, false, (29831/50000)⟩, ⟨16, true, (133969/1000000)⟩, ⟨478, true, (99759/1000000)⟩, ⟨468, true, (25137/250000)⟩, ⟨179, true, (9509/100000)⟩, ⟨169, true, (9927/100000)⟩, ⟨467, true, (131931/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [42, 57, 29, 25, 69, 18], ⟨479, true, (21779/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [32, 14, 8, 58, 59, 57, 25], ⟨579, true, (62449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [32, 56, 1, 9, 29, 2, 23], ⟨127, true, (97503/500000)⟩⟩, ⟨.polynomial 33, [69, 16], ⟨124, true, (698603/1000000)⟩⟩, ⟨.polynomial 34, [85, 6, 65], ⟨13, true, (319969/1000000)⟩⟩, ⟨.polynomial 35, [86, 79, 14], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 36, [48, 3, 63], ⟨247, false, (588121/1000000)⟩⟩, ⟨.polynomial 37, [77, 73, 14], ⟨247, true, (317931/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (317931/1000000)⟩, ⟨247, false, (588121/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (319969/1000000)⟩, ⟨124, true, (698603/1000000)⟩, ⟨127, true, (97503/500000)⟩, ⟨579, true, (62449/500000)⟩, ⟨479, true, (21779/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [75, 5, 22], ⟨125, true, (95733/250000)⟩⟩, ⟨.polynomial 39, [76, 24, 7], ⟨259, true, (178633/500000)⟩⟩, ⟨.polynomial 40, [65, 8, 64], ⟨569, true, (155449/500000)⟩⟩, ⟨.polynomial 6, [7, 79, 81, 2, 54], ⟨126, true, (36443/250000)⟩⟩, ⟨.polynomial 7, [82, 2, 81, 80, 55], ⟨269, true, (35423/250000)⟩⟩, ⟨.polynomial 43, [23, 48, 82, 76, 51], ⟨248, true, (23331/250000)⟩⟩, ⟨.polynomial 9, [10, 73, 0, 74, 57], ⟨148, true, (110967/1000000)⟩⟩, ⟨.polynomial 10, [1, 73, 84, 74, 58], ⟨489, true, (106117/1000000)⟩⟩]
def state12 : List Endpoint := [⟨489, true, (106117/1000000)⟩, ⟨148, true, (110967/1000000)⟩, ⟨248, true, (23331/250000)⟩, ⟨269, true, (35423/250000)⟩, ⟨126, true, (36443/250000)⟩, ⟨569, true, (155449/500000)⟩, ⟨259, true, (178633/500000)⟩, ⟨125, true, (95733/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [99, 34, 92, 12, 63], ⟨129, true, (98449/1000000)⟩⟩, ⟨.polynomial 12, [12, 73, 93, 79, 63], ⟨139, true, (56757/500000)⟩⟩, ⟨.polynomial 14, [12, 77, 46, 81, 55], ⟨48, true, (129447/1000000)⟩⟩, ⟨.polynomial 15, [88, 75, 2, 77, 59], ⟨149, true, (4903/50000)⟩⟩, ⟨.polynomial 16, [81, 89, 26, 30, 2, 90, 62], ⟨369, true, (19817/200000)⟩⟩, ⟨.polynomial 18, [25, 104, 95, 17, 2, 9, 60], ⟨46, true, (111059/1000000)⟩⟩, ⟨.polynomial 19, [34, 83, 90, 86, 92, 84, 67], ⟨456, true, (90943/500000)⟩⟩, ⟨.polynomial 21, [89, 3, 77, 19, 10, 80, 54], ⟨279, true, (140029/1000000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (140029/1000000)⟩, ⟨456, true, (90943/500000)⟩, ⟨46, true, (111059/1000000)⟩, ⟨369, true, (19817/200000)⟩, ⟨149, true, (4903/50000)⟩, ⟨48, true, (129447/1000000)⟩, ⟨139, true, (56757/500000)⟩, ⟨129, true, (98449/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [36, 29, 82, 21, 14, 81, 65], ⟨157, true, (2459/25000)⟩⟩, ⟨.polynomial 22, [21, 79, 5, 91, 8, 32, 66], ⟨167, true, (24839/250000)⟩⟩, ⟨.polynomial 27, [96, 94, 3], ⟨245, true, (183943/500000)⟩⟩, ⟨.polynomial 29, [94, 24, 2], ⟨125, true, (193183/500000)⟩⟩, ⟨.polynomial 42, [100, 21], ⟨234, true, (118603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 99, 7, 111, 23, 100, 92], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 95, 104, 112, 109, 22, 33], ⟨467, true, (132789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 67, 109, 112, 107, 13, 87], ⟨169, true, (4977/50000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (4977/50000)⟩, ⟨467, true, (132789/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (118603/1000000)⟩, ⟨125, true, (193183/500000)⟩, ⟨245, true, (183943/500000)⟩, ⟨167, true, (24839/250000)⟩, ⟨157, true, (2459/25000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨169, true, (4977/50000)⟩, ⟨467, true, (132789/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨234, true, (118603/1000000)⟩, ⟨125, true, (193183/500000)⟩, ⟨245, true, (183943/500000)⟩, ⟨167, true, (24839/250000)⟩, ⟨157, true, (2459/25000)⟩, ⟨279, true, (140029/1000000)⟩, ⟨456, true, (90943/500000)⟩, ⟨369, true, (19817/200000)⟩, ⟨149, true, (4903/50000)⟩, ⟨48, true, (129447/1000000)⟩, ⟨139, true, (56757/500000)⟩, ⟨129, true, (98449/1000000)⟩, ⟨489, true, (106117/1000000)⟩, ⟨148, true, (110967/1000000)⟩, ⟨269, true, (35423/250000)⟩, ⟨569, true, (155449/500000)⟩, ⟨247, true, (317931/1000000)⟩, ⟨13, true, (319969/1000000)⟩, ⟨124, true, (698603/1000000)⟩, ⟨127, true, (97503/500000)⟩, ⟨56, false, (29831/50000)⟩, ⟨16, true, (133969/1000000)⟩, ⟨58, true, (389001/1000000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (155801/250000)⟩, ⟨357, true, (5653/40000)⟩, ⟨356, true, (166333/1000000)⟩, ⟨358, false, (27519467703/55000000000)⟩, ⟨349, false, (161267481/195312500)⟩, ⟨128, false, (2307543830467/2750000000000)⟩, ⟨259, false, (375777/500000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (1286265321/1953125000)⟩, ⟨35, false, (13674/15625)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨25, false, (68854540029/100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12427343149/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 27, 28, 29, 33, 34, 60, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 28, 70, 73, 69, 13, 49], ⟨179, true, (4759/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [43, 55, 25, 75, 13, 57, 17], ⟨468, true, (25171/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [25, 50, 70, 72, 14, 54, 0], ⟨478, true, (99879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [40, 13, 20, 69, 79, 23, 72], ⟨16, true, (13579/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [40, 13, 65, 67, 49, 45], ⟨56, false, (596617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [41, 14, 66, 68, 26, 9], ⟨126, true, (73117/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [41, 56, 28, 25, 68, 17], ⟨479, true, (109251/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 13, 8, 57, 58, 56, 25], ⟨579, true, (31379/250000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (31379/250000)⟩, ⟨479, true, (109251/1000000)⟩, ⟨126, true, (73117/500000)⟩, ⟨56, false, (596617/1000000)⟩, ⟨16, true, (13579/100000)⟩, ⟨478, true, (99879/1000000)⟩, ⟨468, true, (25171/250000)⟩, ⟨179, true, (4759/50000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [34, 55, 1, 9, 29, 2, 22], ⟨127, true, (39139/200000)⟩⟩, ⟨.polynomial 33, [68, 15], ⟨124, true, (349603/500000)⟩⟩, ⟨.polynomial 34, [84, 6, 64], ⟨13, true, (32179/100000)⟩⟩, ⟨.polynomial 35, [85, 78, 13], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 36, [47, 3, 62], ⟨247, false, (73429/125000)⟩⟩, ⟨.polynomial 37, [76, 72, 14], ⟨247, true, (318789/1000000)⟩⟩, ⟨.polynomial 38, [74, 5, 21], ⟨125, true, (77411/200000)⟩⟩, ⟨.polynomial 39, [75, 23, 7], ⟨259, true, (71709/200000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (71709/200000)⟩, ⟨125, true, (77411/200000)⟩, ⟨247, true, (318789/1000000)⟩, ⟨247, false, (73429/125000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (32179/100000)⟩, ⟨124, true, (349603/500000)⟩, ⟨127, true, (39139/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [64, 8, 63], ⟨569, true, (77879/250000)⟩⟩, ⟨.polynomial 6, [7, 78, 80, 2, 53], ⟨126, true, (146409/1000000)⟩⟩, ⟨.polynomial 7, [81, 2, 80, 79, 54], ⟨269, true, (17733/125000)⟩⟩, ⟨.polynomial 43, [22, 34, 81, 75, 50], ⟨248, true, (9341/100000)⟩⟩, ⟨.polynomial 9, [10, 72, 0, 73, 56], ⟨148, true, (13883/125000)⟩⟩, ⟨.polynomial 10, [1, 72, 83, 73, 57], ⟨489, true, (106129/1000000)⟩⟩, ⟨.polynomial 11, [98, 33, 91, 12, 62], ⟨129, true, (3079/31250)⟩⟩, ⟨.polynomial 12, [12, 72, 92, 78, 62], ⟨139, true, (113771/1000000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (113771/1000000)⟩, ⟨129, true, (3079/31250)⟩, ⟨489, true, (106129/1000000)⟩, ⟨148, true, (13883/125000)⟩, ⟨248, true, (9341/100000)⟩, ⟨269, true, (17733/125000)⟩, ⟨126, true, (146409/1000000)⟩, ⟨569, true, (77879/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 14, [12, 76, 49, 80, 54], ⟨48, true, (32383/250000)⟩⟩, ⟨.polynomial 15, [87, 74, 2, 76, 58], ⟨149, true, (9807/100000)⟩⟩, ⟨.polynomial 16, [80, 88, 26, 29, 2, 89, 61], ⟨369, true, (99219/1000000)⟩⟩, ⟨.polynomial 18, [25, 103, 94, 17, 2, 9, 59], ⟨46, true, (55627/500000)⟩⟩, ⟨.polynomial 19, [33, 82, 89, 85, 91, 83, 66], ⟨456, true, (45523/250000)⟩⟩, ⟨.polynomial 21, [88, 3, 76, 19, 10, 79, 56], ⟨279, true, (70073/500000)⟩⟩, ⟨.polynomial 41, [35, 29, 81, 21, 14, 80, 64], ⟨157, true, (19753/200000)⟩⟩, ⟨.polynomial 22, [21, 78, 5, 90, 8, 32, 65], ⟨167, true, (9953/100000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (9953/100000)⟩, ⟨157, true, (19753/200000)⟩, ⟨279, true, (70073/500000)⟩, ⟨456, true, (45523/250000)⟩, ⟨46, true, (55627/500000)⟩, ⟨369, true, (99219/1000000)⟩, ⟨149, true, (9807/100000)⟩, ⟨48, true, (32383/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨167, true, (9953/100000)⟩, ⟨157, true, (19753/200000)⟩, ⟨279, true, (70073/500000)⟩, ⟨456, true, (45523/250000)⟩, ⟨46, true, (55627/500000)⟩, ⟨369, true, (99219/1000000)⟩, ⟨149, true, (9807/100000)⟩, ⟨48, true, (32383/250000)⟩, ⟨139, true, (113771/1000000)⟩, ⟨129, true, (3079/31250)⟩, ⟨489, true, (106129/1000000)⟩, ⟨148, true, (13883/125000)⟩, ⟨269, true, (17733/125000)⟩, ⟨569, true, (77879/250000)⟩, ⟨247, true, (318789/1000000)⟩, ⟨247, false, (73429/125000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (32179/100000)⟩, ⟨124, true, (349603/500000)⟩, ⟨127, true, (39139/200000)⟩, ⟨56, false, (596617/1000000)⟩, ⟨16, true, (13579/100000)⟩, ⟨478, true, (99879/1000000)⟩, ⟨58, true, (389001/1000000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (155801/250000)⟩, ⟨357, true, (5653/40000)⟩, ⟨356, true, (166333/1000000)⟩, ⟨358, false, (27519467703/55000000000)⟩, ⟨349, false, (161267481/195312500)⟩, ⟨128, false, (2307543830467/2750000000000)⟩, ⟨259, false, (375777/500000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨13, false, (1286265321/1953125000)⟩, ⟨35, false, (13674/15625)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12427343149/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18, 19, 20, 21, 22, 23, 27, 28, 29, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [59, 57, 3], ⟨245, true, (92023/250000)⟩⟩, ⟨.polynomial 29, [57, 20, 2], ⟨125, true, (19373/50000)⟩⟩, ⟨.polynomial 42, [63, 17], ⟨234, true, (118791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 62, 7, 74, 19, 63, 55], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 58, 67, 75, 72, 18, 26], ⟨467, true, (132957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 32, 72, 75, 70, 13, 50], ⟨169, true, (99621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 32, 72, 75, 71, 14, 51], ⟨179, true, (95207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 57, 28, 77, 14, 59, 18], ⟨468, true, (100709/1000000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (100709/1000000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨169, true, (99621/1000000)⟩, ⟨467, true, (132957/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨234, true, (118791/1000000)⟩, ⟨125, true, (19373/50000)⟩, ⟨245, true, (92023/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [28, 52, 72, 74, 15, 56, 0], ⟨478, true, (12487/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 14, 21, 71, 81, 26, 74], ⟨16, true, (68093/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [44, 13, 67, 69, 28, 8], ⟨126, true, (146463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [44, 57, 30, 25, 69, 17], ⟨479, true, (109351/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 12, 7, 58, 59, 57, 25], ⟨579, true, (15701/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [37, 56, 1, 8, 31, 2, 22], ⟨127, true, (39177/200000)⟩⟩, ⟨.polynomial 33, [69, 14], ⟨124, true, (34969/50000)⟩⟩, ⟨.polynomial 34, [85, 5, 65], ⟨13, true, (161093/500000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (161093/500000)⟩, ⟨124, true, (34969/50000)⟩, ⟨127, true, (39177/200000)⟩, ⟨579, true, (15701/125000)⟩, ⟨479, true, (109351/1000000)⟩, ⟨126, true, (146463/1000000)⟩, ⟨16, true, (68093/500000)⟩, ⟨478, true, (12487/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 35, [86, 79, 12], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 36, [50, 3, 63], ⟨247, false, (293621/500000)⟩⟩, ⟨.polynomial 37, [77, 73, 13], ⟨247, true, (318957/1000000)⟩⟩, ⟨.polynomial 38, [75, 5, 20], ⟨125, true, (7753/20000)⟩⟩, ⟨.polynomial 39, [76, 22, 7], ⟨259, true, (179377/500000)⟩⟩, ⟨.polynomial 40, [65, 8, 64], ⟨569, true, (38951/125000)⟩⟩, ⟨.polynomial 6, [7, 79, 81, 2, 56], ⟨126, true, (9157/62500)⟩⟩, ⟨.polynomial 7, [82, 2, 81, 80, 57], ⟨269, true, (35473/250000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (35473/250000)⟩, ⟨126, true, (9157/62500)⟩, ⟨569, true, (38951/125000)⟩, ⟨259, true, (179377/500000)⟩, ⟨125, true, (7753/20000)⟩, ⟨247, true, (318957/1000000)⟩, ⟨247, false, (293621/500000)⟩, ⟨38, true, (61593/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [21, 34, 82, 76, 53], ⟨248, true, (23359/250000)⟩⟩, ⟨.polynomial 9, [10, 73, 0, 74, 59], ⟨148, true, (27773/250000)⟩⟩, ⟨.polynomial 10, [1, 73, 84, 74, 60], ⟨489, true, (26533/250000)⟩⟩, ⟨.polynomial 11, [99, 33, 92, 12, 65], ⟨129, true, (98551/1000000)⟩⟩, ⟨.polynomial 12, [12, 73, 93, 79, 65], ⟨139, true, (113827/1000000)⟩⟩, ⟨.polynomial 14, [12, 77, 52, 81, 57], ⟨48, true, (129543/1000000)⟩⟩, ⟨.polynomial 15, [88, 75, 2, 77, 61], ⟨149, true, (98073/1000000)⟩⟩, ⟨.polynomial 16, [81, 89, 25, 28, 2, 90, 64], ⟨369, true, (99257/1000000)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (99257/1000000)⟩, ⟨149, true, (98073/1000000)⟩, ⟨48, true, (129543/1000000)⟩, ⟨139, true, (113827/1000000)⟩, ⟨129, true, (98551/1000000)⟩, ⟨489, true, (26533/250000)⟩, ⟨148, true, (27773/250000)⟩, ⟨248, true, (23359/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨369, true, (99257/1000000)⟩, ⟨149, true, (98073/1000000)⟩, ⟨48, true, (129543/1000000)⟩, ⟨139, true, (113827/1000000)⟩, ⟨129, true, (98551/1000000)⟩, ⟨489, true, (26533/250000)⟩, ⟨148, true, (27773/250000)⟩, ⟨269, true, (35473/250000)⟩, ⟨126, true, (9157/62500)⟩, ⟨569, true, (38951/125000)⟩, ⟨259, true, (179377/500000)⟩, ⟨247, true, (318957/1000000)⟩, ⟨247, false, (293621/500000)⟩, ⟨38, true, (61593/200000)⟩, ⟨13, true, (161093/500000)⟩, ⟨124, true, (34969/50000)⟩, ⟨127, true, (39177/200000)⟩, ⟨16, true, (68093/500000)⟩, ⟨478, true, (12487/125000)⟩, ⟨468, true, (100709/1000000)⟩, ⟨179, true, (95207/1000000)⟩, ⟨467, true, (132957/1000000)⟩, ⟨245, true, (92023/250000)⟩, ⟨56, false, (596617/1000000)⟩, ⟨58, true, (389001/1000000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (155801/250000)⟩, ⟨357, true, (5653/40000)⟩, ⟨356, true, (166333/1000000)⟩, ⟨358, false, (27519467703/55000000000)⟩, ⟨349, false, (161267481/195312500)⟩, ⟨128, false, (2307543830467/2750000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨13, false, (1286265321/1953125000)⟩, ⟨35, false, (13674/15625)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12427343149/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 27, 31, 52, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 18, [19, 72, 63, 15, 2, 8, 31], ⟨46, true, (55647/500000)⟩⟩, ⟨.polynomial 19, [23, 51, 58, 54, 60, 52, 37], ⟨456, true, (182121/1000000)⟩⟩, ⟨.polynomial 21, [57, 3, 45, 17, 9, 48, 28], ⟨279, true, (140177/1000000)⟩⟩, ⟨.polynomial 41, [25, 23, 50, 19, 13, 49, 35], ⟨157, true, (98841/1000000)⟩⟩, ⟨.polynomial 22, [19, 47, 5, 59, 8, 25, 36], ⟨167, true, (99571/1000000)⟩⟩, ⟨.polynomial 27, [64, 62, 3], ⟨245, true, (368121/1000000)⟩⟩, ⟨.polynomial 29, [62, 22, 2], ⟨125, true, (193863/500000)⟩⟩, ⟨.polynomial 42, [68, 19], ⟨234, true, (118843/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (118843/1000000)⟩, ⟨125, true, (193863/500000)⟩, ⟨245, true, (368121/1000000)⟩, ⟨167, true, (99571/1000000)⟩, ⟨157, true, (98841/1000000)⟩, ⟨279, true, (140177/1000000)⟩, ⟨456, true, (182121/1000000)⟩, ⟨46, true, (55647/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 67, 7, 79, 21, 68, 60], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [50, 63, 72, 80, 77, 20, 27], ⟨467, true, (132989/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 38, 77, 80, 75, 13, 55], ⟨169, true, (99639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 38, 77, 80, 76, 14, 56], ⟨179, true, (95213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [51, 62, 29, 82, 14, 64, 18], ⟨468, true, (20143/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 57, 77, 79, 15, 61, 0], ⟨478, true, (49949/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [49, 14, 21, 76, 86, 28, 79], ⟨16, true, (136269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [49, 13, 72, 74, 30, 8], ⟨126, true, (73261/500000)⟩⟩]
def state24 : List Endpoint := [⟨126, true, (73261/500000)⟩, ⟨16, true, (136269/1000000)⟩, ⟨478, true, (49949/500000)⟩, ⟨468, true, (20143/200000)⟩, ⟨179, true, (95213/1000000)⟩, ⟨169, true, (99639/1000000)⟩, ⟨467, true, (132989/1000000)⟩, ⟨368, true, (121973/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [49, 62, 32, 27, 74, 17], ⟨479, true, (109371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 12, 7, 63, 64, 62, 26], ⟨579, true, (62811/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [43, 61, 1, 8, 33, 2, 22], ⟨127, true, (97969/500000)⟩⟩, ⟨.polynomial 33, [74, 14], ⟨124, true, (699421/1000000)⟩⟩, ⟨.polynomial 34, [90, 5, 70], ⟨13, true, (322269/1000000)⟩⟩, ⟨.polynomial 35, [91, 84, 12], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 36, [55, 3, 68], ⟨247, false, (587189/1000000)⟩⟩, ⟨.polynomial 37, [82, 78, 13], ⟨247, true, (318989/1000000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (318989/1000000)⟩, ⟨247, false, (587189/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (322269/1000000)⟩, ⟨124, true, (699421/1000000)⟩, ⟨127, true, (97969/500000)⟩, ⟨579, true, (62811/500000)⟩, ⟨479, true, (109371/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 38, [80, 5, 20], ⟨125, true, (387779/1000000)⟩⟩, ⟨.polynomial 39, [81, 22, 7], ⟨259, true, (358799/1000000)⟩⟩, ⟨.polynomial 40, [70, 8, 69], ⟨569, true, (155811/500000)⟩⟩, ⟨.polynomial 6, [7, 84, 86, 2, 61], ⟨126, true, (29307/200000)⟩⟩, ⟨.polynomial 7, [87, 2, 86, 85, 62], ⟨269, true, (70949/500000)⟩⟩, ⟨.polynomial 43, [21, 34, 87, 81, 59], ⟨248, true, (93443/1000000)⟩⟩, ⟨.polynomial 9, [10, 78, 0, 79, 64], ⟨148, true, (111099/1000000)⟩⟩, ⟨.polynomial 44, [7, 32, 89, 77, 64], ⟨479, true, (54687/500000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (54687/500000)⟩, ⟨148, true, (111099/1000000)⟩, ⟨248, true, (93443/1000000)⟩, ⟨269, true, (70949/500000)⟩, ⟨126, true, (29307/200000)⟩, ⟨569, true, (155811/500000)⟩, ⟨259, true, (358799/1000000)⟩, ⟨125, true, (387779/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨479, true, (54687/500000)⟩, ⟨148, true, (111099/1000000)⟩, ⟨269, true, (70949/500000)⟩, ⟨126, true, (29307/200000)⟩, ⟨569, true, (155811/500000)⟩, ⟨259, true, (358799/1000000)⟩, ⟨247, true, (318989/1000000)⟩, ⟨247, false, (587189/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (322269/1000000)⟩, ⟨124, true, (699421/1000000)⟩, ⟨127, true, (97969/500000)⟩, ⟨16, true, (136269/1000000)⟩, ⟨478, true, (49949/500000)⟩, ⟨468, true, (20143/200000)⟩, ⟨179, true, (95213/1000000)⟩, ⟨169, true, (99639/1000000)⟩, ⟨467, true, (132989/1000000)⟩, ⟨234, true, (118843/1000000)⟩, ⟨245, true, (368121/1000000)⟩, ⟨149, true, (98073/1000000)⟩, ⟨56, false, (596617/1000000)⟩, ⟨58, true, (389001/1000000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (155801/250000)⟩, ⟨357, true, (5653/40000)⟩, ⟨356, true, (166333/1000000)⟩, ⟨358, false, (27519467703/55000000000)⟩, ⟨128, false, (2307543830467/2750000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨13, false, (1286265321/1953125000)⟩, ⟨35, false, (13674/15625)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 24, 26, 33, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 11, [68, 20, 61, 10, 35], ⟨129, true, (24639/250000)⟩⟩, ⟨.polynomial 12, [10, 43, 62, 48, 35], ⟨139, true, (56919/500000)⟩⟩, ⟨.polynomial 14, [10, 47, 24, 50, 29], ⟨48, true, (25909/200000)⟩⟩, ⟨.polynomial 16, [49, 57, 19, 21, 1, 58, 33], ⟨369, true, (49633/500000)⟩⟩, ⟨.polynomial 18, [18, 72, 63, 14, 1, 7, 32], ⟨46, true, (111303/1000000)⟩⟩, ⟨.polynomial 19, [24, 51, 58, 54, 60, 52, 38], ⟨456, true, (1457/8000)⟩⟩, ⟨.polynomial 21, [57, 26, 46, 16, 8, 49, 30], ⟨279, true, (17523/125000)⟩⟩, ⟨.polynomial 41, [26, 22, 51, 18, 12, 50, 36], ⟨157, true, (98857/1000000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (98857/1000000)⟩, ⟨279, true, (17523/125000)⟩, ⟨456, true, (1457/8000)⟩, ⟨46, true, (111303/1000000)⟩, ⟨369, true, (49633/500000)⟩, ⟨48, true, (25909/200000)⟩, ⟨139, true, (56919/500000)⟩, ⟨129, true, (24639/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 22, [18, 48, 28, 59, 7, 25, 37], ⟨167, true, (4979/50000)⟩⟩, ⟨.polynomial 27, [64, 62, 3], ⟨245, true, (589/1600)⟩⟩, ⟨.polynomial 29, [62, 21, 2], ⟨125, true, (77559/200000)⟩⟩, ⟨.polynomial 42, [68, 18], ⟨234, true, (118857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 67, 7, 79, 20, 68, 60], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 63, 72, 80, 77, 19, 26], ⟨467, true, (26599/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 40, 77, 80, 75, 12, 56], ⟨169, true, (99643/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 40, 77, 80, 76, 13, 57], ⟨179, true, (47607/500000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (47607/500000)⟩, ⟨169, true, (99643/1000000)⟩, ⟨467, true, (26599/200000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (118857/1000000)⟩, ⟨125, true, (77559/200000)⟩, ⟨245, true, (589/1600)⟩, ⟨167, true, (4979/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [52, 62, 28, 82, 13, 64, 17], ⟨468, true, (25179/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [38, 58, 77, 79, 14, 62, 0], ⟨478, true, (99899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 14, 20, 76, 86, 27, 79], ⟨16, true, (136287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [50, 13, 72, 74, 29, 8], ⟨126, true, (146537/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [44, 11, 6, 63, 64, 62, 24], ⟨579, true, (15703/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [44, 61, 21, 7, 31, 1, 20], ⟨127, true, (195951/1000000)⟩⟩, ⟨.polynomial 33, [73, 13], ⟨124, true, (69943/100000)⟩⟩, ⟨.polynomial 34, [89, 4, 69], ⟨13, true, (322287/1000000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (322287/1000000)⟩, ⟨124, true, (69943/100000)⟩, ⟨127, true, (195951/1000000)⟩, ⟨579, true, (15703/125000)⟩, ⟨126, true, (146537/1000000)⟩, ⟨16, true, (136287/1000000)⟩, ⟨478, true, (99899/1000000)⟩, ⟨468, true, (25179/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (322287/1000000)⟩, ⟨124, true, (69943/100000)⟩, ⟨127, true, (195951/1000000)⟩, ⟨579, true, (15703/125000)⟩, ⟨478, true, (99899/1000000)⟩, ⟨179, true, (47607/500000)⟩, ⟨169, true, (99643/1000000)⟩, ⟨467, true, (26599/200000)⟩, ⟨368, true, (60987/500000)⟩, ⟨234, true, (118857/1000000)⟩, ⟨245, true, (589/1600)⟩, ⟨279, true, (17523/125000)⟩, ⟨149, true, (98073/1000000)⟩, ⟨146, false, (155801/250000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (43806317617/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (375777/500000)⟩, ⟨123, false, (164640304341/250000000000)⟩, ⟨15, false, (1286265321/1953125000)⟩, ⟨14, false, (188133/250000)⟩, ⟨28, false, (2978388256099/5500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241933218293/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (1709764933/3906250000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 6, 8, 9, 10, 11, 12, 14, 17, 44, 48, 53, 54, 55, 56, 57, 58, 59, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 88, 90, 91, 92] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [42, 39, 8], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 37, [37, 33, 8], ⟨247, true, (63799/200000)⟩⟩, ⟨.polynomial 39, [35, 13, 5], ⟨259, true, (44851/125000)⟩⟩, ⟨.polynomial 40, [26, 6, 25], ⟨569, true, (38953/125000)⟩⟩, ⟨.polynomial 7, [40, 1, 39, 38, 20], ⟨269, true, (1419/10000)⟩⟩, ⟨.polynomial 11, [49, 17, 45, 6, 25], ⟨129, true, (98557/1000000)⟩⟩, ⟨.polynomial 12, [6, 30, 46, 34, 25], ⟨139, true, (113841/1000000)⟩⟩, ⟨.polynomial 16, [34, 42, 13, 16, 0, 43, 22], ⟨369, true, (99269/1000000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (99269/1000000)⟩, ⟨139, true, (113841/1000000)⟩, ⟨129, true, (98557/1000000)⟩, ⟨269, true, (1419/10000)⟩, ⟨569, true, (38953/125000)⟩, ⟨259, true, (44851/125000)⟩, ⟨247, true, (63799/200000)⟩, ⟨38, true, (153987/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [18, 35, 42, 38, 44, 36, 26], ⟨456, true, (91063/500000)⟩⟩, ⟨.polynomial 21, [41, 21, 31, 10, 4, 34, 22], ⟨279, true, (70093/500000)⟩⟩, ⟨.polynomial 41, [20, 15, 36, 12, 7, 35, 24], ⟨157, true, (4943/50000)⟩⟩, ⟨.polynomial 22, [12, 33, 23, 43, 5, 18, 25], ⟨167, true, (99581/1000000)⟩⟩, ⟨.polynomial 29, [45, 14, 1], ⟨125, true, (387811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [34, 44, 52, 56, 54, 11, 17], ⟨467, true, (33249/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [31, 6, 9, 52, 58, 14, 54], ⟨16, true, (136291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [31, 6, 49, 51, 16, 2], ⟨126, true, (146541/1000000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (146541/1000000)⟩, ⟨16, true, (136291/1000000)⟩, ⟨467, true, (33249/250000)⟩, ⟨125, true, (387811/1000000)⟩, ⟨167, true, (99581/1000000)⟩, ⟨157, true, (4943/50000)⟩, ⟨279, true, (70093/500000)⟩, ⟨456, true, (91063/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨126, true, (146541/1000000)⟩, ⟨16, true, (136291/1000000)⟩, ⟨467, true, (33249/250000)⟩, ⟨167, true, (99581/1000000)⟩, ⟨279, true, (70093/500000)⟩, ⟨369, true, (99269/1000000)⟩, ⟨269, true, (1419/10000)⟩, ⟨569, true, (38953/125000)⟩, ⟨38, true, (153987/500000)⟩, ⟨146, false, (155801/250000)⟩, ⟨239, false, (375777/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 4, 6, 8, 11, 12, 15, 29, 33, 40, 41, 42, 43, 45, 49, 51, 53, 54, 55, 56, 58, 60] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 3, 2, 12, 13, 11, 7], ⟨579, true, (201/1600)⟩⟩, ⟨.polynomial 34, [23, 2, 15], ⟨13, true, (322291/1000000)⟩⟩, ⟨.polynomial 45, [21, 2, 16], ⟨123, true, (332541/1000000)⟩⟩, ⟨.polynomial 39, [19, 7, 2], ⟨259, true, (358811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [14, 9, 10, 23, 27, 2, 25], ⟨16, true, (34073/250000)⟩⟩, ⟨.polynomial 34, [27, 0, 19], ⟨13, true, (80573/250000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (80573/250000)⟩, ⟨16, true, (34073/250000)⟩, ⟨259, true, (358811/1000000)⟩, ⟨123, true, (332541/1000000)⟩, ⟨13, true, (322291/1000000)⟩, ⟨579, true, (201/1600)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-80573/250000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-332541/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-358811/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-70093/500000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (80573/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((80573/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (332541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((332541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (358811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((358811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (70093/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((70093/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((123747/1000000),(507967/1000000)), ((61791/500000),(49561/100000)), ((132463/250000),(875101/1000000)), ((212227/500000),(875101/1000000)), ((95503/200000),(875101/1000000)), ((530551/1000000),(876253/1000000)), ((132739/500000),(645383/1000000)), ((123747/1000000),(229307/500000)), ((32971/125000),(21867/31250)), ((185621/500000),(782953/1000000)), ((353121/500000),1), ((32629/250000),(31657/55000)), ((61791/500000),(258151/500000)), ((730453/1000000),1)]

def box0 : Box := [((61867/500000),(50799/100000)), ((61791/500000),(495639/1000000)), ((132463/250000),(875113/1000000)), ((212227/500000),(13674/15625)), ((7461/15625),(13674/15625)), ((66317/125000),(438133/500000)), ((132739/500000),(64543/100000)), ((61867/500000),(458629/1000000)), ((263739/1000000),(139971/200000)), ((37123/100000),(391489/500000)), ((706209/1000000),1), ((130463/1000000),(31657/55000)), ((61791/500000),(20653/40000)), ((182607/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(130463/1000000)⟩, ⟨1,0,false,(50799/100000)⟩, ⟨2,1,false,(495639/1000000)⟩, ⟨3,13,true,(182607/250000)⟩, ⟨4,4,true,(7461/15625)⟩, ⟨4,12,false,(20653/40000)⟩, ⟨5,2,false,(875113/1000000)⟩, ⟨5,10,true,(706209/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((61867/500000),(50799/100000)), ((61791/500000),(495639/1000000)), ((132463/250000),(875113/1000000)), ((212227/500000),(13674/15625)), ((7461/15625),(875113/1000000)), ((66317/125000),(438133/500000)), ((132739/500000),(645397/1000000)), ((123747/1000000),(229307/500000)), ((32971/125000),(349887/500000)), ((185621/500000),(97871/125000)), ((706209/1000000),1), ((130463/1000000),(31657/55000)), ((61791/500000),(20653/40000)), ((182607/250000),1)]
def cutGroup1 : List Cut := [⟨6,7,true,(123747/1000000)⟩, ⟨7,6,false,(645397/1000000)⟩, ⟨8,9,true,(185621/500000)⟩, ⟨9,8,true,(32971/125000)⟩, ⟨10,9,false,(97871/125000)⟩, ⟨11,7,false,(229307/500000)⟩, ⟨12,8,false,(349887/500000)⟩, ⟨13,4,false,(875113/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123747/1000000),(507967/1000000)), ((61791/500000),(49561/100000)), ((132463/250000),(875113/1000000)), ((212227/500000),(875113/1000000)), ((7461/15625),(875113/1000000)), ((530551/1000000),(876253/1000000)), ((132739/500000),(645397/1000000)), ((123747/1000000),(229307/500000)), ((32971/125000),(349887/500000)), ((185621/500000),(97871/125000)), ((706209/1000000),1), ((26099/200000),(31657/55000)), ((61791/500000),(20653/40000)), ((730453/1000000),1)]
def cutGroup2 : List Cut := [⟨14,0,true,(123747/1000000)⟩, ⟨15,5,false,(876253/1000000)⟩, ⟨16,3,false,(875113/1000000)⟩, ⟨17,5,true,(530551/1000000)⟩, ⟨0,11,true,(26099/200000)⟩, ⟨1,0,false,(507967/1000000)⟩, ⟨2,1,false,(49561/100000)⟩, ⟨3,13,true,(730453/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123747/1000000),(507967/1000000)), ((61791/500000),(49561/100000)), ((132463/250000),(875101/1000000)), ((212227/500000),(875113/1000000)), ((95503/200000),(875113/1000000)), ((530551/1000000),(876253/1000000)), ((132739/500000),(645397/1000000)), ((123747/1000000),(229307/500000)), ((32971/125000),(21867/31250)), ((185621/500000),(782953/1000000)), ((353121/500000),1), ((32629/250000),(31657/55000)), ((61791/500000),(258151/500000)), ((730453/1000000),1)]
def cutGroup3 : List Cut := [⟨4,4,true,(95503/200000)⟩, ⟨4,12,false,(258151/500000)⟩, ⟨5,10,true,(706231/1000000)⟩, ⟨10,9,false,(782953/1000000)⟩, ⟨12,8,false,(21867/31250)⟩, ⟨0,11,true,(32629/250000)⟩, ⟨5,2,false,(875101/1000000)⟩, ⟨5,10,true,(353121/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨7,6,false,(645383/1000000)⟩, ⟨13,4,false,(875101/1000000)⟩, ⟨16,3,false,(875101/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact coordinate_bounds p hbox hs hstate32


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmppp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppm
