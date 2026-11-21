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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpppm

/-! The scalar contradiction of the BC/FS route Rpmmpmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (4,7,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) false hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14337255431/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((5912703183/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9580500203/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-3463799849/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-78574008503/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((555133803797/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht6 (by rfl)
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
  exact ht18

def seeds : List Endpoint := [⟨389, false, (69/100)⟩, ⟨369, false, (565222700147/1000000000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨238, false, (23790836983/55000000000)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨29, false, (126530213291/250000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨25, false, (688378904797/1000000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨23, false, (381746851873/1000000000000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (3009691203/31250000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (279/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,6,9) false (565222700147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 6 9 false
              [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((565222700147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (27514972409/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((27514972409/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (82567528327/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((82567528327/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (438209/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438209/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (4615024997047/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((4615024997047/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (751519/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((751519/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438209/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438209/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (13689228649/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((13689228649/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (751519/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((751519/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (23790836983/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((23790836983/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (658520778307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((658520778307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (419545513763/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((419545513763/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (830700700147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((830700700147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (6238504745063/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((6238504745063/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (329259376553/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((329259376553/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875101/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875101/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (414623165267/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((414623165267/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (126530213291/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((126530213291/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (595625338043/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((595625338043/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (688378904797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((688378904797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (34496114087/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((34496114087/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (381746851873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((381746851873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3009691203/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3009691203/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (483991546739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-483991546739/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (243526519993/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-243526519993/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (437705409203/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-437705409203/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (124899/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124899/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (-1,[36, 239]), (1,[39, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (-1,[36, 359]), (1,[39, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (-1,[68, 369]), (1,[69, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (-1,[267, 379]), (1,[279, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,3,4,5⟩
def clause : Clause := [[(-1,[239, 459]), (1,[249, 359]), (-1,[259, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,3,6,7⟩
def clause : Clause := [[(-1,[239, 679]), (-1,[269, 379]), (1,[279, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 3 6 9
def clause : Clause := [[(-1,[36, 579]), (-1,[369, 57]), (1,[69, 357]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 2 3 9
def clause : Clause := [[(-1,[23, 679]), (1,[239, 67]), (-1,[39, 267]), (-1,[29, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 9 0 3 5 6
def clause : Clause := [[(-1,[35, 679]), (1,[356, 79]), (-1,[56, 379]), (-1,[36, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,8,9)
def clause : Clause := [[(1,[238]), (1,[289]), (-1,[239]), (-1,[389])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (-1,[379]), (1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportQuad (9,3,2,0) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(-1,[236, 279]), (1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 5 3 6 7 9
def clause : Clause := [[(1,[367, 259]), (-1,[679, 235]), (-1,[379, 256]), (-1,[369, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [[(-1,[267, 39]), (-1,[679, 23]), (-1,[279, 36]), (1,[269, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨9,2,3,5,8⟩
def clause : Clause := [[(-1,[239, 589]), (-1,[259, 389]), (1,[289, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(1,[237, 789]), (-1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,3,2,0) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 2) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 29], ⟨367, false, (275251/1000000)⟩⟩, ⟨.polynomial 1, [18, 73, 68], ⟨356, false, (503101/1000000)⟩⟩, ⟨.polynomial 2, [19, 73, 68], ⟨357, false, (503101/1000000)⟩⟩, ⟨.polynomial 3, [17, 75, 40], ⟨69, false, (458701/1000000)⟩⟩, ⟨.polynomial 4, [14, 65, 41], ⟨269, false, (379519/1000000)⟩⟩, ⟨.polynomial 5, [61, 57, 40], ⟨245, true, (28231/100000)⟩⟩, ⟨.polynomial 6, [83, 69, 82, 75, 22], ⟨29, true, (13893/125000)⟩⟩, ⟨.polynomial 7, [79, 71, 76, 74, 24], ⟨69, true, (28893/125000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (28893/125000)⟩, ⟨29, true, (13893/125000)⟩, ⟨245, true, (28231/100000)⟩, ⟨269, false, (379519/1000000)⟩, ⟨69, false, (458701/1000000)⟩, ⟨357, false, (503101/1000000)⟩, ⟨356, false, (503101/1000000)⟩, ⟨367, false, (275251/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [67, 61, 66, 62, 12], ⟨234, true, (29457/200000)⟩⟩, ⟨.polynomial 9, [65, 59, 62, 61, 18], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [87, 47, 82, 68, 24], ⟨236, true, (10893/100000)⟩⟩, ⟨.polynomial 11, [81, 54, 80, 55, 29], ⟨389, true, (79883/500000)⟩⟩, ⟨.polynomial 12, [85, 49, 84, 53, 26], ⟨356, true, (243499/1000000)⟩⟩, ⟨.polynomial 13, [4, 44, 66, 57, 16], ⟨248, true, (47379/500000)⟩⟩, ⟨.polynomial 14, [0, 47, 67, 48, 23], ⟨489, true, (10631/100000)⟩⟩, ⟨.polynomial 15, [87, 39, 77, 52, 11], ⟨368, true, (28283/250000)⟩⟩]
def state1 : List Endpoint := [⟨368, true, (28283/250000)⟩, ⟨489, true, (10631/100000)⟩, ⟨248, true, (47379/500000)⟩, ⟨356, true, (243499/1000000)⟩, ⟨389, true, (79883/500000)⟩, ⟨236, true, (10893/100000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (29457/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [5, 41, 65, 53, 11], ⟨367, true, (95061/1000000)⟩⟩, ⟨.polynomial 17, [88, 68, 83, 77, 14], ⟨27, true, (25787/250000)⟩⟩, ⟨.polynomial 18, [78, 43, 67, 54, 17], ⟨279, true, (15711/125000)⟩⟩, ⟨.polynomial 19, [89, 53, 84, 63, 21], ⟨48, true, (103731/1000000)⟩⟩, ⟨.polynomial 20, [79, 5, 67, 64, 20], ⟨248, true, (107867/1000000)⟩⟩, ⟨.polynomial 21, [14, 59, 84, 79, 35], ⟨129, true, (7189/62500)⟩⟩, ⟨.polynomial 22, [80, 55, 72, 65, 29], ⟨359, true, (151167/1000000)⟩⟩, ⟨.polynomial 23, [76, 59, 4, 66, 33], ⟨479, true, (12661/100000)⟩⟩]
def state2 : List Endpoint := [⟨479, true, (12661/100000)⟩, ⟨359, true, (151167/1000000)⟩, ⟨129, true, (7189/62500)⟩, ⟨248, true, (107867/1000000)⟩, ⟨48, true, (103731/1000000)⟩, ⟨279, true, (15711/125000)⟩, ⟨27, true, (25787/250000)⟩, ⟨367, true, (95061/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [82, 49, 14, 60, 25], ⟨279, true, (67883/500000)⟩⟩, ⟨.polynomial 25, [0, 13, 72, 61, 35], ⟨789, true, (14343/125000)⟩⟩, ⟨.polynomial 26, [79, 56, 4, 59, 32], ⟨149, true, (25029/250000)⟩⟩, ⟨.polynomial 27, [6, 19, 12, 102, 80, 89, 31], ⟨46, true, (28343/250000)⟩⟩, ⟨.polynomial 28, [22, 68, 80, 73, 84, 70, 40], ⟨456, true, (42509/250000)⟩⟩, ⟨.polynomial 29, [85, 68, 78, 74, 84, 69, 41], ⟨467, true, (114351/1000000)⟩⟩, ⟨.polynomial 30, [102, 57, 67, 96, 99, 59, 26], ⟨357, true, (216127/1000000)⟩⟩, ⟨.polynomial 31, [108, 56, 100, 80, 24, 14, 41], ⟨67, true, (111449/1000000)⟩⟩]
def state3 : List Endpoint := [⟨67, true, (111449/1000000)⟩, ⟨357, true, (216127/1000000)⟩, ⟨467, true, (114351/1000000)⟩, ⟨456, true, (42509/250000)⟩, ⟨46, true, (28343/250000)⟩, ⟨149, true, (25029/250000)⟩, ⟨789, true, (14343/125000)⟩, ⟨279, true, (67883/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨67, true, (111449/1000000)⟩, ⟨357, true, (216127/1000000)⟩, ⟨467, true, (114351/1000000)⟩, ⟨456, true, (42509/250000)⟩, ⟨46, true, (28343/250000)⟩, ⟨149, true, (25029/250000)⟩, ⟨789, true, (14343/125000)⟩, ⟨279, true, (67883/500000)⟩, ⟨479, true, (12661/100000)⟩, ⟨359, true, (151167/1000000)⟩, ⟨129, true, (7189/62500)⟩, ⟨248, true, (107867/1000000)⟩, ⟨48, true, (103731/1000000)⟩, ⟨27, true, (25787/250000)⟩, ⟨367, true, (95061/1000000)⟩, ⟨368, true, (28283/250000)⟩, ⟨489, true, (10631/100000)⟩, ⟨356, true, (243499/1000000)⟩, ⟨236, true, (10893/100000)⟩, ⟨356, false, (503101/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨238, false, (23790836983/55000000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨29, false, (126530213291/250000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨25, false, (688378904797/1000000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨23, false, (381746851873/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 21, 30, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 70, 71, 72, 75, 76, 78, 79, 80, 81, 83, 84, 85, 88, 89, 90, 91, 94, 95, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 39, 5, 57, 10, 2, 24], ⟨167, true, (49637/500000)⟩⟩, ⟨.polynomial 33, [73, 40, 69, 49, 72, 42, 20], ⟨79, true, (197053/1000000)⟩⟩, ⟨.polynomial 34, [76, 6, 63], ⟨24, true, (74843/250000)⟩⟩, ⟨.polynomial 35, [35, 74, 20], ⟨56, false, (269301/500000)⟩⟩, ⟨.polynomial 36, [75, 4, 18], ⟨37, true, (29951/100000)⟩⟩, ⟨.polynomial 37, [76, 70, 20], ⟨38, true, (74783/250000)⟩⟩, ⟨.polynomial 38, [73, 6, 49], ⟨56, true, (297449/1000000)⟩⟩, ⟨.polynomial 39, [25, 64, 21], ⟨237, true, (296991/1000000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (296991/1000000)⟩, ⟨56, true, (297449/1000000)⟩, ⟨38, true, (74783/250000)⟩, ⟨37, true, (29951/100000)⟩, ⟨56, false, (269301/500000)⟩, ⟨24, true, (74843/250000)⟩, ⟨79, true, (197053/1000000)⟩, ⟨167, true, (49637/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [35, 15, 56], ⟨237, false, (522753/1000000)⟩⟩, ⟨.polynomial 41, [37, 72, 30], ⟨389, false, (614979/1000000)⟩⟩, ⟨.polynomial 42, [71, 69, 13], ⟨245, true, (89009/250000)⟩⟩, ⟨.polynomial 43, [72, 68, 13], ⟨247, true, (300351/1000000)⟩⟩, ⟨.polynomial 44, [26, 60, 51], ⟨369, true, (281061/1000000)⟩⟩, ⟨.polynomial 45, [15, 21, 52], ⟨469, true, (333961/1000000)⟩⟩, ⟨.polynomial 46, [54, 53, 20], ⟨689, true, (37593/125000)⟩⟩, ⟨.polynomial 47, [85, 42], ⟨29, true, (112557/1000000)⟩⟩]
def state5 : List Endpoint := [⟨29, true, (112557/1000000)⟩, ⟨689, true, (37593/125000)⟩, ⟨469, true, (333961/1000000)⟩, ⟨369, true, (281061/1000000)⟩, ⟨247, true, (300351/1000000)⟩, ⟨245, true, (89009/250000)⟩, ⟨389, false, (614979/1000000)⟩, ⟨237, false, (522753/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [58, 12], ⟨59, true, (33027/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 78, 21, 91, 11, 81, 70], ⟨368, true, (60393/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [54, 76, 85, 31, 30, 29, 65], ⟨478, true, (48229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 75, 84, 93, 88, 7, 0], ⟨467, true, (64603/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [52, 37, 13, 91, 90, 3], ⟨69, true, (249931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [53, 38, 14, 92, 53], ⟨356, false, (121163/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [54, 39, 15, 93, 52, 31], ⟨369, false, (221999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 24, 90, 18, 89, 72, 67], ⟨179, true, (56383/500000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (56383/500000)⟩, ⟨369, false, (221999/500000)⟩, ⟨356, false, (121163/250000)⟩, ⟨69, true, (249931/1000000)⟩, ⟨467, true, (64603/500000)⟩, ⟨478, true, (48229/500000)⟩, ⟨368, true, (60393/500000)⟩, ⟨59, true, (33027/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [54, 11, 3, 95, 56, 7], ⟨56, false, (466257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [55, 12, 4, 96, 55], ⟨69, false, (1427/3125)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [56, 13, 5, 97, 102, 89], ⟨236, true, (109161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [57, 14, 6, 98, 99, 36], ⟨356, true, (251733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [58, 15, 7, 99, 40, 81, 44], ⟨468, true, (2453/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [58, 37, 27, 98, 94, 0, 14], ⟨678, true, (117227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [21, 44, 87, 3, 93, 37], ⟨269, true, (18977/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,2, true⟩, [58, 18, 0, 4, 69, 65], ⟨26, false, (4558/15625)⟩⟩]
def state7 : List Endpoint := [⟨26, false, (4558/15625)⟩, ⟨269, true, (18977/125000)⟩, ⟨678, true, (117227/1000000)⟩, ⟨468, true, (2453/25000)⟩, ⟨356, true, (251733/1000000)⟩, ⟨236, true, (109161/1000000)⟩, ⟨69, false, (1427/3125)⟩, ⟨56, false, (466257/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨26, false, (4558/15625)⟩, ⟨269, true, (18977/125000)⟩, ⟨678, true, (117227/1000000)⟩, ⟨356, true, (251733/1000000)⟩, ⟨236, true, (109161/1000000)⟩, ⟨69, false, (1427/3125)⟩, ⟨56, false, (466257/1000000)⟩, ⟨179, true, (56383/500000)⟩, ⟨369, false, (221999/500000)⟩, ⟨356, false, (121163/250000)⟩, ⟨467, true, (64603/500000)⟩, ⟨368, true, (60393/500000)⟩, ⟨29, true, (112557/1000000)⟩, ⟨469, true, (333961/1000000)⟩, ⟨369, true, (281061/1000000)⟩, ⟨245, true, (89009/250000)⟩, ⟨389, false, (614979/1000000)⟩, ⟨237, true, (296991/1000000)⟩, ⟨56, true, (297449/1000000)⟩, ⟨24, true, (74843/250000)⟩, ⟨167, true, (49637/500000)⟩, ⟨67, true, (111449/1000000)⟩, ⟨149, true, (25029/250000)⟩, ⟨789, true, (14343/125000)⟩, ⟨279, true, (67883/500000)⟩, ⟨359, true, (151167/1000000)⟩, ⟨129, true, (7189/62500)⟩, ⟨248, true, (107867/1000000)⟩, ⟨367, true, (95061/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 19, 21, 22, 24, 25, 29, 31, 32, 37, 38, 39, 41, 42, 43, 46, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 71, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [36, 14, 1, 4, 15, 55, 48], ⟨456, true, (24727/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,9, false⟩, [37, 51, 25, 18, 61, 54], ⟨479, true, (32469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [37, 1, 61, 63, 35, 50], ⟨469, false, (39227/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [36, 16, 4, 64, 37, 25], ⟨146, false, (620757/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [12, 47, 54, 32, 66, 5], ⟨279, true, (44291/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 25, 15, 52, 53, 51, 49], ⟨579, true, (24173/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [3, 49, 4, 16, 25, 77, 18], ⟨27, true, (25521/200000)⟩⟩, ⟨.polynomial 49, [76, 46], ⟨58, true, (194503/500000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (194503/500000)⟩, ⟨27, true, (25521/200000)⟩, ⟨579, true, (24173/200000)⟩, ⟨279, true, (44291/250000)⟩, ⟨146, false, (620757/1000000)⟩, ⟨469, false, (39227/62500)⟩, ⟨479, true, (32469/250000)⟩, ⟨456, true, (24727/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [36, 53], ⟨35, true, (694911/1000000)⟩⟩, ⟨.polynomial 50, [30, 52], ⟨39, true, (711299/1000000)⟩⟩, ⟨.polynomial 51, [67, 30], ⟨124, true, (174781/250000)⟩⟩, ⟨.polynomial 52, [79, 75, 22], ⟨38, true, (153393/500000)⟩⟩, ⟨.polynomial 53, [16, 71, 15], ⟨235, true, (226947/500000)⟩⟩, ⟨.polynomial 54, [49, 8, 63], ⟨237, false, (96271/200000)⟩⟩, ⟨.polynomial 5, [75, 73, 13], ⟨245, true, (47977/125000)⟩⟩, ⟨.polynomial 55, [76, 72, 25], ⟨247, true, (157603/500000)⟩⟩]
def state9 : List Endpoint := [⟨247, true, (157603/500000)⟩, ⟨245, true, (47977/125000)⟩, ⟨237, false, (96271/200000)⟩, ⟨235, true, (226947/500000)⟩, ⟨38, true, (153393/500000)⟩, ⟨124, true, (174781/250000)⟩, ⟨39, true, (711299/1000000)⟩, ⟨35, true, (694911/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [74, 11, 10], ⟨259, true, (391029/1000000)⟩⟩, ⟨.polynomial 57, [68, 67, 24], ⟨139, true, (149383/500000)⟩⟩, ⟨.polynomial 58, [63, 12, 61], ⟨569, true, (61373/200000)⟩⟩, ⟨.polynomial 59, [21, 62, 42], ⟨689, true, (324971/1000000)⟩⟩, ⟨.polynomial 60, [92, 76, 90, 46, 51], ⟨29, true, (28791/250000)⟩⟩, ⟨.polynomial 61, [25, 16, 83, 78, 7], ⟨269, true, (8713/50000)⟩⟩, ⟨.polynomial 62, [83, 78, 49, 0, 55], ⟨268, true, (9509/100000)⟩⟩, ⟨.polynomial 63, [14, 77, 11, 78, 64], ⟨358, true, (124141/1000000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (124141/1000000)⟩, ⟨268, true, (9509/100000)⟩, ⟨269, true, (8713/50000)⟩, ⟨29, true, (28791/250000)⟩, ⟨689, true, (324971/1000000)⟩, ⟨569, true, (61373/200000)⟩, ⟨139, true, (149383/500000)⟩, ⟨259, true, (391029/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [12, 77, 14, 78, 65], ⟨389, true, (84933/500000)⟩⟩, ⟨.polynomial 12, [16, 39, 93, 50, 63], ⟨356, true, (252041/1000000)⟩⟩, ⟨.polynomial 14, [53, 74, 86, 75, 61], ⟨489, true, (108077/1000000)⟩⟩, ⟨.polynomial 15, [95, 7, 91, 41, 32], ⟨368, true, (4937/40000)⟩⟩, ⟨.polynomial 19, [16, 77, 20, 82, 57], ⟨48, true, (64673/500000)⟩⟩, ⟨.polynomial 20, [92, 2, 85, 83, 45], ⟨248, true, (121293/1000000)⟩⟩, ⟨.polynomial 21, [9, 12, 95, 92, 68], ⟨129, true, (23823/200000)⟩⟩, ⟨.polynomial 22, [93, 79, 14, 84, 64], ⟨359, true, (22787/125000)⟩⟩]
def state11 : List Endpoint := [⟨359, true, (22787/125000)⟩, ⟨129, true, (23823/200000)⟩, ⟨248, true, (121293/1000000)⟩, ⟨48, true, (64673/500000)⟩, ⟨368, true, (4937/40000)⟩, ⟨489, true, (108077/1000000)⟩, ⟨356, true, (252041/1000000)⟩, ⟨389, true, (84933/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [92, 82, 27, 85, 68], ⟨479, true, (143291/1000000)⟩⟩, ⟨.polynomial 24, [95, 76, 11, 83, 41], ⟨279, true, (90933/500000)⟩⟩, ⟨.polynomial 25, [0, 9, 90, 84, 70], ⟨789, true, (126989/1000000)⟩⟩, ⟨.polynomial 26, [95, 81, 4, 83, 67], ⟨149, true, (50311/500000)⟩⟩, ⟨.polynomial 64, [19, 9, 92, 84, 69], ⟨589, true, (121863/1000000)⟩⟩, ⟨.polynomial 65, [17, 22, 0, 98, 18, 7, 70], ⟨568, true, (197717/1000000)⟩⟩, ⟨.polynomial 66, [81, 25, 88, 97, 52, 96, 70], ⟨367, true, (51229/500000)⟩⟩, ⟨.polynomial 30, [107, 33, 53, 105, 29, 84, 44], ⟨357, true, (226721/1000000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (226721/1000000)⟩, ⟨367, true, (51229/500000)⟩, ⟨568, true, (197717/1000000)⟩, ⟨589, true, (121863/1000000)⟩, ⟨149, true, (50311/500000)⟩, ⟨789, true, (126989/1000000)⟩, ⟨279, true, (90933/500000)⟩, ⟨479, true, (143291/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, true, (226721/1000000)⟩, ⟨367, true, (51229/500000)⟩, ⟨568, true, (197717/1000000)⟩, ⟨149, true, (50311/500000)⟩, ⟨789, true, (126989/1000000)⟩, ⟨279, true, (90933/500000)⟩, ⟨479, true, (143291/1000000)⟩, ⟨359, true, (22787/125000)⟩, ⟨129, true, (23823/200000)⟩, ⟨248, true, (121293/1000000)⟩, ⟨48, true, (64673/500000)⟩, ⟨368, true, (4937/40000)⟩, ⟨489, true, (108077/1000000)⟩, ⟨356, true, (252041/1000000)⟩, ⟨389, true, (84933/500000)⟩, ⟨358, true, (124141/1000000)⟩, ⟨268, true, (9509/100000)⟩, ⟨269, true, (8713/50000)⟩, ⟨29, true, (28791/250000)⟩, ⟨569, true, (61373/200000)⟩, ⟨139, true, (149383/500000)⟩, ⟨247, true, (157603/500000)⟩, ⟨245, true, (47977/125000)⟩, ⟨124, true, (174781/250000)⟩, ⟨39, true, (711299/1000000)⟩, ⟨35, true, (694911/1000000)⟩, ⟨27, true, (25521/200000)⟩, ⟨579, true, (24173/200000)⟩, ⟨26, false, (4558/15625)⟩, ⟨678, true, (117227/1000000)⟩, ⟨56, false, (466257/1000000)⟩, ⟨356, false, (121163/250000)⟩, ⟨467, true, (64603/500000)⟩, ⟨389, false, (614979/1000000)⟩, ⟨56, true, (297449/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 29, 30, 31, 33, 34, 40, 42, 46, 49, 50, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 31, [76, 49, 24, 62, 18, 1, 42], ⟨67, true, (3601/31250)⟩⟩, ⟨.polynomial 32, [24, 50, 4, 63, 9, 33, 40], ⟨167, true, (12803/125000)⟩⟩, ⟨.polynomial 33, [27, 51, 36, 57, 75, 29, 33], ⟨79, true, (213617/1000000)⟩⟩, ⟨.polynomial 67, [31, 33, 67], ⟨25, false, (664969/1000000)⟩⟩, ⟨.polynomial 36, [77, 3, 5], ⟨37, true, (31069/100000)⟩⟩, ⟨.polynomial 37, [78, 74, 16], ⟨38, true, (12377/40000)⟩⟩, ⟨.polynomial 38, [77, 5, 56], ⟨56, true, (18827/62500)⟩⟩, ⟨.polynomial 40, [49, 12, 62], ⟨237, false, (476653/1000000)⟩⟩]
def state13 : List Endpoint := [⟨237, false, (476653/1000000)⟩, ⟨56, true, (18827/62500)⟩, ⟨38, true, (12377/40000)⟩, ⟨37, true, (31069/100000)⟩, ⟨25, false, (664969/1000000)⟩, ⟨79, true, (213617/1000000)⟩, ⟨167, true, (12803/125000)⟩, ⟨67, true, (3601/31250)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [72, 24, 10], ⟨258, true, (385807/1000000)⟩⟩, ⟨.polynomial 69, [25, 26, 45], ⟨689, false, (151767/250000)⟩⟩, ⟨.polynomial 44, [11, 65, 59], ⟨369, true, (144229/500000)⟩⟩, ⟨.polynomial 45, [43, 17, 60], ⟨469, true, (365497/1000000)⟩⟩, ⟨.polynomial 46, [41, 61, 16], ⟨689, true, (5269/15625)⟩⟩, ⟨.polynomial 48, [32, 43], ⟨59, true, (167003/1000000)⟩⟩, ⟨.polynomial 70, [33, 4], ⟨589, true, (24953/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [11, 78, 86, 41, 25, 24, 69], ⟨478, true, (2551/25000)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (2551/25000)⟩, ⟨589, true, (24953/200000)⟩, ⟨59, true, (167003/1000000)⟩, ⟨689, true, (5269/15625)⟩, ⟨469, true, (365497/1000000)⟩, ⟨369, true, (144229/500000)⟩, ⟨689, false, (151767/250000)⟩, ⟨258, true, (385807/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 32, 85, 90, 88, 37, 0], ⟨467, true, (132717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [63, 30, 10, 90, 41, 3], ⟨69, true, (52519/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [64, 31, 11, 91, 64], ⟨356, false, (480869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [65, 32, 12, 92, 63, 26], ⟨369, false, (218549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 20, 91, 15, 90, 40, 71], ⟨179, true, (114867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [65, 10, 3, 94, 67, 7], ⟨56, false, (227279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [66, 11, 4, 95, 66], ⟨69, false, (449243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [67, 12, 5, 96, 99, 90], ⟨236, true, (109989/1000000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (109989/1000000)⟩, ⟨69, false, (449243/1000000)⟩, ⟨56, false, (227279/500000)⟩, ⟨179, true, (114867/1000000)⟩, ⟨369, false, (218549/500000)⟩, ⟨356, false, (480869/1000000)⟩, ⟨69, true, (52519/200000)⟩, ⟨467, true, (132717/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,8, false⟩, [68, 13, 6, 97, 18, 38], ⟨368, true, (126463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 14, 7, 98, 35, 84, 37], ⟨468, true, (26827/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [69, 32, 23, 98, 95, 0, 13], ⟨678, true, (12371/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 77, 26, 98, 37, 81, 1], ⟨478, true, (103363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [20, 29, 90, 4, 95, 33], ⟨269, true, (44343/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [71, 18, 0, 5, 71], ⟨269, false, (22067/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [72, 19, 1, 6, 52, 90, 83], ⟨456, true, (212153/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [73, 20, 2, 7, 22, 46, 16], ⟨568, true, (56167/250000)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (56167/250000)⟩, ⟨456, true, (212153/1000000)⟩, ⟨269, false, (22067/62500)⟩, ⟨269, true, (44343/250000)⟩, ⟨478, true, (103363/1000000)⟩, ⟨678, true, (12371/100000)⟩, ⟨468, true, (26827/250000)⟩, ⟨368, true, (126463/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨568, true, (56167/250000)⟩, ⟨456, true, (212153/1000000)⟩, ⟨269, false, (22067/62500)⟩, ⟨269, true, (44343/250000)⟩, ⟨478, true, (103363/1000000)⟩, ⟨678, true, (12371/100000)⟩, ⟨368, true, (126463/1000000)⟩, ⟨236, true, (109989/1000000)⟩, ⟨69, false, (449243/1000000)⟩, ⟨56, false, (227279/500000)⟩, ⟨179, true, (114867/1000000)⟩, ⟨369, false, (218549/500000)⟩, ⟨356, false, (480869/1000000)⟩, ⟨467, true, (132717/1000000)⟩, ⟨469, true, (365497/1000000)⟩, ⟨369, true, (144229/500000)⟩, ⟨56, true, (18827/62500)⟩, ⟨167, true, (12803/125000)⟩, ⟨67, true, (3601/31250)⟩, ⟨367, true, (51229/500000)⟩, ⟨149, true, (50311/500000)⟩, ⟨789, true, (126989/1000000)⟩, ⟨359, true, (22787/125000)⟩, ⟨129, true, (23823/200000)⟩, ⟨248, true, (121293/1000000)⟩, ⟨489, true, (108077/1000000)⟩, ⟨569, true, (61373/200000)⟩, ⟨35, true, (694911/1000000)⟩, ⟨389, false, (614979/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 20, 21, 25, 30, 31, 33, 35, 36, 39, 40, 41, 44, 51, 57, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [33, 14, 3, 60, 24, 55], ⟨268, true, (9819/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [34, 15, 4, 61, 35, 21], ⟨146, false, (595157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [35, 16, 5, 62, 32, 27], ⟨689, false, (292087/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [14, 46, 52, 22, 64, 6], ⟨279, true, (185399/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 21, 17, 50, 51, 49, 30], ⟨579, true, (63209/500000)⟩⟩, ⟨.polynomial 49, [32, 44], ⟨58, true, (389517/1000000)⟩⟩, ⟨.polynomial 0, [25, 50], ⟨35, true, (175577/250000)⟩⟩, ⟨.polynomial 50, [25, 50], ⟨39, true, (357541/500000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (357541/500000)⟩, ⟨35, true, (175577/250000)⟩, ⟨58, true, (389517/1000000)⟩, ⟨579, true, (63209/500000)⟩, ⟨279, true, (185399/1000000)⟩, ⟨689, false, (292087/500000)⟩, ⟨146, false, (595157/1000000)⟩, ⟨268, true, (9819/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [64, 25], ⟨124, true, (351137/500000)⟩⟩, ⟨.polynomial 71, [77, 72, 8], ⟨28, true, (28419/100000)⟩⟩, ⟨.polynomial 52, [77, 73, 16], ⟨38, true, (312463/1000000)⟩⟩, ⟨.polynomial 54, [47, 7, 60], ⟨237, false, (2957/6250)⟩⟩, ⟨.polynomial 5, [72, 70, 13], ⟨245, true, (398153/1000000)⟩⟩, ⟨.polynomial 55, [73, 69, 26], ⟨247, true, (318717/1000000)⟩⟩, ⟨.polynomial 56, [71, 10, 9], ⟨259, true, (404817/1000000)⟩⟩, ⟨.polynomial 57, [65, 64, 25], ⟨139, true, (300867/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (300867/1000000)⟩, ⟨259, true, (404817/1000000)⟩, ⟨247, true, (318717/1000000)⟩, ⟨245, true, (398153/1000000)⟩, ⟨237, false, (2957/6250)⟩, ⟨38, true, (312463/1000000)⟩, ⟨28, true, (28419/100000)⟩, ⟨124, true, (351137/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [60, 11, 59], ⟨569, true, (156209/500000)⟩⟩, ⟨.polynomial 59, [22, 60, 38], ⟨689, true, (343699/1000000)⟩⟩, ⟨.polynomial 60, [87, 73, 8, 41, 49], ⟨29, true, (117261/1000000)⟩⟩, ⟨.polynomial 61, [26, 15, 80, 75, 7], ⟨269, true, (89759/500000)⟩⟩, ⟨.polynomial 62, [80, 75, 44, 0, 53], ⟨268, true, (98487/1000000)⟩⟩, ⟨.polynomial 63, [14, 74, 10, 75, 62], ⟨358, true, (62913/500000)⟩⟩, ⟨.polynomial 11, [11, 74, 14, 75, 63], ⟨389, true, (85979/500000)⟩⟩, ⟨.polynomial 12, [16, 38, 90, 45, 61], ⟨356, true, (132141/500000)⟩⟩]
def state19 : List Endpoint := [⟨356, true, (132141/500000)⟩, ⟨389, true, (85979/500000)⟩, ⟨358, true, (62913/500000)⟩, ⟨268, true, (98487/1000000)⟩, ⟨269, true, (89759/500000)⟩, ⟨29, true, (117261/1000000)⟩, ⟨689, true, (343699/1000000)⟩, ⟨569, true, (156209/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [48, 71, 83, 72, 59], ⟨489, true, (109887/1000000)⟩⟩, ⟨.polynomial 15, [92, 7, 88, 40, 33], ⟨368, true, (26173/200000)⟩⟩, ⟨.polynomial 16, [33, 69, 82, 41, 28], ⟨367, true, (104951/1000000)⟩⟩, ⟨.polynomial 19, [16, 75, 21, 80, 56], ⟨48, true, (130497/1000000)⟩⟩, ⟨.polynomial 20, [90, 3, 83, 81, 56], ⟨248, true, (121567/1000000)⟩⟩, ⟨.polynomial 21, [10, 13, 93, 90, 67], ⟨129, true, (24033/200000)⟩⟩, ⟨.polynomial 22, [91, 77, 15, 82, 63], ⟨359, true, (186127/1000000)⟩⟩, ⟨.polynomial 23, [90, 80, 27, 83, 67], ⟨479, true, (145959/1000000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (145959/1000000)⟩, ⟨359, true, (186127/1000000)⟩, ⟨129, true, (24033/200000)⟩, ⟨248, true, (121567/1000000)⟩, ⟨48, true, (130497/1000000)⟩, ⟨367, true, (104951/1000000)⟩, ⟨368, true, (26173/200000)⟩, ⟨489, true, (109887/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 24, [93, 75, 12, 81, 43], ⟨279, true, (37171/200000)⟩⟩, ⟨.polynomial 25, [0, 10, 88, 82, 69], ⟨789, true, (16051/125000)⟩⟩, ⟨.polynomial 26, [93, 79, 4, 81, 66], ⟨149, true, (6297/62500)⟩⟩, ⟨.polynomial 30, [102, 30, 50, 100, 27, 79, 43], ⟨357, true, (116959/500000)⟩⟩, ⟨.polynomial 31, [106, 79, 28, 92, 17, 9, 72], ⟨67, true, (931/8000)⟩⟩, ⟨.polynomial 32, [28, 80, 2, 93, 7, 50, 70], ⟨167, true, (6463/62500)⟩⟩, ⟨.polynomial 33, [31, 81, 54, 87, 105, 33, 50], ⟨79, true, (218533/1000000)⟩⟩, ⟨.polynomial 36, [106, 2, 12], ⟨37, true, (157163/500000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (157163/500000)⟩, ⟨79, true, (218533/1000000)⟩, ⟨167, true, (6463/62500)⟩, ⟨67, true, (931/8000)⟩, ⟨357, true, (116959/500000)⟩, ⟨149, true, (6297/62500)⟩, ⟨789, true, (16051/125000)⟩, ⟨279, true, (37171/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨37, true, (157163/500000)⟩, ⟨79, true, (218533/1000000)⟩, ⟨167, true, (6463/62500)⟩, ⟨67, true, (931/8000)⟩, ⟨357, true, (116959/500000)⟩, ⟨149, true, (6297/62500)⟩, ⟨789, true, (16051/125000)⟩, ⟨279, true, (37171/200000)⟩, ⟨479, true, (145959/1000000)⟩, ⟨359, true, (186127/1000000)⟩, ⟨129, true, (24033/200000)⟩, ⟨248, true, (121567/1000000)⟩, ⟨48, true, (130497/1000000)⟩, ⟨367, true, (104951/1000000)⟩, ⟨368, true, (26173/200000)⟩, ⟨489, true, (109887/1000000)⟩, ⟨356, true, (132141/500000)⟩, ⟨358, true, (62913/500000)⟩, ⟨268, true, (98487/1000000)⟩, ⟨569, true, (156209/500000)⟩, ⟨139, true, (300867/1000000)⟩, ⟨247, true, (318717/1000000)⟩, ⟨245, true, (398153/1000000)⟩, ⟨39, true, (357541/500000)⟩, ⟨689, false, (292087/500000)⟩, ⟨568, true, (56167/250000)⟩, ⟨478, true, (103363/1000000)⟩, ⟨678, true, (12371/100000)⟩, ⟨236, true, (109989/1000000)⟩, ⟨56, false, (227279/500000)⟩, ⟨467, true, (132717/1000000)⟩, ⟨389, false, (614979/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 23, 24, 26, 27, 32, 37, 40, 44, 45, 47, 49, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 37, [70, 66, 14], ⟨38, true, (63373/200000)⟩⟩, ⟨.polynomial 38, [69, 4, 48], ⟨56, true, (2419/8000)⟩⟩, ⟨.polynomial 39, [30, 61, 15], ⟨237, true, (15397/50000)⟩⟩, ⟨.polynomial 40, [42, 10, 55], ⟨237, false, (59083/125000)⟩⟩, ⟨.polynomial 68, [65, 22, 29], ⟨258, true, (83231/200000)⟩⟩, ⟨.polynomial 44, [18, 57, 51], ⟨369, true, (290951/1000000)⟩⟩, ⟨.polynomial 45, [36, 14, 52], ⟨469, true, (92919/250000)⟩⟩, ⟨.polynomial 46, [34, 53, 13], ⟨689, true, (172559/500000)⟩⟩]
def state22 : List Endpoint := [⟨689, true, (172559/500000)⟩, ⟨469, true, (92919/250000)⟩, ⟨369, true, (290951/1000000)⟩, ⟨258, true, (83231/200000)⟩, ⟨237, false, (59083/125000)⟩, ⟨237, true, (15397/50000)⟩, ⟨56, true, (2419/8000)⟩, ⟨38, true, (63373/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [8, 50], ⟨78, true, (35017/250000)⟩⟩, ⟨.polynomial 48, [28, 38], ⟨59, true, (86799/500000)⟩⟩, ⟨.polynomial 70, [29, 34], ⟨589, true, (67007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 29, 77, 82, 80, 32, 37], ⟨467, true, (133547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [55, 28, 10, 82, 35, 2], ⟨69, true, (66383/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [56, 29, 11, 83, 56], ⟨356, false, (239863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [57, 30, 12, 84, 55, 23], ⟨369, false, (217803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 19, 83, 15, 82, 35, 63], ⟨179, true, (11509/100000)⟩⟩]
def state23 : List Endpoint := [⟨179, true, (11509/100000)⟩, ⟨369, false, (217803/500000)⟩, ⟨356, false, (239863/500000)⟩, ⟨69, true, (66383/250000)⟩, ⟨467, true, (133547/1000000)⟩, ⟨589, true, (67007/500000)⟩, ⟨59, true, (86799/500000)⟩, ⟨78, true, (35017/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [57, 10, 3, 86, 59, 6], ⟨56, false, (225597/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [58, 11, 4, 87, 58], ⟨69, false, (1787/4000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [59, 12, 5, 88, 91, 82], ⟨236, true, (27567/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [60, 13, 6, 89, 31, 75, 34], ⟨468, true, (108023/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [60, 28, 21, 89, 86, 0, 12], ⟨678, true, (24971/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 68, 24, 89, 33, 72, 1], ⟨478, true, (4153/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 2,9, true⟩, [18, 35, 81, 3, 86, 29], ⟨269, true, (179907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [62, 17, 0, 4, 62], ⟨269, false, (3503/10000)⟩⟩]
def state24 : List Endpoint := [⟨269, false, (3503/10000)⟩, ⟨269, true, (179907/1000000)⟩, ⟨478, true, (4153/40000)⟩, ⟨678, true, (24971/200000)⟩, ⟨468, true, (108023/1000000)⟩, ⟨236, true, (27567/250000)⟩, ⟨69, false, (1787/4000)⟩, ⟨56, false, (225597/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [63, 18, 1, 5, 46, 81, 74], ⟨456, true, (27347/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [64, 19, 2, 6, 20, 42, 14], ⟨568, true, (59857/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [65, 78, 33, 23, 99, 67], ⟨37, false, (510957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [66, 79, 34, 24, 22, 44, 16], ⟨578, true, (165109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [64, 21, 5, 91, 39, 86], ⟨268, true, (98597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [65, 22, 6, 92, 66, 34], ⟨146, false, (592609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [66, 23, 7, 93, 63, 45], ⟨689, false, (290477/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [16, 77, 83, 44, 95, 8], ⟨279, true, (7463/40000)⟩⟩]
def state25 : List Endpoint := [⟨279, true, (7463/40000)⟩, ⟨689, false, (290477/500000)⟩, ⟨146, false, (592609/1000000)⟩, ⟨268, true, (98597/1000000)⟩, ⟨578, true, (165109/1000000)⟩, ⟨37, false, (510957/1000000)⟩, ⟨568, true, (59857/250000)⟩, ⟨456, true, (27347/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨279, true, (7463/40000)⟩, ⟨689, false, (290477/500000)⟩, ⟨146, false, (592609/1000000)⟩, ⟨268, true, (98597/1000000)⟩, ⟨578, true, (165109/1000000)⟩, ⟨37, false, (510957/1000000)⟩, ⟨568, true, (59857/250000)⟩, ⟨456, true, (27347/125000)⟩, ⟨269, false, (3503/10000)⟩, ⟨478, true, (4153/40000)⟩, ⟨678, true, (24971/200000)⟩, ⟨236, true, (27567/250000)⟩, ⟨69, false, (1787/4000)⟩, ⟨56, false, (225597/500000)⟩, ⟨179, true, (11509/100000)⟩, ⟨369, false, (217803/500000)⟩, ⟨356, false, (239863/500000)⟩, ⟨467, true, (133547/1000000)⟩, ⟨78, true, (35017/250000)⟩, ⟨369, true, (290951/1000000)⟩, ⟨56, true, (2419/8000)⟩, ⟨38, true, (63373/200000)⟩, ⟨167, true, (6463/62500)⟩, ⟨67, true, (931/8000)⟩, ⟨789, true, (16051/125000)⟩, ⟨359, true, (186127/1000000)⟩, ⟨129, true, (24033/200000)⟩, ⟨248, true, (121567/1000000)⟩, ⟨367, true, (104951/1000000)⟩, ⟨569, true, (156209/500000)⟩, ⟨389, false, (614979/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 23, 26, 30, 31, 34, 35, 38, 41, 42, 43, 45, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 22, 17, 48, 49, 47, 29], ⟨579, true, (127433/1000000)⟩⟩, ⟨.polynomial 0, [29, 47], ⟨35, true, (704801/1000000)⟩⟩, ⟨.polynomial 50, [25, 47], ⟨39, true, (28649/40000)⟩⟩, ⟨.polynomial 51, [61, 25], ⟨124, true, (351629/500000)⟩⟩, ⟨.polynomial 71, [74, 69, 7], ⟨28, true, (284597/1000000)⟩⟩, ⟨.polynomial 73, [72, 23, 9], ⟨58, true, (398177/1000000)⟩⟩, ⟨.polynomial 54, [44, 6, 57], ⟨237, false, (58993/125000)⟩⟩, ⟨.polynomial 5, [69, 67, 14], ⟨245, true, (50597/125000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (50597/125000)⟩, ⟨237, false, (58993/125000)⟩, ⟨58, true, (398177/1000000)⟩, ⟨28, true, (284597/1000000)⟩, ⟨124, true, (351629/500000)⟩, ⟨39, true, (28649/40000)⟩, ⟨35, true, (704801/1000000)⟩, ⟨579, true, (127433/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [70, 66, 25], ⟨247, true, (319547/1000000)⟩⟩, ⟨.polynomial 56, [68, 9, 8], ⟨259, true, (12719/31250)⟩⟩, ⟨.polynomial 57, [62, 61, 24], ⟨139, true, (30109/100000)⟩⟩, ⟨.polynomial 58, [57, 10, 56], ⟨569, true, (313433/1000000)⟩⟩, ⟨.polynomial 59, [22, 57, 36], ⟨689, true, (346263/1000000)⟩⟩, ⟨.polynomial 60, [84, 70, 8, 39, 46], ⟨29, true, (4707/40000)⟩⟩, ⟨.polynomial 61, [25, 14, 77, 72, 7], ⟨269, true, (3607/20000)⟩⟩, ⟨.polynomial 62, [77, 72, 42, 0, 50], ⟨268, true, (98659/1000000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (98659/1000000)⟩, ⟨269, true, (3607/20000)⟩, ⟨29, true, (4707/40000)⟩, ⟨689, true, (346263/1000000)⟩, ⟨569, true, (313433/1000000)⟩, ⟨139, true, (30109/100000)⟩, ⟨259, true, (12719/31250)⟩, ⟨247, true, (319547/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 63, [14, 71, 37, 72, 59], ⟨358, true, (7923/62500)⟩⟩, ⟨.polynomial 11, [38, 71, 14, 72, 60], ⟨389, true, (173379/1000000)⟩⟩, ⟨.polynomial 12, [16, 37, 87, 43, 58], ⟨356, true, (66923/250000)⟩⟩, ⟨.polynomial 14, [46, 68, 80, 69, 56], ⟨489, true, (27481/250000)⟩⟩, ⟨.polynomial 15, [89, 7, 85, 39, 32], ⟨368, true, (16581/125000)⟩⟩, ⟨.polynomial 16, [32, 66, 79, 40, 29], ⟨367, true, (53259/500000)⟩⟩, ⟨.polynomial 19, [43, 72, 16, 77, 53], ⟨48, true, (5317/40000)⟩⟩, ⟨.polynomial 20, [87, 3, 80, 78, 53], ⟨248, true, (121573/1000000)⟩⟩]
def state28 : List Endpoint := [⟨248, true, (121573/1000000)⟩, ⟨48, true, (5317/40000)⟩, ⟨367, true, (53259/500000)⟩, ⟨368, true, (16581/125000)⟩, ⟨489, true, (27481/250000)⟩, ⟨356, true, (66923/250000)⟩, ⟨389, true, (173379/1000000)⟩, ⟨358, true, (7923/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [10, 13, 90, 87, 64], ⟨129, true, (120347/1000000)⟩⟩, ⟨.polynomial 22, [88, 74, 15, 79, 60], ⟨359, true, (11671/62500)⟩⟩, ⟨.polynomial 23, [87, 77, 26, 80, 64], ⟨479, true, (7317/50000)⟩⟩, ⟨.polynomial 24, [90, 72, 12, 78, 42], ⟨279, true, (186669/1000000)⟩⟩, ⟨.polynomial 25, [0, 10, 85, 79, 66], ⟨789, true, (128947/1000000)⟩⟩, ⟨.polynomial 26, [90, 76, 4, 78, 63], ⟨149, true, (50387/500000)⟩⟩, ⟨.polynomial 74, [88, 27, 75, 102, 2, 99, 35], ⟨269, true, (11329/62500)⟩⟩, ⟨.polynomial 30, [100, 30, 50, 98, 28, 77, 43], ⟨357, true, (236191/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (236191/1000000)⟩, ⟨269, true, (11329/62500)⟩, ⟨149, true, (50387/500000)⟩, ⟨789, true, (128947/1000000)⟩, ⟨279, true, (186669/1000000)⟩, ⟨479, true, (7317/50000)⟩, ⟨359, true, (11671/62500)⟩, ⟨129, true, (120347/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [104, 77, 29, 90, 18, 10, 70], ⟨67, true, (116819/1000000)⟩⟩, ⟨.polynomial 32, [29, 78, 3, 91, 8, 50, 68], ⟨167, true, (103657/1000000)⟩⟩, ⟨.polynomial 33, [32, 79, 54, 85, 103, 33, 50], ⟨79, true, (54989/250000)⟩⟩, ⟨.polynomial 36, [104, 2, 13], ⟨37, true, (316337/1000000)⟩⟩, ⟨.polynomial 37, [105, 101, 15], ⟨38, true, (39831/125000)⟩⟩, ⟨.polynomial 38, [104, 4, 83], ⟨56, true, (302819/1000000)⟩⟩, ⟨.polynomial 39, [49, 96, 16], ⟨237, true, (154893/500000)⟩⟩, ⟨.polynomial 68, [99, 23, 45], ⟨258, true, (431087/1000000)⟩⟩]
def state30 : List Endpoint := [⟨258, true, (431087/1000000)⟩, ⟨237, true, (154893/500000)⟩, ⟨56, true, (302819/1000000)⟩, ⟨38, true, (39831/125000)⟩, ⟨37, true, (316337/1000000)⟩, ⟨79, true, (54989/250000)⟩, ⟨167, true, (103657/1000000)⟩, ⟨67, true, (116819/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨258, true, (431087/1000000)⟩, ⟨237, true, (154893/500000)⟩, ⟨56, true, (302819/1000000)⟩, ⟨38, true, (39831/125000)⟩, ⟨37, true, (316337/1000000)⟩, ⟨79, true, (54989/250000)⟩, ⟨167, true, (103657/1000000)⟩, ⟨67, true, (116819/1000000)⟩, ⟨357, true, (236191/1000000)⟩, ⟨269, true, (11329/62500)⟩, ⟨149, true, (50387/500000)⟩, ⟨789, true, (128947/1000000)⟩, ⟨279, true, (186669/1000000)⟩, ⟨479, true, (7317/50000)⟩, ⟨359, true, (11671/62500)⟩, ⟨129, true, (120347/1000000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨48, true, (5317/40000)⟩, ⟨367, true, (53259/500000)⟩, ⟨489, true, (27481/250000)⟩, ⟨356, true, (66923/250000)⟩, ⟨358, true, (7923/62500)⟩, ⟨268, true, (98659/1000000)⟩, ⟨569, true, (313433/1000000)⟩, ⟨139, true, (30109/100000)⟩, ⟨247, true, (319547/1000000)⟩, ⟨245, true, (50597/125000)⟩, ⟨39, true, (28649/40000)⟩, ⟨689, false, (290477/500000)⟩, ⟨478, true, (4153/40000)⟩, ⟨678, true, (24971/200000)⟩, ⟨56, false, (225597/500000)⟩, ⟨467, true, (133547/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 28, 29, 31, 32, 37, 41, 49, 50, 53, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 44, [18, 53, 47], ⟨369, true, (146259/500000)⟩⟩, ⟨.polynomial 45, [33, 14, 48], ⟨469, true, (372887/1000000)⟩⟩, ⟨.polynomial 46, [32, 49, 13], ⟨689, true, (173401/500000)⟩⟩, ⟨.polynomial 72, [7, 46], ⟨78, true, (35241/250000)⟩⟩, ⟨.polynomial 48, [27, 35], ⟨59, true, (175193/1000000)⟩⟩, ⟨.polynomial 70, [28, 33], ⟨589, true, (33859/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 28, 72, 77, 75, 31, 35], ⟨467, true, (133769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [51, 27, 9, 77, 34, 2], ⟨69, true, (13323/50000)⟩⟩]
def state31 : List Endpoint := [⟨69, true, (13323/50000)⟩, ⟨467, true, (133769/1000000)⟩, ⟨589, true, (33859/250000)⟩, ⟨59, true, (175193/1000000)⟩, ⟨78, true, (35241/250000)⟩, ⟨689, true, (173401/500000)⟩, ⟨469, true, (372887/1000000)⟩, ⟨369, true, (146259/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [52, 28, 10, 78, 52], ⟨356, false, (239641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [53, 29, 11, 79, 51, 23], ⟨369, false, (5439/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 18, 78, 14, 77, 34, 59], ⟨179, true, (57557/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [53, 10, 3, 81, 55, 6], ⟨56, false, (112341/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [54, 11, 4, 82, 54], ⟨69, false, (445183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [55, 12, 5, 83, 86, 78], ⟨236, true, (27611/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [56, 13, 6, 84, 31, 71, 33], ⟨468, true, (108953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [56, 28, 20, 84, 81, 0, 12], ⟨678, true, (125311/1000000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (125311/1000000)⟩, ⟨468, true, (108953/1000000)⟩, ⟨236, true, (27611/250000)⟩, ⟨69, false, (445183/1000000)⟩, ⟨56, false, (112341/250000)⟩, ⟨179, true, (57557/500000)⟩, ⟨369, false, (5439/12500)⟩, ⟨356, false, (239641/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [4, 64, 23, 84, 33, 68, 1], ⟨478, true, (26141/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [57, 16, 26, 3, 57], ⟨269, false, (348557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [58, 17, 27, 4, 44, 76, 69], ⟨456, true, (6939/31250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [59, 18, 28, 5, 19, 40, 13], ⟨568, true, (246493/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [60, 73, 32, 21, 93, 62], ⟨37, false, (510057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [61, 74, 33, 22, 21, 42, 15], ⟨578, true, (21/125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [59, 20, 31, 86, 38, 81], ⟨268, true, (98787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [60, 21, 32, 87, 61, 33], ⟨146, false, (473/800)⟩⟩]
def state33 : List Endpoint := [⟨146, false, (473/800)⟩, ⟨268, true, (98787/1000000)⟩, ⟨578, true, (21/125)⟩, ⟨37, false, (510057/1000000)⟩, ⟨568, true, (246493/1000000)⟩, ⟨456, true, (6939/31250)⟩, ⟨269, false, (348557/1000000)⟩, ⟨478, true, (26141/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [61, 22, 33, 88, 58, 43], ⟨689, false, (28971/50000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [15, 72, 78, 43, 90, 34], ⟨279, true, (187073/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 32, 19, 76, 77, 75, 49], ⟨579, true, (15959/125000)⟩⟩, ⟨.polynomial 0, [45, 75], ⟨35, true, (11037/15625)⟩⟩, ⟨.polynomial 50, [35, 75], ⟨39, true, (716669/1000000)⟩⟩, ⟨.polynomial 51, [89, 35], ⟨124, true, (703507/1000000)⟩⟩, ⟨.polynomial 71, [101, 96, 7], ⟨28, true, (284787/1000000)⟩⟩, ⟨.polynomial 73, [99, 27, 9], ⟨58, true, (100491/250000)⟩⟩]
def state34 : List Endpoint := [⟨58, true, (100491/250000)⟩, ⟨28, true, (284787/1000000)⟩, ⟨124, true, (703507/1000000)⟩, ⟨39, true, (716669/1000000)⟩, ⟨35, true, (11037/15625)⟩, ⟨579, true, (15959/125000)⟩, ⟨279, true, (187073/1000000)⟩, ⟨689, false, (28971/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨58, true, (100491/250000)⟩, ⟨28, true, (284787/1000000)⟩, ⟨124, true, (703507/1000000)⟩, ⟨39, true, (716669/1000000)⟩, ⟨35, true, (11037/15625)⟩, ⟨579, true, (15959/125000)⟩, ⟨279, true, (187073/1000000)⟩, ⟨689, false, (28971/50000)⟩, ⟨268, true, (98787/1000000)⟩, ⟨37, false, (510057/1000000)⟩, ⟨568, true, (246493/1000000)⟩, ⟨456, true, (6939/31250)⟩, ⟨269, false, (348557/1000000)⟩, ⟨478, true, (26141/250000)⟩, ⟨678, true, (125311/1000000)⟩, ⟨236, true, (27611/250000)⟩, ⟨69, false, (445183/1000000)⟩, ⟨56, false, (112341/250000)⟩, ⟨179, true, (57557/500000)⟩, ⟨356, false, (239641/500000)⟩, ⟨467, true, (133769/1000000)⟩, ⟨589, true, (33859/250000)⟩, ⟨369, true, (146259/500000)⟩, ⟨56, true, (302819/1000000)⟩, ⟨38, true, (39831/125000)⟩, ⟨789, true, (128947/1000000)⟩, ⟨359, true, (11671/62500)⟩, ⟨129, true, (120347/1000000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 31, 34, 35, 43, 46, 47, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 5, [60, 58, 11], ⟨245, true, (25503/62500)⟩⟩, ⟨.polynomial 55, [61, 57, 21], ⟨247, true, (319769/1000000)⟩⟩, ⟨.polynomial 75, [60, 10, 12], ⟨258, true, (10957/25000)⟩⟩, ⟨.polynomial 56, [60, 9, 8], ⟨259, true, (81549/200000)⟩⟩, ⟨.polynomial 57, [54, 53, 22], ⟨139, true, (150557/500000)⟩⟩, ⟨.polynomial 58, [49, 10, 48], ⟨569, true, (39209/125000)⟩⟩, ⟨.polynomial 59, [20, 49, 31], ⟨689, true, (173629/500000)⟩⟩, ⟨.polynomial 60, [75, 62, 8, 34, 38], ⟨29, true, (29441/250000)⟩⟩]
def state35 : List Endpoint := [⟨29, true, (29441/250000)⟩, ⟨689, true, (173629/500000)⟩, ⟨569, true, (39209/125000)⟩, ⟨139, true, (150557/500000)⟩, ⟨259, true, (81549/200000)⟩, ⟨258, true, (10957/25000)⟩, ⟨247, true, (319769/1000000)⟩, ⟨245, true, (25503/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 63, [12, 61, 32, 62, 49], ⟨358, true, (127213/1000000)⟩⟩, ⟨.polynomial 11, [33, 61, 12, 62, 50], ⟨389, true, (2718/15625)⟩⟩, ⟨.polynomial 12, [14, 32, 76, 36, 48], ⟨356, true, (134821/500000)⟩⟩, ⟨.polynomial 14, [39, 58, 70, 59, 46], ⟨489, true, (4397/40000)⟩⟩, ⟨.polynomial 15, [78, 5, 74, 34, 28], ⟨368, true, (133651/1000000)⟩⟩, ⟨.polynomial 16, [28, 56, 69, 35, 25], ⟨367, true, (26879/250000)⟩⟩, ⟨.polynomial 19, [38, 62, 14, 67, 43], ⟨48, true, (3349/25000)⟩⟩, ⟨.polynomial 21, [7, 10, 78, 76, 53], ⟨129, true, (120383/1000000)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (120383/1000000)⟩, ⟨48, true, (3349/25000)⟩, ⟨367, true, (26879/250000)⟩, ⟨368, true, (133651/1000000)⟩, ⟨489, true, (4397/40000)⟩, ⟨356, true, (134821/500000)⟩, ⟨389, true, (2718/15625)⟩, ⟨358, true, (127213/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 23, [75, 65, 22, 68, 52], ⟨479, true, (73251/500000)⟩⟩, ⟨.polynomial 76, [78, 38, 13, 7, 47], ⟨359, true, (7527/40000)⟩⟩, ⟨.polynomial 25, [24, 8, 73, 67, 54], ⟨789, true, (129183/1000000)⟩⟩, ⟨.polynomial 26, [78, 64, 3, 66, 51], ⟨149, true, (100779/1000000)⟩⟩, ⟨.polynomial 74, [76, 23, 63, 89, 26, 86, 29], ⟨269, true, (90869/500000)⟩⟩, ⟨.polynomial 30, [87, 26, 43, 85, 24, 65, 37], ⟨357, true, (237493/1000000)⟩⟩, ⟨.polynomial 31, [91, 65, 25, 78, 14, 8, 58], ⟨67, true, (117043/1000000)⟩⟩, ⟨.polynomial 32, [25, 66, 3, 79, 7, 43, 56], ⟨167, true, (2593/25000)⟩⟩]
def state37 : List Endpoint := [⟨167, true, (2593/25000)⟩, ⟨67, true, (117043/1000000)⟩, ⟨357, true, (237493/1000000)⟩, ⟨269, true, (90869/500000)⟩, ⟨149, true, (100779/1000000)⟩, ⟨789, true, (129183/1000000)⟩, ⟨359, true, (7527/40000)⟩, ⟨479, true, (73251/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 33, [28, 67, 47, 73, 90, 29, 43], ⟨79, true, (55149/250000)⟩⟩, ⟨.polynomial 36, [91, 2, 11], ⟨37, true, (317559/1000000)⟩⟩, ⟨.polynomial 37, [92, 88, 13], ⟨38, true, (319651/1000000)⟩⟩, ⟨.polynomial 38, [91, 4, 71], ⟨56, true, (303043/1000000)⟩⟩, ⟨.polynomial 39, [43, 84, 14], ⟨237, true, (3887/12500)⟩⟩, ⟨.polynomial 44, [15, 78, 72], ⟨369, true, (73379/250000)⟩⟩, ⟨.polynomial 45, [50, 13, 73], ⟨469, true, (373271/1000000)⟩⟩, ⟨.polynomial 46, [45, 74, 12], ⟨689, true, (173747/500000)⟩⟩]
def state38 : List Endpoint := [⟨689, true, (173747/500000)⟩, ⟨469, true, (373271/1000000)⟩, ⟨369, true, (73379/250000)⟩, ⟨237, true, (3887/12500)⟩, ⟨56, true, (303043/1000000)⟩, ⟨38, true, (319651/1000000)⟩, ⟨37, true, (317559/1000000)⟩, ⟨79, true, (55149/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 72, [6, 71], ⟨78, true, (35377/250000)⟩⟩, ⟨.polynomial 48, [27, 50], ⟨59, true, (10993/62500)⟩⟩, ⟨.polynomial 70, [28, 41], ⟨589, true, (13601/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 43, 97, 102, 100, 33, 48], ⟨467, true, (66967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [76, 25, 8, 102, 39, 2], ⟨69, true, (266871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [77, 26, 9, 103, 77], ⟨356, false, (239529/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [78, 27, 10, 104, 76, 20], ⟨369, false, (217377/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 17, 103, 13, 102, 34, 84], ⟨179, true, (28779/250000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (28779/250000)⟩, ⟨369, false, (217377/500000)⟩, ⟨356, false, (239529/500000)⟩, ⟨69, true, (266871/1000000)⟩, ⟨467, true, (66967/500000)⟩, ⟨589, true, (13601/100000)⟩, ⟨59, true, (10993/62500)⟩, ⟨78, true, (35377/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨179, true, (28779/250000)⟩, ⟨369, false, (217377/500000)⟩, ⟨356, false, (239529/500000)⟩, ⟨69, true, (266871/1000000)⟩, ⟨467, true, (66967/500000)⟩, ⟨589, true, (13601/100000)⟩, ⟨59, true, (10993/62500)⟩, ⟨78, true, (35377/250000)⟩, ⟨689, true, (173747/500000)⟩, ⟨469, true, (373271/1000000)⟩, ⟨369, true, (73379/250000)⟩, ⟨237, true, (3887/12500)⟩, ⟨56, true, (303043/1000000)⟩, ⟨38, true, (319651/1000000)⟩, ⟨79, true, (55149/250000)⟩, ⟨167, true, (2593/25000)⟩, ⟨67, true, (117043/1000000)⟩, ⟨269, true, (90869/500000)⟩, ⟨149, true, (100779/1000000)⟩, ⟨789, true, (129183/1000000)⟩, ⟨359, true, (7527/40000)⟩, ⟨479, true, (73251/500000)⟩, ⟨129, true, (120383/1000000)⟩, ⟨48, true, (3349/25000)⟩, ⟨367, true, (26879/250000)⟩, ⟨368, true, (133651/1000000)⟩, ⟨489, true, (4397/40000)⟩, ⟨358, true, (127213/1000000)⟩, ⟨569, true, (39209/125000)⟩, ⟨258, true, (10957/25000)⟩, ⟨245, true, (25503/62500)⟩, ⟨279, true, (187073/1000000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 34, 37, 39, 46, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [41, 10, 3, 69, 43, 6], ⟨56, false, (89647/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [42, 11, 4, 70, 42], ⟨69, false, (88837/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [43, 12, 5, 71, 74, 66], ⟨236, true, (27639/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [44, 13, 6, 72, 26, 59, 29], ⟨468, true, (109367/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [44, 25, 18, 72, 69, 0, 12], ⟨678, true, (125509/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 52, 21, 72, 18, 32, 30], ⟨378, true, (6739/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 53, 22, 73, 29, 57, 2], ⟨478, true, (52447/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [46, 17, 24, 4, 46], ⟨269, false, (347447/1000000)⟩⟩]
def state40 : List Endpoint := [⟨269, false, (347447/1000000)⟩, ⟨478, true, (52447/500000)⟩, ⟨378, true, (6739/40000)⟩, ⟨678, true, (125509/1000000)⟩, ⟨468, true, (109367/1000000)⟩, ⟨236, true, (27639/250000)⟩, ⟨69, false, (88837/200000)⟩, ⟨56, false, (89647/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [47, 18, 25, 5, 38, 65, 58], ⟨456, true, (2797/12500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [48, 19, 26, 6, 38, 36, 14], ⟨568, true, (124999/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [49, 62, 41, 21, 82, 51], ⟨37, false, (50961/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [50, 63, 42, 22, 40, 38, 16], ⟨578, true, (169347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [49, 21, 29, 75, 44, 70], ⟨268, true, (24713/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [50, 22, 30, 76, 51, 31], ⟨146, false, (23631/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [51, 23, 31, 77, 48, 40], ⟨689, false, (289443/500000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [16, 61, 67, 39, 79, 32], ⟨279, true, (46833/250000)⟩⟩]
def state41 : List Endpoint := [⟨279, true, (46833/250000)⟩, ⟨689, false, (289443/500000)⟩, ⟨146, false, (23631/40000)⟩, ⟨268, true, (24713/250000)⟩, ⟨578, true, (169347/1000000)⟩, ⟨37, false, (50961/100000)⟩, ⟨568, true, (124999/500000)⟩, ⟨456, true, (2797/12500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 31, 20, 65, 66, 64, 44], ⟨579, true, (63869/500000)⟩⟩, ⟨.polynomial 0, [41, 64], ⟨35, true, (353683/500000)⟩⟩, ⟨.polynomial 50, [34, 64], ⟨39, true, (716893/1000000)⟩⟩, ⟨.polynomial 51, [78, 34], ⟨124, true, (70357/100000)⟩⟩, ⟨.polynomial 71, [90, 85, 7], ⟨28, true, (71213/250000)⟩⟩, ⟨.polynomial 73, [88, 28, 9], ⟨58, true, (80771/200000)⟩⟩, ⟨.polynomial 54, [61, 6, 74], ⟨237, false, (471187/1000000)⟩⟩, ⟨.polynomial 5, [86, 84, 14], ⟨245, true, (2561/6250)⟩⟩]
def state42 : List Endpoint := [⟨245, true, (2561/6250)⟩, ⟨237, false, (471187/1000000)⟩, ⟨58, true, (80771/200000)⟩, ⟨28, true, (71213/250000)⟩, ⟨124, true, (70357/100000)⟩, ⟨39, true, (716893/1000000)⟩, ⟨35, true, (353683/500000)⟩, ⟨579, true, (63869/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [87, 83, 28], ⟨247, true, (159967/500000)⟩⟩, ⟨.polynomial 75, [86, 12, 15], ⟨258, true, (8837/20000)⟩⟩, ⟨.polynomial 56, [86, 10, 9], ⟨259, true, (40807/100000)⟩⟩, ⟨.polynomial 77, [86, 14, 22], ⟨278, true, (317361/1000000)⟩⟩, ⟨.polynomial 57, [81, 80, 28], ⟨139, true, (75279/250000)⟩⟩, ⟨.polynomial 58, [76, 12, 75], ⟨569, true, (156869/500000)⟩⟩, ⟨.polynomial 59, [25, 76, 49], ⟨689, true, (86923/250000)⟩⟩, ⟨.polynomial 60, [102, 89, 10, 53, 66], ⟨29, true, (23557/200000)⟩⟩]
def state43 : List Endpoint := [⟨29, true, (23557/200000)⟩, ⟨689, true, (86923/250000)⟩, ⟨569, true, (156869/500000)⟩, ⟨139, true, (75279/250000)⟩, ⟨278, true, (317361/1000000)⟩, ⟨259, true, (40807/100000)⟩, ⟨258, true, (8837/20000)⟩, ⟨247, true, (159967/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 63, [14, 88, 45, 89, 76], ⟨358, true, (31869/250000)⟩⟩, ⟨.polynomial 11, [46, 88, 14, 89, 77], ⟨389, true, (2723/15625)⟩⟩, ⟨.polynomial 12, [16, 44, 103, 54, 75], ⟨356, true, (67751/250000)⟩⟩, ⟨.polynomial 15, [104, 4, 100, 45, 33], ⟨368, true, (134251/1000000)⟩⟩, ⟨.polynomial 16, [33, 82, 95, 46, 28], ⟨367, true, (27039/250000)⟩⟩, ⟨.polynomial 78, [9, 89, 21, 31, 14], ⟨789, true, (6481/50000)⟩⟩, ⟨.polynomial 19, [51, 89, 16, 94, 71], ⟨48, true, (67249/500000)⟩⟩, ⟨.polynomial 21, [7, 10, 105, 103, 80], ⟨129, true, (120391/1000000)⟩⟩]
def state44 : List Endpoint := [⟨129, true, (120391/1000000)⟩, ⟨48, true, (67249/500000)⟩, ⟨789, true, (6481/50000)⟩, ⟨367, true, (27039/250000)⟩, ⟨368, true, (134251/1000000)⟩, ⟨356, true, (67751/250000)⟩, ⟨389, true, (2723/15625)⟩, ⟨358, true, (31869/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨129, true, (120391/1000000)⟩, ⟨48, true, (67249/500000)⟩, ⟨789, true, (6481/50000)⟩, ⟨367, true, (27039/250000)⟩, ⟨368, true, (134251/1000000)⟩, ⟨356, true, (67751/250000)⟩, ⟨389, true, (2723/15625)⟩, ⟨358, true, (31869/250000)⟩, ⟨29, true, (23557/200000)⟩, ⟨569, true, (156869/500000)⟩, ⟨139, true, (75279/250000)⟩, ⟨259, true, (40807/100000)⟩, ⟨258, true, (8837/20000)⟩, ⟨247, true, (159967/500000)⟩, ⟨245, true, (2561/6250)⟩, ⟨124, true, (70357/100000)⟩, ⟨39, true, (716893/1000000)⟩, ⟨35, true, (353683/500000)⟩, ⟨579, true, (63869/500000)⟩, ⟨279, true, (46833/250000)⟩, ⟨689, false, (289443/500000)⟩, ⟨268, true, (24713/250000)⟩, ⟨37, false, (50961/100000)⟩, ⟨478, true, (52447/500000)⟩, ⟨678, true, (125509/1000000)⟩, ⟨236, true, (27639/250000)⟩, ⟨69, false, (88837/200000)⟩, ⟨56, false, (89647/200000)⟩, ⟨356, false, (239529/500000)⟩, ⟨467, true, (66967/500000)⟩, ⟨589, true, (13601/100000)⟩, ⟨369, true, (73379/250000)⟩, ⟨56, true, (303043/1000000)⟩, ⟨489, true, (4397/40000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 27, 29, 33, 35, 37, 38, 39, 42, 44, 45, 50, 52, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 23, [64, 54, 19, 57, 41], ⟨479, true, (73293/500000)⟩⟩, ⟨.polynomial 76, [67, 31, 12, 7, 37], ⟨359, true, (188843/1000000)⟩⟩, ⟨.polynomial 26, [66, 52, 2, 54, 40], ⟨149, true, (5039/50000)⟩⟩, ⟨.polynomial 74, [64, 19, 51, 77, 22, 74, 25], ⟨269, true, (90993/500000)⟩⟩, ⟨.polynomial 30, [75, 22, 35, 73, 20, 53, 30], ⟨357, true, (29787/125000)⟩⟩, ⟨.polynomial 31, [79, 53, 21, 66, 13, 8, 46], ⟨67, true, (58587/500000)⟩⟩, ⟨.polynomial 32, [21, 54, 3, 67, 6, 35, 45], ⟨167, true, (83/800)⟩⟩, ⟨.polynomial 33, [24, 55, 39, 61, 78, 25, 35], ⟨79, true, (220949/1000000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (220949/1000000)⟩, ⟨167, true, (83/800)⟩, ⟨67, true, (58587/500000)⟩, ⟨357, true, (29787/125000)⟩, ⟨269, true, (90993/500000)⟩, ⟨149, true, (5039/50000)⟩, ⟨359, true, (188843/1000000)⟩, ⟨479, true, (73293/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [79, 2, 11], ⟨37, true, (31833/100000)⟩⟩, ⟨.polynomial 37, [80, 76, 13], ⟨38, true, (320251/1000000)⟩⟩, ⟨.polynomial 38, [79, 4, 59], ⟨56, true, (151587/500000)⟩⟩, ⟨.polynomial 39, [36, 72, 14], ⟨237, true, (9741/31250)⟩⟩, ⟨.polynomial 44, [15, 66, 60], ⟨369, true, (73539/250000)⟩⟩, ⟨.polynomial 45, [42, 12, 61], ⟨469, true, (4669/12500)⟩⟩, ⟨.polynomial 46, [38, 62, 16], ⟨689, true, (348129/1000000)⟩⟩, ⟨.polynomial 72, [6, 59], ⟨78, true, (35463/250000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (35463/250000)⟩, ⟨689, true, (348129/1000000)⟩, ⟨469, true, (4669/12500)⟩, ⟨369, true, (73539/250000)⟩, ⟨237, true, (9741/31250)⟩, ⟨56, true, (151587/500000)⟩, ⟨38, true, (320251/1000000)⟩, ⟨37, true, (31833/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [25, 43], ⟨59, true, (176271/1000000)⟩⟩, ⟨.polynomial 70, [26, 37], ⟨589, true, (68101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 39, 85, 90, 88, 31, 41], ⟨467, true, (134019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [64, 24, 8, 90, 35, 2], ⟨69, true, (33387/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [65, 25, 9, 91, 65], ⟨356, false, (478927/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [66, 26, 10, 92, 64, 19], ⟨369, false, (434559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 17, 91, 13, 90, 32, 72], ⟨179, true, (115117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [66, 10, 3, 94, 68, 6], ⟨56, false, (223759/500000)⟩⟩]
def state47 : List Endpoint := [⟨56, false, (223759/500000)⟩, ⟨179, true, (115117/1000000)⟩, ⟨369, false, (434559/1000000)⟩, ⟨356, false, (478927/1000000)⟩, ⟨69, true, (33387/125000)⟩, ⟨467, true, (134019/1000000)⟩, ⟨589, true, (68101/500000)⟩, ⟨59, true, (176271/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [67, 11, 4, 95, 67], ⟨69, false, (88709/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [68, 12, 5, 96, 99, 91], ⟨236, true, (110627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 13, 6, 97, 27, 84, 59], ⟨468, true, (109589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [69, 26, 19, 97, 94, 0, 12], ⟨678, true, (25129/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 77, 22, 97, 18, 35, 32], ⟨378, true, (33789/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 78, 23, 98, 30, 82, 2], ⟨478, true, (105071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [71, 17, 26, 4, 71], ⟨269, false, (21671/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [72, 18, 27, 5, 45, 90, 83], ⟨456, true, (224709/1000000)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (224709/1000000)⟩, ⟨269, false, (21671/62500)⟩, ⟨478, true, (105071/1000000)⟩, ⟨378, true, (33789/200000)⟩, ⟨678, true, (25129/200000)⟩, ⟨468, true, (109589/1000000)⟩, ⟨236, true, (110627/1000000)⟩, ⟨69, false, (88709/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨456, true, (224709/1000000)⟩, ⟨269, false, (21671/62500)⟩, ⟨478, true, (105071/1000000)⟩, ⟨378, true, (33789/200000)⟩, ⟨678, true, (25129/200000)⟩, ⟨236, true, (110627/1000000)⟩, ⟨69, false, (88709/200000)⟩, ⟨56, false, (223759/500000)⟩, ⟨179, true, (115117/1000000)⟩, ⟨369, false, (434559/1000000)⟩, ⟨356, false, (478927/1000000)⟩, ⟨467, true, (134019/1000000)⟩, ⟨589, true, (68101/500000)⟩, ⟨78, true, (35463/250000)⟩, ⟨469, true, (4669/12500)⟩, ⟨369, true, (73539/250000)⟩, ⟨237, true, (9741/31250)⟩, ⟨56, true, (151587/500000)⟩, ⟨38, true, (320251/1000000)⟩, ⟨167, true, (83/800)⟩, ⟨67, true, (58587/500000)⟩, ⟨269, true, (90993/500000)⟩, ⟨149, true, (5039/50000)⟩, ⟨359, true, (188843/1000000)⟩, ⟨129, true, (120391/1000000)⟩, ⟨789, true, (6481/50000)⟩, ⟨367, true, (27039/250000)⟩, ⟨358, true, (31869/250000)⟩, ⟨569, true, (156869/500000)⟩, ⟨258, true, (8837/20000)⟩, ⟨279, true, (46833/250000)⟩, ⟨489, true, (4397/40000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 32, 34, 35, 39, 41, 44, 51, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [38, 15, 21, 5, 29, 27, 12], ⟨568, true, (251811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [39, 52, 31, 17, 72, 41], ⟨37, false, (127331/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [40, 53, 32, 18, 31, 29, 14], ⟨578, true, (84999/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [39, 17, 24, 65, 35, 60], ⟨268, true, (98887/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [40, 18, 25, 66, 41, 26], ⟨146, false, (590527/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [41, 19, 26, 67, 39, 36], ⟨689, false, (578607/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [15, 51, 57, 32, 69, 27], ⟨279, true, (187469/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 26, 18, 55, 56, 54, 35], ⟨579, true, (127763/1000000)⟩⟩]
def state49 : List Endpoint := [⟨579, true, (127763/1000000)⟩, ⟨279, true, (187469/1000000)⟩, ⟨689, false, (578607/1000000)⟩, ⟨146, false, (590527/1000000)⟩, ⟨268, true, (98887/1000000)⟩, ⟨578, true, (84999/500000)⟩, ⟨37, false, (127331/250000)⟩, ⟨568, true, (251811/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 0, [34, 54], ⟨35, true, (354003/500000)⟩⟩, ⟨.polynomial 50, [29, 54], ⟨39, true, (22407/31250)⟩⟩, ⟨.polynomial 51, [68, 29], ⟨124, true, (1759/2500)⟩⟩, ⟨.polynomial 71, [80, 75, 7], ⟨28, true, (284887/1000000)⟩⟩, ⟨.polynomial 73, [78, 25, 9], ⟨58, true, (8097/20000)⟩⟩, ⟨.polynomial 54, [51, 6, 64], ⟨237, false, (9421/20000)⟩⟩, ⟨.polynomial 5, [76, 74, 14], ⟨245, true, (410709/1000000)⟩⟩, ⟨.polynomial 55, [77, 73, 26], ⟨247, true, (320019/1000000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (320019/1000000)⟩, ⟨245, true, (410709/1000000)⟩, ⟨237, false, (9421/20000)⟩, ⟨58, true, (8097/20000)⟩, ⟨28, true, (284887/1000000)⟩, ⟨124, true, (1759/2500)⟩, ⟨39, true, (22407/31250)⟩, ⟨35, true, (354003/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 75, [76, 12, 15], ⟨258, true, (221849/500000)⟩⟩, ⟨.polynomial 56, [76, 10, 9], ⟨259, true, (51029/125000)⟩⟩, ⟨.polynomial 77, [76, 14, 22], ⟨278, true, (79383/250000)⟩⟩, ⟨.polynomial 57, [71, 70, 27], ⟨139, true, (301117/1000000)⟩⟩, ⟨.polynomial 58, [66, 12, 65], ⟨569, true, (313763/1000000)⟩⟩, ⟨.polynomial 59, [25, 66, 46], ⟨689, true, (69653/200000)⟩⟩, ⟨.polynomial 60, [92, 79, 10, 46, 57], ⟨29, true, (117793/1000000)⟩⟩, ⟨.polynomial 63, [14, 78, 41, 79, 66], ⟨358, true, (63819/500000)⟩⟩]
def state51 : List Endpoint := [⟨358, true, (63819/500000)⟩, ⟨29, true, (117793/1000000)⟩, ⟨689, true, (69653/200000)⟩, ⟨569, true, (313763/1000000)⟩, ⟨139, true, (301117/1000000)⟩, ⟨278, true, (79383/250000)⟩, ⟨259, true, (51029/125000)⟩, ⟨258, true, (221849/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 11, [42, 78, 14, 79, 67], ⟨389, true, (174463/1000000)⟩⟩, ⟨.polynomial 12, [16, 40, 93, 48, 65], ⟨356, true, (5437/20000)⟩⟩, ⟨.polynomial 15, [94, 4, 90, 41, 32], ⟨368, true, (134699/1000000)⟩⟩, ⟨.polynomial 16, [32, 72, 85, 42, 28], ⟨367, true, (108569/1000000)⟩⟩, ⟨.polynomial 78, [9, 79, 21, 31, 14], ⟨789, true, (129927/1000000)⟩⟩, ⟨.polynomial 19, [47, 79, 16, 84, 62], ⟨48, true, (26959/200000)⟩⟩, ⟨.polynomial 21, [7, 10, 95, 93, 70], ⟨129, true, (60197/500000)⟩⟩, ⟨.polynomial 23, [92, 82, 24, 85, 69], ⟨479, true, (14663/100000)⟩⟩]
def state52 : List Endpoint := [⟨479, true, (14663/100000)⟩, ⟨129, true, (60197/500000)⟩, ⟨48, true, (26959/200000)⟩, ⟨789, true, (129927/1000000)⟩, ⟨367, true, (108569/1000000)⟩, ⟨368, true, (134699/1000000)⟩, ⟨356, true, (5437/20000)⟩, ⟨389, true, (174463/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 76, [95, 44, 14, 7, 66], ⟨359, true, (189117/1000000)⟩⟩, ⟨.polynomial 74, [91, 23, 78, 104, 26, 101, 31], ⟨269, true, (182137/1000000)⟩⟩, ⟨.polynomial 31, [105, 79, 24, 92, 11, 6, 72], ⟨67, true, (117257/1000000)⟩⟩, ⟨.polynomial 32, [24, 80, 57, 93, 4, 46, 71], ⟨167, true, (51883/500000)⟩⟩, ⟨.polynomial 33, [27, 81, 53, 87, 104, 28, 46], ⟨79, true, (55291/250000)⟩⟩, ⟨.polynomial 36, [105, 2, 9], ⟨37, true, (159413/500000)⟩⟩, ⟨.polynomial 37, [106, 102, 11], ⟨38, true, (320699/1000000)⟩⟩, ⟨.polynomial 38, [105, 4, 85], ⟨56, true, (303257/1000000)⟩⟩]
def state53 : List Endpoint := [⟨56, true, (303257/1000000)⟩, ⟨38, true, (320699/1000000)⟩, ⟨37, true, (159413/500000)⟩, ⟨79, true, (55291/250000)⟩, ⟨167, true, (51883/500000)⟩, ⟨67, true, (117257/1000000)⟩, ⟨269, true, (182137/1000000)⟩, ⟨359, true, (189117/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨56, true, (303257/1000000)⟩, ⟨38, true, (320699/1000000)⟩, ⟨37, true, (159413/500000)⟩, ⟨79, true, (55291/250000)⟩, ⟨167, true, (51883/500000)⟩, ⟨67, true, (117257/1000000)⟩, ⟨269, true, (182137/1000000)⟩, ⟨359, true, (189117/1000000)⟩, ⟨479, true, (14663/100000)⟩, ⟨129, true, (60197/500000)⟩, ⟨48, true, (26959/200000)⟩, ⟨789, true, (129927/1000000)⟩, ⟨367, true, (108569/1000000)⟩, ⟨368, true, (134699/1000000)⟩, ⟨356, true, (5437/20000)⟩, ⟨358, true, (63819/500000)⟩, ⟨569, true, (313763/1000000)⟩, ⟨139, true, (301117/1000000)⟩, ⟨258, true, (221849/500000)⟩, ⟨247, true, (320019/1000000)⟩, ⟨245, true, (410709/1000000)⟩, ⟨39, true, (22407/31250)⟩, ⟨279, true, (187469/1000000)⟩, ⟨689, false, (578607/1000000)⟩, ⟨268, true, (98887/1000000)⟩, ⟨478, true, (105071/1000000)⟩, ⟨678, true, (25129/200000)⟩, ⟨236, true, (110627/1000000)⟩, ⟨56, false, (223759/500000)⟩, ⟨467, true, (134019/1000000)⟩, ⟨149, true, (5039/50000)⟩, ⟨489, true, (4397/40000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 23, 24, 25, 30, 33, 34, 36, 42, 44, 45, 47, 51, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 39, [27, 57, 12], ⟨237, true, (78049/250000)⟩⟩, ⟨.polynomial 44, [13, 52, 46], ⟨369, true, (294569/1000000)⟩⟩, ⟨.polynomial 45, [31, 10, 47], ⟨469, true, (373649/1000000)⟩⟩, ⟨.polynomial 46, [29, 48, 14], ⟨689, true, (87143/250000)⟩⟩, ⟨.polynomial 72, [6, 45], ⟨78, true, (142073/1000000)⟩⟩, ⟨.polynomial 48, [21, 33], ⟨59, true, (35301/200000)⟩⟩, ⟨.polynomial 70, [22, 29], ⟨589, true, (136299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 31, 70, 75, 73, 26, 32], ⟨467, true, (8379/62500)⟩⟩]
def state54 : List Endpoint := [⟨467, true, (8379/62500)⟩, ⟨589, true, (136299/1000000)⟩, ⟨59, true, (35301/200000)⟩, ⟨78, true, (142073/1000000)⟩, ⟨689, true, (87143/250000)⟩, ⟨469, true, (373649/1000000)⟩, ⟨369, true, (294569/1000000)⟩, ⟨237, true, (78049/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [50, 22, 8, 75, 29, 2], ⟨69, true, (133617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [51, 23, 9, 76, 51], ⟨356, false, (119711/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [52, 24, 10, 77, 50, 17], ⟨369, false, (434451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [51, 9, 2, 78, 53, 5], ⟨56, false, (447057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [52, 10, 3, 79, 52], ⟨69, false, (110783/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [53, 11, 4, 80, 83, 75], ⟨236, true, (110673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [54, 12, 5, 81, 24, 68, 45], ⟨468, true, (21943/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [54, 23, 18, 81, 78, 0, 11], ⟨678, true, (125731/1000000)⟩⟩]
def state55 : List Endpoint := [⟨678, true, (125731/1000000)⟩, ⟨468, true, (21943/200000)⟩, ⟨236, true, (110673/1000000)⟩, ⟨69, false, (110783/250000)⟩, ⟨56, false, (447057/1000000)⟩, ⟨369, false, (434451/1000000)⟩, ⟨356, false, (119711/250000)⟩, ⟨69, true, (133617/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 62, 21, 81, 17, 31, 29], ⟨378, true, (42317/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 63, 22, 82, 27, 67, 2], ⟨478, true, (105171/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [56, 16, 24, 4, 56], ⟨269, false, (346277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [57, 17, 25, 5, 39, 74, 68], ⟨456, true, (225261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [58, 18, 26, 6, 38, 35, 13], ⟨568, true, (252797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [59, 72, 43, 20, 91, 61], ⟨37, false, (509173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [60, 73, 44, 21, 40, 37, 15], ⟨578, true, (42587/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [59, 20, 29, 84, 55, 79], ⟨268, true, (24727/250000)⟩⟩]
def state56 : List Endpoint := [⟨268, true, (24727/250000)⟩, ⟨578, true, (42587/250000)⟩, ⟨37, false, (509173/1000000)⟩, ⟨568, true, (252797/1000000)⟩, ⟨456, true, (225261/1000000)⟩, ⟨269, false, (346277/1000000)⟩, ⟨478, true, (105171/1000000)⟩, ⟨378, true, (42317/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [60, 21, 30, 85, 61, 54], ⟨146, false, (73797/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [61, 22, 31, 86, 59, 56], ⟨689, false, (578437/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [15, 71, 77, 38, 88, 32], ⟨279, true, (46887/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 31, 19, 75, 76, 74, 43], ⟨579, true, (3993/31250)⟩⟩, ⟨.polynomial 0, [40, 74], ⟨35, true, (708419/1000000)⟩⟩, ⟨.polynomial 50, [34, 74], ⟨39, true, (717107/1000000)⟩⟩, ⟨.polynomial 51, [87, 34], ⟨124, true, (10994/15625)⟩⟩, ⟨.polynomial 71, [99, 94, 7], ⟨28, true, (71227/250000)⟩⟩]
def state57 : List Endpoint := [⟨28, true, (71227/250000)⟩, ⟨124, true, (10994/15625)⟩, ⟨39, true, (717107/1000000)⟩, ⟨35, true, (708419/1000000)⟩, ⟨579, true, (3993/31250)⟩, ⟨279, true, (46887/250000)⟩, ⟨689, false, (578437/1000000)⟩, ⟨146, false, (73797/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨28, true, (71227/250000)⟩, ⟨124, true, (10994/15625)⟩, ⟨39, true, (717107/1000000)⟩, ⟨35, true, (708419/1000000)⟩, ⟨579, true, (3993/31250)⟩, ⟨279, true, (46887/250000)⟩, ⟨689, false, (578437/1000000)⟩, ⟨268, true, (24727/250000)⟩, ⟨578, true, (42587/250000)⟩, ⟨37, false, (509173/1000000)⟩, ⟨568, true, (252797/1000000)⟩, ⟨456, true, (225261/1000000)⟩, ⟨269, false, (346277/1000000)⟩, ⟨478, true, (105171/1000000)⟩, ⟨378, true, (42317/250000)⟩, ⟨678, true, (125731/1000000)⟩, ⟨236, true, (110673/1000000)⟩, ⟨69, false, (110783/250000)⟩, ⟨56, false, (447057/1000000)⟩, ⟨356, false, (119711/250000)⟩, ⟨467, true, (8379/62500)⟩, ⟨589, true, (136299/1000000)⟩, ⟨78, true, (142073/1000000)⟩, ⟨369, true, (294569/1000000)⟩, ⟨56, true, (303257/1000000)⟩, ⟨38, true, (320699/1000000)⟩, ⟨359, true, (189117/1000000)⟩, ⟨129, true, (60197/500000)⟩, ⟨789, true, (129927/1000000)⟩, ⟨139, true, (301117/1000000)⟩, ⟨149, true, (5039/50000)⟩, ⟨489, true, (4397/40000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 30, 32, 33, 39, 41, 43, 49, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 73, [65, 22, 8], ⟨58, true, (405421/1000000)⟩⟩, ⟨.polynomial 54, [39, 6, 52], ⟨237, false, (470971/1000000)⟩⟩, ⟨.polynomial 5, [63, 61, 13], ⟨245, true, (411261/1000000)⟩⟩, ⟨.polynomial 55, [64, 60, 23], ⟨247, true, (5001/15625)⟩⟩, ⟨.polynomial 75, [63, 11, 14], ⟨258, true, (88941/200000)⟩⟩, ⟨.polynomial 56, [63, 10, 9], ⟨259, true, (102081/250000)⟩⟩, ⟨.polynomial 77, [63, 13, 21], ⟨278, true, (317639/1000000)⟩⟩, ⟨.polynomial 58, [53, 11, 52], ⟨569, true, (19611/62500)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (19611/62500)⟩, ⟨278, true, (317639/1000000)⟩, ⟨259, true, (102081/250000)⟩, ⟨258, true, (88941/200000)⟩, ⟨247, true, (5001/15625)⟩, ⟨245, true, (411261/1000000)⟩, ⟨237, false, (470971/1000000)⟩, ⟨58, true, (405421/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 59, [23, 53, 36], ⟨689, true, (174329/500000)⟩⟩, ⟨.polynomial 60, [78, 65, 9, 36, 44], ⟨29, true, (117797/1000000)⟩⟩, ⟨.polynomial 63, [13, 64, 35, 65, 53], ⟨358, true, (15969/125000)⟩⟩, ⟨.polynomial 11, [36, 64, 13, 65, 54], ⟨389, true, (174603/1000000)⟩⟩, ⟨.polynomial 12, [15, 35, 79, 38, 52], ⟨356, true, (272379/1000000)⟩⟩, ⟨.polynomial 15, [80, 4, 76, 36, 30], ⟨368, true, (134993/1000000)⟩⟩, ⟨.polynomial 16, [30, 59, 71, 37, 26], ⟨367, true, (27209/250000)⟩⟩, ⟨.polynomial 78, [8, 66, 20, 29, 13], ⟨789, true, (130127/1000000)⟩⟩]
def state59 : List Endpoint := [⟨789, true, (130127/1000000)⟩, ⟨367, true, (27209/250000)⟩, ⟨368, true, (134993/1000000)⟩, ⟨356, true, (272379/1000000)⟩, ⟨389, true, (174603/1000000)⟩, ⟨358, true, (15969/125000)⟩, ⟨29, true, (117797/1000000)⟩, ⟨689, true, (174329/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 19, [41, 66, 15, 70, 49], ⟨48, true, (16873/125000)⟩⟩, ⟨.polynomial 21, [7, 46, 81, 79, 57], ⟨129, true, (24079/200000)⟩⟩, ⟨.polynomial 23, [78, 69, 23, 71, 56], ⟨479, true, (4583/31250)⟩⟩, ⟨.polynomial 76, [81, 40, 13, 7, 53], ⟨359, true, (189277/1000000)⟩⟩, ⟨.polynomial 74, [77, 22, 65, 90, 25, 87, 29], ⟨269, true, (9111/50000)⟩⟩, ⟨.polynomial 31, [91, 66, 23, 78, 11, 6, 59], ⟨67, true, (117309/1000000)⟩⟩, ⟨.polynomial 32, [23, 67, 52, 79, 4, 42, 58], ⟨167, true, (51887/500000)⟩⟩, ⟨.polynomial 33, [26, 68, 47, 74, 90, 27, 42], ⟨79, true, (221301/1000000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (221301/1000000)⟩, ⟨167, true, (51887/500000)⟩, ⟨67, true, (117309/1000000)⟩, ⟨269, true, (9111/50000)⟩, ⟨359, true, (189277/1000000)⟩, ⟨479, true, (4583/31250)⟩, ⟨129, true, (24079/200000)⟩, ⟨48, true, (16873/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 36, [91, 2, 9], ⟨37, true, (63829/200000)⟩⟩, ⟨.polynomial 37, [92, 88, 11], ⟨38, true, (320993/1000000)⟩⟩, ⟨.polynomial 38, [91, 4, 72], ⟨56, true, (303309/1000000)⟩⟩, ⟨.polynomial 39, [43, 84, 12], ⟨237, true, (312509/1000000)⟩⟩, ⟨.polynomial 44, [13, 79, 73], ⟨369, true, (73709/250000)⟩⟩, ⟨.polynomial 45, [49, 10, 74], ⟨469, true, (9343/25000)⟩⟩, ⟨.polynomial 46, [45, 75, 14], ⟨689, true, (174429/500000)⟩⟩, ⟨.polynomial 72, [6, 72], ⟨78, true, (28443/200000)⟩⟩]
def state61 : List Endpoint := [⟨78, true, (28443/200000)⟩, ⟨689, true, (174429/500000)⟩, ⟨469, true, (9343/25000)⟩, ⟨369, true, (73709/250000)⟩, ⟨237, true, (312509/1000000)⟩, ⟨56, true, (303309/1000000)⟩, ⟨38, true, (320993/1000000)⟩, ⟨37, true, (63829/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨78, true, (28443/200000)⟩, ⟨689, true, (174429/500000)⟩, ⟨469, true, (9343/25000)⟩, ⟨369, true, (73709/250000)⟩, ⟨237, true, (312509/1000000)⟩, ⟨56, true, (303309/1000000)⟩, ⟨38, true, (320993/1000000)⟩, ⟨79, true, (221301/1000000)⟩, ⟨167, true, (51887/500000)⟩, ⟨67, true, (117309/1000000)⟩, ⟨269, true, (9111/50000)⟩, ⟨359, true, (189277/1000000)⟩, ⟨479, true, (4583/31250)⟩, ⟨129, true, (24079/200000)⟩, ⟨48, true, (16873/125000)⟩, ⟨789, true, (130127/1000000)⟩, ⟨367, true, (27209/250000)⟩, ⟨368, true, (134993/1000000)⟩, ⟨356, true, (272379/1000000)⟩, ⟨358, true, (15969/125000)⟩, ⟨569, true, (19611/62500)⟩, ⟨258, true, (88941/200000)⟩, ⟨247, true, (5001/15625)⟩, ⟨245, true, (411261/1000000)⟩, ⟨39, true, (717107/1000000)⟩, ⟨279, true, (46887/250000)⟩, ⟨689, false, (578437/1000000)⟩, ⟨268, true, (24727/250000)⟩, ⟨478, true, (105171/1000000)⟩, ⟨56, false, (447057/1000000)⟩, ⟨139, true, (301117/1000000)⟩, ⟨149, true, (5039/50000)⟩, ⟨489, true, (4397/40000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 27, 28, 29, 34, 37, 38, 39, 45, 50, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 48, [20, 29], ⟨59, true, (88327/500000)⟩⟩, ⟨.polynomial 70, [21, 27], ⟨589, true, (34089/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 29, 65, 70, 68, 24, 30], ⟨467, true, (134089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [45, 21, 8, 70, 27, 2], ⟨69, true, (133661/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [46, 22, 9, 71, 46], ⟨356, false, (59849/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [47, 23, 10, 72, 46, 16], ⟨369, false, (86877/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [47, 9, 2, 73, 48, 5], ⟨56, false, (446759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [48, 10, 3, 74, 48], ⟨69, false, (88573/200000)⟩⟩]
def state62 : List Endpoint := [⟨69, false, (88573/200000)⟩, ⟨56, false, (446759/1000000)⟩, ⟨369, false, (86877/200000)⟩, ⟨356, false, (59849/125000)⟩, ⟨69, true, (133661/500000)⟩, ⟨467, true, (134089/1000000)⟩, ⟨589, true, (34089/250000)⟩, ⟨59, true, (88327/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [49, 11, 4, 75, 78, 70], ⟨236, true, (110703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [50, 12, 5, 76, 23, 63, 41], ⟨468, true, (21959/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [50, 22, 17, 76, 73, 0, 11], ⟨678, true, (125787/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 57, 20, 76, 17, 30, 28], ⟨378, true, (33897/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 58, 21, 77, 26, 62, 2], ⟨478, true, (21047/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [52, 16, 23, 4, 52], ⟨269, false, (17299/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [53, 17, 24, 5, 37, 69, 63], ⟨456, true, (112797/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [54, 66, 40, 19, 85, 56], ⟨37, false, (101817/200000)⟩⟩]
def state63 : List Endpoint := [⟨37, false, (101817/200000)⟩, ⟨456, true, (112797/500000)⟩, ⟨269, false, (17299/50000)⟩, ⟨478, true, (21047/200000)⟩, ⟨378, true, (33897/200000)⟩, ⟨678, true, (125787/1000000)⟩, ⟨468, true, (21959/200000)⟩, ⟨236, true, (110703/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 5,8, true⟩, [55, 67, 41, 20, 37, 35, 14], ⟨578, true, (21319/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [54, 19, 27, 78, 50, 73], ⟨268, true, (98919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [55, 20, 28, 79, 56, 49], ⟨146, false, (295147/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 8,9, true⟩, [56, 21, 29, 80, 54, 51], ⟨689, false, (578343/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [14, 65, 71, 36, 82, 30], ⟨279, true, (37519/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 29, 18, 69, 70, 68, 41], ⟨579, true, (63891/500000)⟩⟩, ⟨.polynomial 0, [38, 68], ⟨35, true, (354343/500000)⟩⟩, ⟨.polynomial 50, [32, 68], ⟨39, true, (717159/1000000)⟩⟩]
def state64 : List Endpoint := [⟨39, true, (717159/1000000)⟩, ⟨35, true, (354343/500000)⟩, ⟨579, true, (63891/500000)⟩, ⟨279, true, (37519/200000)⟩, ⟨689, false, (578343/1000000)⟩, ⟨146, false, (295147/500000)⟩, ⟨268, true, (98919/1000000)⟩, ⟨578, true, (21319/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [81, 32], ⟨124, true, (87953/125000)⟩⟩, ⟨.polynomial 71, [93, 88, 7], ⟨28, true, (284919/1000000)⟩⟩, ⟨.polynomial 73, [91, 26, 9], ⟨58, true, (405767/1000000)⟩⟩, ⟨.polynomial 54, [66, 6, 78], ⟨237, false, (117731/250000)⟩⟩, ⟨.polynomial 5, [89, 87, 13], ⟨245, true, (205797/500000)⟩⟩, ⟨.polynomial 55, [90, 86, 26], ⟨247, true, (320089/1000000)⟩⟩, ⟨.polynomial 56, [88, 9, 8], ⟨259, true, (408377/1000000)⟩⟩, ⟨.polynomial 77, [88, 13, 20], ⟨278, true, (158853/500000)⟩⟩]
def state65 : List Endpoint := [⟨278, true, (158853/500000)⟩, ⟨259, true, (408377/1000000)⟩, ⟨247, true, (320089/1000000)⟩, ⟨245, true, (205797/500000)⟩, ⟨237, false, (117731/250000)⟩, ⟨58, true, (405767/1000000)⟩, ⟨28, true, (284919/1000000)⟩, ⟨124, true, (87953/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 58, [78, 10, 77], ⟨569, true, (156891/500000)⟩⟩, ⟨.polynomial 59, [22, 78, 48], ⟨689, true, (174457/500000)⟩⟩, ⟨.polynomial 60, [103, 90, 8, 47, 70], ⟨29, true, (117799/1000000)⟩⟩, ⟨.polynomial 11, [41, 88, 11, 89, 78], ⟨389, true, (21837/125000)⟩⟩, ⟨.polynomial 12, [13, 39, 103, 47, 77], ⟨356, true, (3409/12500)⟩⟩, ⟨.polynomial 15, [104, 3, 100, 40, 29], ⟨368, true, (27037/200000)⟩⟩, ⟨.polynomial 16, [29, 83, 95, 41, 24], ⟨367, true, (109009/1000000)⟩⟩, ⟨.polynomial 78, [7, 90, 18, 27, 11], ⟨789, true, (130257/1000000)⟩⟩]
def state66 : List Endpoint := [⟨789, true, (130257/1000000)⟩, ⟨367, true, (109009/1000000)⟩, ⟨368, true, (27037/200000)⟩, ⟨356, true, (3409/12500)⟩, ⟨389, true, (21837/125000)⟩, ⟨29, true, (117799/1000000)⟩, ⟨689, true, (174457/500000)⟩, ⟨569, true, (156891/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨789, true, (130257/1000000)⟩, ⟨367, true, (109009/1000000)⟩, ⟨368, true, (27037/200000)⟩, ⟨356, true, (3409/12500)⟩, ⟨389, true, (21837/125000)⟩, ⟨29, true, (117799/1000000)⟩, ⟨569, true, (156891/500000)⟩, ⟨259, true, (408377/1000000)⟩, ⟨247, true, (320089/1000000)⟩, ⟨245, true, (205797/500000)⟩, ⟨58, true, (405767/1000000)⟩, ⟨124, true, (87953/125000)⟩, ⟨39, true, (717159/1000000)⟩, ⟨35, true, (354343/500000)⟩, ⟨579, true, (63891/500000)⟩, ⟨279, true, (37519/200000)⟩, ⟨689, false, (578343/1000000)⟩, ⟨268, true, (98919/1000000)⟩, ⟨37, false, (101817/200000)⟩, ⟨478, true, (21047/200000)⟩, ⟨678, true, (125787/1000000)⟩, ⟨236, true, (110703/1000000)⟩, ⟨56, false, (446759/1000000)⟩, ⟨356, false, (59849/125000)⟩, ⟨467, true, (134089/1000000)⟩, ⟨589, true, (34089/250000)⟩, ⟨56, true, (303309/1000000)⟩, ⟨38, true, (320993/1000000)⟩, ⟨139, true, (301117/1000000)⟩, ⟨149, true, (5039/50000)⟩, ⟨489, true, (4397/40000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨49, false, (419545513763/500000000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 22, 24, 27, 29, 31, 33, 35, 37, 38, 45, 46, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 19, [27, 48, 10, 52, 32], ⟨48, true, (135103/1000000)⟩⟩, ⟨.polynomial 21, [6, 29, 63, 61, 40], ⟨129, true, (30099/250000)⟩⟩, ⟨.polynomial 23, [60, 51, 17, 53, 39], ⟨479, true, (146671/1000000)⟩⟩, ⟨.polynomial 76, [63, 28, 10, 7, 36], ⟨359, true, (2959/15625)⟩⟩, ⟨.polynomial 74, [59, 16, 47, 72, 19, 69, 22], ⟨269, true, (18227/100000)⟩⟩, ⟨.polynomial 31, [73, 48, 17, 60, 10, 6, 42], ⟨67, true, (117343/1000000)⟩⟩, ⟨.polynomial 32, [17, 49, 35, 61, 4, 30, 41], ⟨167, true, (51889/500000)⟩⟩, ⟨.polynomial 33, [20, 50, 33, 56, 72, 21, 30], ⟨79, true, (55347/250000)⟩⟩]
def state67 : List Endpoint := [⟨79, true, (55347/250000)⟩, ⟨167, true, (51889/500000)⟩, ⟨67, true, (117343/1000000)⟩, ⟨269, true, (18227/100000)⟩, ⟨359, true, (2959/15625)⟩, ⟨479, true, (146671/1000000)⟩, ⟨129, true, (30099/250000)⟩, ⟨48, true, (135103/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 37, [73, 69, 10], ⟨38, true, (64237/200000)⟩⟩, ⟨.polynomial 38, [72, 3, 53], ⟨56, true, (303343/1000000)⟩⟩, ⟨.polynomial 39, [31, 65, 11], ⟨237, true, (39089/125000)⟩⟩, ⟨.polynomial 44, [12, 60, 54], ⟨369, true, (295009/1000000)⟩⟩, ⟨.polynomial 45, [36, 9, 55], ⟨469, true, (1168/3125)⟩⟩, ⟨.polynomial 46, [33, 56, 13], ⟨689, true, (87261/250000)⟩⟩, ⟨.polynomial 48, [20, 36], ⟨59, true, (44187/250000)⟩⟩, ⟨.polynomial 70, [21, 31], ⟨589, true, (34097/250000)⟩⟩]
def state68 : List Endpoint := [⟨589, true, (34097/250000)⟩, ⟨59, true, (44187/250000)⟩, ⟨689, true, (87261/250000)⟩, ⟨469, true, (1168/3125)⟩, ⟨369, true, (295009/1000000)⟩, ⟨237, true, (39089/125000)⟩, ⟨56, true, (303343/1000000)⟩, ⟨38, true, (64237/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 33, 77, 82, 80, 24, 35], ⟨467, true, (16763/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [57, 20, 7, 82, 29, 2], ⟨69, true, (267377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [58, 21, 8, 83, 57, 14], ⟨369, false, (217171/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [58, 7, 1, 84, 59, 4], ⟨56, false, (223283/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,9, false⟩, [59, 8, 2, 85, 59], ⟨69, false, (110673/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [60, 9, 3, 86, 89, 81], ⟨236, true, (110723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [61, 10, 4, 87, 21, 74, 52], ⟨468, true, (54923/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [61, 20, 15, 87, 84, 0, 9], ⟨678, true, (125823/1000000)⟩⟩]
def state69 : List Endpoint := [⟨678, true, (125823/1000000)⟩, ⟨468, true, (54923/500000)⟩, ⟨236, true, (110723/1000000)⟩, ⟨69, false, (110673/250000)⟩, ⟨56, false, (223283/500000)⟩, ⟨369, false, (217171/500000)⟩, ⟨69, true, (267377/1000000)⟩, ⟨467, true, (16763/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨678, true, (125823/1000000)⟩, ⟨236, true, (110723/1000000)⟩, ⟨69, false, (110673/250000)⟩, ⟨56, false, (223283/500000)⟩, ⟨369, false, (217171/500000)⟩, ⟨467, true, (16763/125000)⟩, ⟨589, true, (34097/250000)⟩, ⟨469, true, (1168/3125)⟩, ⟨369, true, (295009/1000000)⟩, ⟨237, true, (39089/125000)⟩, ⟨38, true, (64237/200000)⟩, ⟨167, true, (51889/500000)⟩, ⟨67, true, (117343/1000000)⟩, ⟨269, true, (18227/100000)⟩, ⟨359, true, (2959/15625)⟩, ⟨129, true, (30099/250000)⟩, ⟨789, true, (130257/1000000)⟩, ⟨367, true, (109009/1000000)⟩, ⟨569, true, (156891/500000)⟩, ⟨245, true, (205797/500000)⟩, ⟨279, true, (37519/200000)⟩, ⟨149, true, (5039/50000)⟩, ⟨248, true, (121573/1000000)⟩, ⟨289, false, (438209/500000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨34, false, (414623165267/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (243526519993/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124899/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 2, 3, 4, 5, 7, 8, 11, 12, 13, 15, 17, 18, 19, 20, 22, 24, 25, 30, 33, 39, 53, 55, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [27, 8, 13, 1, 27], ⟨269, false, (345787/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,5, false⟩, [28, 9, 14, 2, 20, 41, 36], ⟨456, true, (1129/5000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,3, true⟩, [29, 38, 22, 11, 55, 30], ⟨37, false, (509033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [28, 10, 16, 49, 25, 44], ⟨268, true, (49463/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [29, 11, 17, 50, 30, 25], ⟨146, false, (147561/250000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [9, 36, 41, 22, 52, 18], ⟨279, true, (23453/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 17, 11, 40, 41, 39, 24], ⟨579, true, (63893/500000)⟩⟩, ⟨.polynomial 0, [24, 39], ⟨35, true, (708859/1000000)⟩⟩]
def state70 : List Endpoint := [⟨35, true, (708859/1000000)⟩, ⟨579, true, (63893/500000)⟩, ⟨279, true, (23453/125000)⟩, ⟨146, false, (147561/250000)⟩, ⟨268, true, (49463/500000)⟩, ⟨37, false, (509033/1000000)⟩, ⟨456, true, (1129/5000)⟩, ⟨269, false, (345787/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 50, [20, 39], ⟨39, true, (717193/1000000)⟩⟩, ⟨.polynomial 51, [51, 20], ⟨124, true, (175907/250000)⟩⟩, ⟨.polynomial 71, [61, 58, 6], ⟨28, true, (142463/500000)⟩⟩, ⟨.polynomial 54, [38, 5, 47], ⟨237, false, (94179/200000)⟩⟩, ⟨.polynomial 5, [58, 56, 10], ⟨245, true, (2059/5000)⟩⟩, ⟨.polynomial 55, [59, 55, 18], ⟨247, true, (40013/125000)⟩⟩, ⟨.polynomial 56, [57, 8, 7], ⟨259, true, (40841/100000)⟩⟩, ⟨.polynomial 58, [47, 8, 46], ⟨569, true, (156893/500000)⟩⟩]
def state71 : List Endpoint := [⟨569, true, (156893/500000)⟩, ⟨259, true, (40841/100000)⟩, ⟨247, true, (40013/125000)⟩, ⟨245, true, (2059/5000)⟩, ⟨237, false, (94179/200000)⟩, ⟨28, true, (142463/500000)⟩, ⟨124, true, (175907/250000)⟩, ⟨39, true, (717193/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [16, 47, 32], ⟨689, true, (8727/25000)⟩⟩, ⟨.polynomial 60, [69, 58, 6, 32, 41], ⟨29, true, (589/5000)⟩⟩, ⟨.polynomial 11, [28, 56, 9, 57, 48], ⟨389, true, (43689/250000)⟩⟩, ⟨.polynomial 12, [11, 27, 69, 33, 47], ⟨356, true, (13647/50000)⟩⟩, ⟨.polynomial 15, [70, 3, 68, 28, 22], ⟨368, true, (135309/1000000)⟩⟩, ⟨.polynomial 16, [22, 52, 63, 29, 20], ⟨367, true, (54561/500000)⟩⟩, ⟨.polynomial 76, [69, 28, 7, 3, 45], ⟨359, true, (47359/250000)⟩⟩, ⟨.polynomial 74, [65, 14, 54, 76, 17, 73, 20], ⟨269, true, (1823/10000)⟩⟩]
def state72 : List Endpoint := [⟨269, true, (1823/10000)⟩, ⟨359, true, (47359/250000)⟩, ⟨367, true, (54561/500000)⟩, ⟨368, true, (135309/1000000)⟩, ⟨356, true, (13647/50000)⟩, ⟨389, true, (43689/250000)⟩, ⟨29, true, (589/5000)⟩, ⟨689, true, (8727/25000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨269, true, (1823/10000)⟩, ⟨359, true, (47359/250000)⟩, ⟨367, true, (54561/500000)⟩, ⟨368, true, (135309/1000000)⟩, ⟨356, true, (13647/50000)⟩, ⟨29, true, (589/5000)⟩, ⟨569, true, (156893/500000)⟩, ⟨259, true, (40841/100000)⟩, ⟨247, true, (40013/125000)⟩, ⟨245, true, (2059/5000)⟩, ⟨237, false, (94179/200000)⟩, ⟨28, true, (142463/500000)⟩, ⟨124, true, (175907/250000)⟩, ⟨39, true, (717193/1000000)⟩, ⟨35, true, (708859/1000000)⟩, ⟨579, true, (63893/500000)⟩, ⟨236, true, (110723/1000000)⟩, ⟨69, false, (110673/250000)⟩, ⟨56, false, (223283/500000)⟩, ⟨369, true, (295009/1000000)⟩, ⟨239, false, (751519/1000000)⟩, ⟨39, false, (830700700147/1000000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 25, 26, 27, 32, 51, 52, 53, 55, 56, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 30, [37, 15, 19, 36, 13, 24, 17], ⟨357, true, (119743/500000)⟩⟩, ⟨.polynomial 31, [40, 24, 14, 30, 6, 3, 21], ⟨67, true, (23473/200000)⟩⟩, ⟨.polynomial 37, [39, 37, 5], ⟨38, true, (321309/1000000)⟩⟩, ⟨.polynomial 38, [39, 1, 27], ⟨56, true, (60673/200000)⟩⟩, ⟨.polynomial 79, [20, 35, 8], ⟨235, true, (476663/1000000)⟩⟩, ⟨.polynomial 39, [15, 34, 7], ⟨236, false, (268773/1000000)⟩⟩, ⟨.polynomial 39, [22, 35, 8], ⟨237, true, (62569/200000)⟩⟩, ⟨.polynomial 44, [9, 32, 30], ⟨369, true, (147561/500000)⟩⟩]
def state73 : List Endpoint := [⟨369, true, (147561/500000)⟩, ⟨237, true, (62569/200000)⟩, ⟨236, false, (268773/1000000)⟩, ⟨235, true, (476663/1000000)⟩, ⟨56, true, (60673/200000)⟩, ⟨38, true, (321309/1000000)⟩, ⟨67, true, (23473/200000)⟩, ⟨357, true, (119743/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 48, [14, 26], ⟨59, true, (17681/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [31, 13, 5, 46, 22, 0], ⟨69, true, (133707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [32, 14, 6, 47, 31, 11], ⟨369, false, (86863/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [32, 3, 1, 48, 50, 45], ⟨236, true, (22147/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [33, 4, 2, 49, 26, 13], ⟨356, true, (273043/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,6), 7, 2,9, true⟩, [2, 36, 38, 15, 47, 13], ⟨279, true, (93821/500000)⟩⟩]
def state74 : List Endpoint := [⟨279, true, (93821/500000)⟩, ⟨356, true, (273043/1000000)⟩, ⟨236, true, (22147/200000)⟩, ⟨369, false, (86863/200000)⟩, ⟨69, true, (133707/500000)⟩, ⟨59, true, (17681/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-321309/1000000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-708859/1000000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-717193/1000000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-476663/1000000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-175907/250000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-40841/100000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-22147/200000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((268773/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-273043/1000000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-1823/10000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-62569/200000),[])]
def factor15 : Polynomial := [(-1,[2, 9]), (1,[1, 9]), ((94179/200000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-119743/500000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93821/500000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-40013/125000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation30
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,2,6,5) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (-1,[4, 7]), (1,[0, 4]), (1,[6]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,4,5,7) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 9]), (-1,[1, 9]), (-1,[8])]
def factor33 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-142463/500000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [((2941/5000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor36 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (321309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((321309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (708859/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((708859/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (717193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((717193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (476663/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((476663/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨124, true, (175907/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((175907/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (40841/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((40841/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (22147/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((22147/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (268773/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((268773/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (273043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((273043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (1823/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((1823/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (62569/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((62569/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, false, (94179/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,7)) ≤ (((94179/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (119743/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((119743/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93821/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (40013/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((40013/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation30.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,6,5) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,4,5,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨28, true, (142463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((142463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (2059/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((2059/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((133577/500000),(181001/500000)), ((76433/500000),(176729/1000000)), ((423433/500000),(870729/1000000)), ((665501/1000000),(849209/1000000)), ((704429/1000000),(807011/1000000)), ((780679/1000000),(875527/1000000)), ((339183/1000000),(220153/500000)), ((214973/1000000),(324217/1000000)), ((38903/125000),(145861/250000)), ((496643/1000000),(354469/500000)), ((239077/250000),1), ((312229/1000000),(365283/1000000)), ((296019/1000000),(38297/100000)), ((483379/500000),1)]

def box0 : Box := [((123747/1000000),(220051/500000)), ((61791/500000),(181101/1000000)), ((408791/500000),(875101/1000000)), ((212227/500000),(875101/1000000)), ((95503/200000),(875101/1000000)), ((530551/1000000),(876253/1000000)), ((132739/500000),(645383/1000000)), ((123747/1000000),(229307/500000)), ((32971/125000),(21867/31250)), ((185621/500000),(782953/1000000)), ((353121/500000),1), ((155683/1000000),(31657/55000)), ((61791/500000),(258151/500000)), ((870291/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(155683/1000000)⟩, ⟨1,2,true,(537233/1000000)⟩, ⟨2,0,false,(220051/500000)⟩, ⟨2,2,true,(745563/1000000)⟩, ⟨2,13,true,(870291/1000000)⟩, ⟨3,1,false,(199219/500000)⟩, ⟨4,1,false,(181101/1000000)⟩, ⟨4,2,true,(408791/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123747/1000000),(220051/500000)), ((61791/500000),(181101/1000000)), ((408791/500000),(870729/1000000)), ((665501/1000000),(875101/1000000)), ((66499/125000),(875101/1000000)), ((332853/500000),(876253/1000000)), ((132739/500000),(645383/1000000)), ((123747/1000000),(229307/500000)), ((32971/125000),(21867/31250)), ((185621/500000),(782953/1000000)), ((239077/250000),1), ((155683/1000000),(31657/55000)), ((61791/500000),(466691/1000000)), ((923463/1000000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(923463/1000000)⟩, ⟨5,10,true,(408791/500000)⟩, ⟨6,5,true,(332853/500000)⟩, ⟨7,4,true,(66499/125000)⟩, ⟨7,12,false,(466691/1000000)⟩, ⟨8,2,false,(870729/1000000)⟩, ⟨8,3,true,(665501/1000000)⟩, ⟨8,10,true,(239077/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123747/1000000),(220051/500000)), ((61791/500000),(181101/1000000)), ((408791/500000),(870729/1000000)), ((665501/1000000),(875101/1000000)), ((66499/125000),(875101/1000000)), ((332853/500000),(876253/1000000)), ((152941/500000),(599533/1000000)), ((14821/100000),(10557/25000)), ((32971/125000),(21867/31250)), ((418719/1000000),(369921/500000)), ((239077/250000),1), ((155683/1000000),(365283/1000000)), ((61791/500000),(466691/1000000)), ((923463/1000000),1)]
def cutGroup2 : List Cut := [⟨8,11,false,(365283/1000000)⟩, ⟨9,7,true,(14821/100000)⟩, ⟨10,7,false,(10557/25000)⟩, ⟨11,6,false,(15433/25000)⟩, ⟨12,6,false,(599533/1000000)⟩, ⟨13,6,true,(152941/500000)⟩, ⟨14,9,true,(418719/1000000)⟩, ⟨15,9,false,(369921/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123747/1000000),(220051/500000)), ((61791/500000),(181101/1000000)), ((408791/500000),(870729/1000000)), ((665501/1000000),(875101/1000000)), ((66499/125000),(875101/1000000)), ((332853/500000),(876253/1000000)), ((152941/500000),(220153/500000)), ((214973/1000000),(324217/1000000)), ((38903/125000),(37597/62500)), ((496643/1000000),(369921/500000)), ((239077/250000),1), ((155683/1000000),(365283/1000000)), ((61791/500000),(466691/1000000)), ((923463/1000000),1)]
def cutGroup3 : List Cut := [⟨16,8,false,(317239/500000)⟩, ⟨17,8,true,(38903/125000)⟩, ⟨18,7,false,(324217/1000000)⟩, ⟨19,6,false,(220153/500000)⟩, ⟨19,7,true,(214973/1000000)⟩, ⟨20,8,false,(608551/1000000)⟩, ⟨21,9,true,(496643/1000000)⟩, ⟨22,8,false,(37597/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124473/1000000),(181001/500000)), ((4953/40000),(181101/1000000)), ((408791/500000),(870729/1000000)), ((665501/1000000),(870729/1000000)), ((665501/1000000),(870729/1000000)), ((332853/500000),(875527/1000000)), ((152941/500000),(220153/500000)), ((214973/1000000),(324217/1000000)), ((38903/125000),(37597/62500)), ((496643/1000000),(369921/500000)), ((239077/250000),1), ((155683/1000000),(365283/1000000)), ((4953/40000),(466691/1000000)), ((923463/1000000),1)]
def cutGroup4 : List Cut := [⟨23,4,false,(870729/1000000)⟩, ⟨24,0,true,(124473/1000000)⟩, ⟨25,5,false,(875527/1000000)⟩, ⟨26,12,true,(4953/40000)⟩, ⟨27,0,false,(181001/500000)⟩, ⟨27,1,true,(4953/40000)⟩, ⟨28,3,false,(870729/1000000)⟩, ⟨28,4,true,(665501/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((133577/500000),(181001/500000)), ((76433/500000),(181101/1000000)), ((408791/500000),(870729/1000000)), ((665501/1000000),(870729/1000000)), ((665501/1000000),(870729/1000000)), ((780679/1000000),(875527/1000000)), ((339183/1000000),(220153/500000)), ((214973/1000000),(324217/1000000)), ((38903/125000),(145861/250000)), ((496643/1000000),(354469/500000)), ((239077/250000),1), ((155683/1000000),(365283/1000000)), ((4953/40000),(466691/1000000)), ((923463/1000000),1)]
def cutGroup5 : List Cut := [⟨29,0,true,(74721/500000)⟩, ⟨30,9,false,(354469/500000)⟩, ⟨31,0,true,(226613/1000000)⟩, ⟨31,6,true,(339183/1000000)⟩, ⟨32,8,false,(145861/250000)⟩, ⟨33,0,true,(133577/500000)⟩, ⟨34,1,true,(76433/500000)⟩, ⟨34,5,true,(780679/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((133577/500000),(181001/500000)), ((76433/500000),(176729/1000000)), ((423433/500000),(870729/1000000)), ((665501/1000000),(849209/1000000)), ((665501/1000000),(807011/1000000)), ((780679/1000000),(875527/1000000)), ((339183/1000000),(220153/500000)), ((214973/1000000),(324217/1000000)), ((38903/125000),(145861/250000)), ((496643/1000000),(354469/500000)), ((239077/250000),1), ((312229/1000000),(365283/1000000)), ((296019/1000000),(466691/1000000)), ((483379/500000),1)]
def cutGroup6 : List Cut := [⟨0,11,true,(312229/1000000)⟩, ⟨2,12,true,(296019/1000000)⟩, ⟨2,13,true,(189527/200000)⟩, ⟨4,1,false,(176729/1000000)⟩, ⟨4,2,true,(423433/500000)⟩, ⟨4,13,true,(483379/500000)⟩, ⟨35,3,false,(849209/1000000)⟩, ⟨35,4,false,(807011/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨36,12,false,(38297/100000)⟩, ⟨7,4,true,(704429/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor8.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor8 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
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
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_false p hbox hs hstate74


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds false (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmmpmpppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmm
