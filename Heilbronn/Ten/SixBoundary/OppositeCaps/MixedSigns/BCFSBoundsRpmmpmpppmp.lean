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

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨359, false, (751519/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨134, false, (13681915789/15625000000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (751519/1000000)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨235, false, (751519/1000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨25, false, (688378904797/1000000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (3009691203/31250000000)⟩, ⟨145, true, (388428429/3125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (311361507083/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (751519/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((751519/1000000))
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
    cap_seed hs (3,4,1) true (13681915789/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((13681915789/15625000000))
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
    cap_seed hs (2,3,1) true (658520778307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((658520778307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (751519/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((751519/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (329259376553/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((329259376553/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (376253/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((376253/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (4,5,1) true (388428429/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-388428429/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (483991546739/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-483991546739/1000000000000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (311361507083/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-311361507083/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 45, 33], ⟨245, true, (28231/100000)⟩⟩, ⟨.polynomial 1, [7, 51, 41], ⟨469, false, (345209/500000)⟩⟩, ⟨.polynomial 2, [58, 50, 55, 53, 6], ⟨234, true, (107841/1000000)⟩⟩, ⟨.polynomial 3, [54, 48, 53, 49, 11], ⟨126, true, (27101/200000)⟩⟩, ⟨.polynomial 4, [54, 47, 51, 49, 12], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [76, 41, 74, 42, 21], ⟨356, true, (166363/1000000)⟩⟩, ⟨.polynomial 6, [57, 38, 54, 40, 14], ⟨148, true, (27573/250000)⟩⟩, ⟨.polynomial 7, [55, 38, 54, 39, 15], ⟨489, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (106073/1000000)⟩, ⟨148, true, (27573/250000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (27101/200000)⟩, ⟨234, true, (107841/1000000)⟩, ⟨469, false, (345209/500000)⟩, ⟨245, true, (28231/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 37, 67, 59, 21], ⟨129, true, (97263/1000000)⟩⟩, ⟨.polynomial 9, [79, 35, 68, 46, 21], ⟨139, true, (53877/500000)⟩⟩, ⟨.polynomial 10, [77, 42, 70, 48, 11], ⟨48, true, (103731/1000000)⟩⟩, ⟨.polynomial 11, [58, 37, 2, 42, 16], ⟨149, true, (48959/500000)⟩⟩, ⟨.polynomial 12, [48, 59, 35, 9, 2, 62, 19], ⟨369, true, (48277/500000)⟩⟩, ⟨.polynomial 13, [35, 10, 48, 64, 3, 62, 19], ⟨137, true, (29847/250000)⟩⟩, ⟨.polynomial 14, [84, 59, 50, 88, 83, 60, 25], ⟨16, true, (53791/500000)⟩⟩, ⟨.polynomial 15, [43, 88, 72, 66, 4, 11, 19], ⟨46, true, (103977/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (103977/1000000)⟩, ⟨16, true, (53791/500000)⟩, ⟨137, true, (29847/250000)⟩, ⟨369, true, (48277/500000)⟩, ⟨149, true, (48959/500000)⟩, ⟨48, true, (103731/1000000)⟩, ⟨139, true, (53877/500000)⟩, ⟨129, true, (97263/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 52, 61, 55, 66, 53, 26], ⟨456, true, (42509/250000)⟩⟩, ⟨.polynomial 17, [67, 3, 59, 56, 66, 53, 27], ⟨467, true, (118077/1000000)⟩⟩, ⟨.polynomial 18, [92, 53, 62, 84, 79, 70, 18], ⟨27, true, (51789/500000)⟩⟩, ⟨.polynomial 19, [73, 7, 54, 70, 71, 49, 22], ⟨279, true, (134539/1000000)⟩⟩, ⟨.polynomial 20, [71, 41, 8, 62, 11, 2, 26], ⟨167, true, (97137/1000000)⟩⟩, ⟨.polynomial 21, [72, 42, 51, 16, 70, 44, 19], ⟨127, true, (148729/1000000)⟩⟩, ⟨.polynomial 22, [94, 6, 72], ⟨24, true, (289977/1000000)⟩⟩, ⟨.polynomial 23, [92, 8, 59], ⟨13, true, (146791/500000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (146791/500000)⟩, ⟨24, true, (289977/1000000)⟩, ⟨127, true, (148729/1000000)⟩, ⟨167, true, (97137/1000000)⟩, ⟨279, true, (134539/1000000)⟩, ⟨27, true, (51789/500000)⟩, ⟨467, true, (118077/1000000)⟩, ⟨456, true, (42509/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 69, 18], ⟨235, true, (352363/1000000)⟩⟩, ⟨.polynomial 25, [75, 70, 8], ⟨245, true, (89009/250000)⟩⟩, ⟨.polynomial 26, [76, 68, 8], ⟨247, true, (304077/1000000)⟩⟩, ⟨.polynomial 27, [71, 5, 54], ⟨125, true, (334729/1000000)⟩⟩, ⟨.polynomial 28, [58, 10, 7], ⟨146, true, (154107/500000)⟩⟩, ⟨.polynomial 29, [4, 37], ⟨234, true, (57349/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 80, 14, 102, 97, 83, 68], ⟨368, true, (14759/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 75, 92, 12, 102, 6], ⟨357, true, (141363/1000000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (141363/1000000)⟩, ⟨368, true, (14759/125000)⟩, ⟨234, true, (57349/500000)⟩, ⟨146, true, (154107/500000)⟩, ⟨125, true, (334729/1000000)⟩, ⟨247, true, (304077/1000000)⟩, ⟨245, true, (89009/250000)⟩, ⟨235, true, (352363/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 76, 93, 13, 21, 80, 64], ⟨478, true, (94449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [51, 74, 90, 105, 98, 7, 65], ⟨456, true, (85061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 75, 91, 106, 97, 7, 1], ⟨467, true, (129501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 29, 97, 104, 94, 25, 61], ⟨169, true, (97703/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 4, 97, 104, 95, 26, 62], ⟨179, true, (94567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 73, 22, 106, 26, 75, 30], ⟨468, true, (96957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 74, 34, 93, 18, 73, 1], ⟨679, true, (99087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [48, 26, 34, 94, 112, 15, 98], ⟨16, true, (64001/500000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (64001/500000)⟩, ⟨679, true, (99087/1000000)⟩, ⟨468, true, (96957/1000000)⟩, ⟨179, true, (94567/1000000)⟩, ⟨169, true, (97703/1000000)⟩, ⟨467, true, (129501/1000000)⟩, ⟨456, true, (85061/500000)⟩, ⟨478, true, (94449/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (64001/500000)⟩, ⟨679, true, (99087/1000000)⟩, ⟨468, true, (96957/1000000)⟩, ⟨179, true, (94567/1000000)⟩, ⟨169, true, (97703/1000000)⟩, ⟨467, true, (129501/1000000)⟩, ⟨456, true, (85061/500000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨368, true, (14759/125000)⟩, ⟨234, true, (57349/500000)⟩, ⟨146, true, (154107/500000)⟩, ⟨125, true, (334729/1000000)⟩, ⟨247, true, (304077/1000000)⟩, ⟨13, true, (146791/500000)⟩, ⟨24, true, (289977/1000000)⟩, ⟨127, true, (148729/1000000)⟩, ⟨279, true, (134539/1000000)⟩, ⟨149, true, (48959/500000)⟩, ⟨129, true, (97263/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (6238504745063/11000000000000)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨25, false, (688378904797/1000000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (388428429/3125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 28, 31, 32, 34, 41, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 90, 91, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 108, 109, 111, 112, 113, 115] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [27, 6, 54, 57, 36, 31], ⟨56, false, (596601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [28, 7, 55, 58, 59, 12], ⟨126, true, (69327/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [29, 8, 56, 59, 28, 47], ⟨146, false, (623189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [30, 9, 57, 60, 28, 46], ⟨469, false, (39227/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [30, 46, 19, 16, 13, 54], ⟨347, true, (41023/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [31, 47, 20, 17, 60, 22], ⟨479, true, (107653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [28, 0, 52, 1, 19, 74, 70], ⟨17, true, (70051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 1, 53, 2, 54, 17, 11], ⟨167, true, (4727/40000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (4727/40000)⟩, ⟨17, true, (70051/500000)⟩, ⟨479, true, (107653/1000000)⟩, ⟨347, true, (41023/250000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨126, true, (69327/500000)⟩, ⟨56, false, (596601/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [5, 0, 13, 50, 22, 81, 80], ⟨27, true, (8147/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 1, 14, 51, 52, 49, 47], ⟨579, true, (120757/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 11, 4, 15, 68, 8, 28], ⟨127, true, (198571/1000000)⟩⟩, ⟨.polynomial 30, [82, 43], ⟨58, true, (194503/500000)⟩⟩, ⟨.polynomial 31, [64, 4], ⟨124, true, (28721/40000)⟩⟩, ⟨.polynomial 32, [65, 14], ⟨249, true, (698937/1000000)⟩⟩, ⟨.polynomial 33, [84, 14, 61], ⟨13, true, (157001/500000)⟩⟩, ⟨.polynomial 34, [85, 77, 23], ⟨38, true, (38009/125000)⟩⟩]
def state6 : List Endpoint := [⟨38, true, (38009/125000)⟩, ⟨13, true, (157001/500000)⟩, ⟨249, true, (698937/1000000)⟩, ⟨124, true, (28721/40000)⟩, ⟨58, true, (194503/500000)⟩, ⟨127, true, (198571/1000000)⟩, ⟨579, true, (120757/1000000)⟩, ⟨27, true, (8147/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [83, 9, 58], ⟨14, true, (163051/500000)⟩⟩, ⟨.polynomial 36, [78, 15, 64], ⟨123, true, (162327/500000)⟩⟩, ⟨.polynomial 0, [75, 72, 24], ⟨245, true, (178061/500000)⟩⟩, ⟨.polynomial 37, [45, 8, 61], ⟨247, false, (29227/50000)⟩⟩, ⟨.polynomial 38, [77, 72, 25], ⟨247, true, (315501/1000000)⟩⟩, ⟨.polynomial 39, [74, 10, 62], ⟨125, true, (384571/1000000)⟩⟩, ⟨.polynomial 40, [75, 38, 12], ⟨259, true, (43537/125000)⟩⟩, ⟨.polynomial 41, [65, 28, 15], ⟨146, true, (85169/250000)⟩⟩]
def state7 : List Endpoint := [⟨146, true, (85169/250000)⟩, ⟨259, true, (43537/125000)⟩, ⟨125, true, (384571/1000000)⟩, ⟨247, true, (315501/1000000)⟩, ⟨247, false, (29227/50000)⟩, ⟨245, true, (178061/500000)⟩, ⟨123, true, (162327/500000)⟩, ⟨14, true, (163051/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [63, 14, 25], ⟨569, true, (78211/250000)⟩⟩, ⟨.polynomial 2, [7, 81, 84, 12, 48], ⟨234, true, (115563/1000000)⟩⟩, ⟨.polynomial 3, [13, 80, 83, 4, 53], ⟨126, true, (14861/100000)⟩⟩, ⟨.polynomial 4, [84, 4, 13, 81, 54], ⟨269, true, (35287/250000)⟩⟩, ⟨.polynomial 43, [2, 47, 14, 77, 50], ⟨248, true, (9357/100000)⟩⟩, ⟨.polynomial 6, [16, 73, 0, 74, 56], ⟨148, true, (113633/1000000)⟩⟩, ⟨.polynomial 7, [1, 73, 16, 74, 57], ⟨489, true, (1669/15625)⟩⟩, ⟨.polynomial 8, [104, 48, 95, 18, 61], ⟨129, true, (100839/1000000)⟩⟩]
def state8 : List Endpoint := [⟨129, true, (100839/1000000)⟩, ⟨489, true, (1669/15625)⟩, ⟨148, true, (113633/1000000)⟩, ⟨248, true, (9357/100000)⟩, ⟨269, true, (35287/250000)⟩, ⟨126, true, (14861/100000)⟩, ⟨234, true, (115563/1000000)⟩, ⟨569, true, (78211/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 9, [17, 72, 96, 80, 61], ⟨139, true, (112697/1000000)⟩⟩, ⟨.polynomial 10, [17, 77, 21, 82, 54], ⟨48, true, (64421/500000)⟩⟩, ⟨.polynomial 11, [20, 74, 2, 77, 58], ⟨149, true, (98971/1000000)⟩⟩, ⟨.polynomial 15, [37, 108, 97, 22, 1, 8, 58], ⟨46, true, (56573/500000)⟩⟩, ⟨.polynomial 16, [17, 83, 90, 86, 93, 84, 64], ⟨456, true, (9023/50000)⟩⟩, ⟨.polynomial 44, [89, 2, 38, 24, 9, 79, 34], ⟨279, true, (149999/1000000)⟩⟩, ⟨.polynomial 45, [19, 41, 81, 27, 15, 80, 63], ⟨157, true, (12057/125000)⟩⟩, ⟨.polynomial 25, [96, 93, 2], ⟨245, true, (18323/50000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (18323/50000)⟩, ⟨157, true, (12057/125000)⟩, ⟨279, true, (149999/1000000)⟩, ⟨456, true, (9023/50000)⟩, ⟨46, true, (56573/500000)⟩, ⟨149, true, (98971/1000000)⟩, ⟨48, true, (64421/500000)⟩, ⟨139, true, (112697/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨245, true, (18323/50000)⟩, ⟨157, true, (12057/125000)⟩, ⟨279, true, (149999/1000000)⟩, ⟨456, true, (9023/50000)⟩, ⟨46, true, (56573/500000)⟩, ⟨149, true, (98971/1000000)⟩, ⟨48, true, (64421/500000)⟩, ⟨139, true, (112697/1000000)⟩, ⟨129, true, (100839/1000000)⟩, ⟨489, true, (1669/15625)⟩, ⟨148, true, (113633/1000000)⟩, ⟨248, true, (9357/100000)⟩, ⟨126, true, (14861/100000)⟩, ⟨569, true, (78211/250000)⟩, ⟨146, true, (85169/250000)⟩, ⟨247, true, (315501/1000000)⟩, ⟨247, false, (29227/50000)⟩, ⟨14, true, (163051/500000)⟩, ⟨38, true, (38009/125000)⟩, ⟨13, true, (157001/500000)⟩, ⟨249, true, (698937/1000000)⟩, ⟨124, true, (28721/40000)⟩, ⟨58, true, (194503/500000)⟩, ⟨127, true, (198571/1000000)⟩, ⟨27, true, (8147/62500)⟩, ⟨17, true, (70051/500000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨56, false, (596601/1000000)⟩, ⟨16, true, (64001/500000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨25, false, (688378904797/1000000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (388428429/3125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 19, 20, 23, 24, 25, 26, 27, 28, 29, 31, 33, 36, 37, 39, 40, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 27, [61, 23, 1], ⟨125, true, (388027/1000000)⟩⟩, ⟨.polynomial 46, [66, 17], ⟨234, true, (5979/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [49, 65, 6, 77, 20, 66, 59], ⟨368, true, (30363/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [49, 64, 73, 27, 9, 14, 55], ⟨478, true, (97919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 63, 71, 79, 76, 19, 0], ⟨467, true, (132059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 36, 76, 79, 74, 12, 54], ⟨169, true, (99279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 36, 76, 79, 75, 13, 55], ⟨179, true, (95093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 62, 36, 81, 13, 64, 17], ⟨468, true, (4039/40000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (4039/40000)⟩, ⟨179, true, (95093/1000000)⟩, ⟨169, true, (99279/1000000)⟩, ⟨467, true, (132059/1000000)⟩, ⟨478, true, (97919/1000000)⟩, ⟨368, true, (30363/250000)⟩, ⟨234, true, (5979/50000)⟩, ⟨125, true, (388027/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 56, 76, 78, 14, 60, 0], ⟨478, true, (9983/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 64, 21, 75, 11, 63, 2], ⟨679, true, (20269/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [48, 13, 72, 73, 56, 52], ⟨56, false, (596577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [49, 14, 73, 74, 32, 10], ⟨126, true, (37269/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [49, 62, 35, 27, 10, 70], ⟨347, true, (85159/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [50, 63, 36, 28, 33, 18], ⟨479, true, (109833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [30, 9, 74, 77, 90, 31, 39], ⟨16, true, (6879/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 1, 69, 2, 34, 32, 84], ⟨17, true, (148653/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (148653/1000000)⟩, ⟨16, true, (6879/50000)⟩, ⟨479, true, (109833/1000000)⟩, ⟨347, true, (85159/500000)⟩, ⟨126, true, (37269/250000)⟩, ⟨56, false, (596577/1000000)⟩, ⟨679, true, (20269/200000)⟩, ⟨478, true, (9983/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 2, 70, 3, 71, 30, 10], ⟨167, true, (7637/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [44, 0, 12, 67, 68, 66, 30], ⟨579, true, (125807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [44, 8, 4, 13, 39, 6, 26], ⟨127, true, (104469/500000)⟩⟩, ⟨.polynomial 31, [79, 2], ⟨124, true, (361021/500000)⟩⟩, ⟨.polynomial 32, [80, 10], ⟨249, true, (140239/200000)⟩⟩, ⟨.polynomial 33, [95, 6, 76], ⟨13, true, (16179/50000)⟩⟩, ⟨.polynomial 34, [96, 89, 19], ⟨38, true, (76863/250000)⟩⟩, ⟨.polynomial 35, [95, 7, 73], ⟨14, true, (334653/1000000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (334653/1000000)⟩, ⟨38, true, (76863/250000)⟩, ⟨13, true, (16179/50000)⟩, ⟨249, true, (140239/200000)⟩, ⟨124, true, (361021/500000)⟩, ⟨127, true, (104469/500000)⟩, ⟨579, true, (125807/1000000)⟩, ⟨167, true, (7637/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [61, 5, 74], ⟨247, false, (574173/1000000)⟩⟩, ⟨.polynomial 38, [88, 85, 20], ⟨247, true, (318059/1000000)⟩⟩, ⟨.polynomial 39, [87, 7, 27], ⟨125, true, (199197/500000)⟩⟩, ⟨.polynomial 40, [88, 29, 9], ⟨259, true, (184403/500000)⟩⟩, ⟨.polynomial 41, [78, 23, 11], ⟨146, true, (347251/1000000)⟩⟩, ⟨.polynomial 42, [77, 11, 19], ⟨569, true, (40019/125000)⟩⟩, ⟨.polynomial 3, [10, 92, 93, 3, 68], ⟨126, true, (30203/200000)⟩⟩, ⟨.polynomial 4, [94, 3, 10, 93, 69], ⟨269, true, (144217/1000000)⟩⟩]
def state13 : List Endpoint := [⟨269, true, (144217/1000000)⟩, ⟨126, true, (30203/200000)⟩, ⟨569, true, (40019/125000)⟩, ⟨146, true, (347251/1000000)⟩, ⟨259, true, (184403/500000)⟩, ⟨125, true, (199197/500000)⟩, ⟨247, true, (318059/1000000)⟩, ⟨247, false, (574173/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨269, true, (144217/1000000)⟩, ⟨126, true, (30203/200000)⟩, ⟨569, true, (40019/125000)⟩, ⟨146, true, (347251/1000000)⟩, ⟨259, true, (184403/500000)⟩, ⟨247, true, (318059/1000000)⟩, ⟨247, false, (574173/1000000)⟩, ⟨14, true, (334653/1000000)⟩, ⟨38, true, (76863/250000)⟩, ⟨13, true, (16179/50000)⟩, ⟨249, true, (140239/200000)⟩, ⟨124, true, (361021/500000)⟩, ⟨127, true, (104469/500000)⟩, ⟨17, true, (148653/1000000)⟩, ⟨16, true, (6879/50000)⟩, ⟨56, false, (596577/1000000)⟩, ⟨679, true, (20269/200000)⟩, ⟨478, true, (9983/100000)⟩, ⟨468, true, (4039/40000)⟩, ⟨179, true, (95093/1000000)⟩, ⟨234, true, (5979/50000)⟩, ⟨245, true, (18323/50000)⟩, ⟨149, true, (98971/1000000)⟩, ⟨489, true, (1669/15625)⟩, ⟨58, true, (194503/500000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨25, false, (688378904797/1000000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (388428429/3125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 21, 22, 23, 24, 25, 30, 32, 37, 41, 54, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [20, 23, 10, 54, 30], ⟨248, true, (5903/62500)⟩⟩, ⟨.polynomial 6, [12, 50, 0, 51, 36], ⟨148, true, (28583/250000)⟩⟩, ⟨.polynomial 7, [1, 50, 12, 51, 37], ⟨489, true, (53619/500000)⟩⟩, ⟨.polynomial 8, [76, 25, 69, 14, 41], ⟨129, true, (50733/500000)⟩⟩, ⟨.polynomial 9, [13, 50, 70, 57, 41], ⟨139, true, (2281/20000)⟩⟩, ⟨.polynomial 10, [13, 54, 29, 59, 34], ⟨48, true, (12947/100000)⟩⟩, ⟨.polynomial 11, [16, 52, 2, 54, 38], ⟨149, true, (1552/15625)⟩⟩, ⟨.polynomial 15, [25, 80, 71, 18, 1, 8, 38], ⟨46, true, (114519/1000000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (114519/1000000)⟩, ⟨149, true, (1552/15625)⟩, ⟨48, true, (12947/100000)⟩, ⟨139, true, (2281/20000)⟩, ⟨129, true, (50733/500000)⟩, ⟨489, true, (53619/500000)⟩, ⟨148, true, (28583/250000)⟩, ⟨248, true, (5903/62500)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 16, [29, 60, 67, 63, 68, 61, 44], ⟨456, true, (1137/6250)⟩⟩, ⟨.polynomial 44, [66, 2, 25, 20, 9, 56, 35], ⟨279, true, (30753/200000)⟩⟩, ⟨.polynomial 45, [31, 29, 58, 22, 14, 57, 43], ⟨157, true, (25267/250000)⟩⟩, ⟨.polynomial 25, [71, 70, 2], ⟨245, true, (4599/12500)⟩⟩, ⟨.polynomial 27, [70, 24, 1], ⟨125, true, (201503/500000)⟩⟩, ⟨.polynomial 46, [75, 19], ⟨234, true, (122407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 74, 6, 86, 22, 75, 68], ⟨368, true, (121907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 71, 79, 87, 84, 20, 32], ⟨467, true, (132827/1000000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (132827/1000000)⟩, ⟨368, true, (121907/1000000)⟩, ⟨234, true, (122407/1000000)⟩, ⟨125, true, (201503/500000)⟩, ⟨245, true, (4599/12500)⟩, ⟨157, true, (25267/250000)⟩, ⟨279, true, (30753/200000)⟩, ⟨456, true, (1137/6250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 44, 84, 87, 82, 11, 62], ⟨169, true, (99711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 44, 84, 87, 83, 12, 63], ⟨179, true, (95237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 70, 32, 89, 12, 72, 16], ⟨468, true, (101163/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [34, 64, 84, 86, 13, 68, 0], ⟨478, true, (99957/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 72, 21, 83, 10, 71, 2], ⟨679, true, (101897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [56, 12, 80, 81, 64, 60], ⟨56, false, (596573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 13, 81, 82, 33, 9], ⟨126, true, (37909/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [57, 70, 35, 28, 9, 78], ⟨347, true, (21487/125000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (21487/125000)⟩, ⟨126, true, (37909/250000)⟩, ⟨56, false, (596573/1000000)⟩, ⟨679, true, (101897/1000000)⟩, ⟨478, true, (99957/1000000)⟩, ⟨468, true, (101163/1000000)⟩, ⟨179, true, (95237/1000000)⟩, ⟨169, true, (99711/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [58, 71, 36, 29, 34, 17], ⟨479, true, (27623/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 9, 82, 85, 98, 32, 38], ⟨16, true, (28231/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [56, 1, 77, 2, 35, 33, 92], ⟨17, true, (75537/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 2, 78, 3, 79, 30, 10], ⟨167, true, (61517/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [54, 0, 12, 75, 76, 74, 30], ⟨579, true, (63449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [54, 8, 4, 13, 40, 6, 25], ⟨127, true, (211049/1000000)⟩⟩, ⟨.polynomial 31, [87, 2], ⟨124, true, (180721/250000)⟩⟩, ⟨.polynomial 32, [88, 10], ⟨249, true, (701747/1000000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (701747/1000000)⟩, ⟨124, true, (180721/250000)⟩, ⟨127, true, (211049/1000000)⟩, ⟨579, true, (63449/500000)⟩, ⟨167, true, (61517/500000)⟩, ⟨17, true, (75537/500000)⟩, ⟨16, true, (28231/200000)⟩, ⟨479, true, (27623/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨249, true, (701747/1000000)⟩, ⟨124, true, (180721/250000)⟩, ⟨127, true, (211049/1000000)⟩, ⟨579, true, (63449/500000)⟩, ⟨167, true, (61517/500000)⟩, ⟨17, true, (75537/500000)⟩, ⟨16, true, (28231/200000)⟩, ⟨56, false, (596573/1000000)⟩, ⟨679, true, (101897/1000000)⟩, ⟨478, true, (99957/1000000)⟩, ⟨468, true, (101163/1000000)⟩, ⟨179, true, (95237/1000000)⟩, ⟨467, true, (132827/1000000)⟩, ⟨368, true, (121907/1000000)⟩, ⟨234, true, (122407/1000000)⟩, ⟨245, true, (4599/12500)⟩, ⟨157, true, (25267/250000)⟩, ⟨279, true, (30753/200000)⟩, ⟨149, true, (1552/15625)⟩, ⟨489, true, (53619/500000)⟩, ⟨58, true, (194503/500000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (388428429/3125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 25, 29, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 33, [65, 6, 46], ⟨13, true, (65431/200000)⟩⟩, ⟨.polynomial 34, [66, 59, 14], ⟨38, true, (307907/1000000)⟩⟩, ⟨.polynomial 35, [65, 7, 43], ⟨14, true, (168537/500000)⟩⟩, ⟨.polynomial 37, [33, 5, 44], ⟨247, false, (286031/500000)⟩⟩, ⟨.polynomial 38, [58, 55, 16], ⟨247, true, (318827/1000000)⟩⟩, ⟨.polynomial 39, [57, 7, 21], ⟨125, true, (405117/1000000)⟩⟩, ⟨.polynomial 40, [58, 23, 9], ⟨259, true, (373663/1000000)⟩⟩, ⟨.polynomial 41, [48, 19, 11], ⟨146, true, (348861/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (348861/1000000)⟩, ⟨259, true, (373663/1000000)⟩, ⟨125, true, (405117/1000000)⟩, ⟨247, true, (318827/1000000)⟩, ⟨247, false, (286031/500000)⟩, ⟨14, true, (168537/500000)⟩, ⟨38, true, (307907/1000000)⟩, ⟨13, true, (65431/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 42, [47, 11, 16], ⟨569, true, (64359/200000)⟩⟩, ⟨.polynomial 3, [10, 62, 63, 3, 40], ⟨126, true, (76017/500000)⟩⟩, ⟨.polynomial 4, [64, 3, 10, 63, 41], ⟨269, true, (72473/500000)⟩⟩, ⟨.polynomial 43, [25, 30, 11, 59, 37], ⟨248, true, (94939/1000000)⟩⟩, ⟨.polynomial 6, [13, 55, 0, 56, 43], ⟨148, true, (57267/500000)⟩⟩, ⟨.polynomial 7, [1, 55, 13, 56, 44], ⟨489, true, (107379/1000000)⟩⟩, ⟨.polynomial 8, [81, 32, 74, 15, 48], ⟨129, true, (50807/500000)⟩⟩, ⟨.polynomial 9, [14, 55, 75, 62, 48], ⟨139, true, (22911/200000)⟩⟩]
def state19 : List Endpoint := [⟨139, true, (22911/200000)⟩, ⟨129, true, (50807/500000)⟩, ⟨489, true, (107379/1000000)⟩, ⟨148, true, (57267/500000)⟩, ⟨248, true, (94939/1000000)⟩, ⟨269, true, (72473/500000)⟩, ⟨126, true, (76017/500000)⟩, ⟨569, true, (64359/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 10, [14, 59, 36, 64, 41], ⟨48, true, (25911/200000)⟩⟩, ⟨.polynomial 11, [17, 57, 2, 59, 45], ⟨149, true, (19883/200000)⟩⟩, ⟨.polynomial 15, [28, 85, 76, 19, 1, 8, 45], ⟨46, true, (22961/200000)⟩⟩, ⟨.polynomial 16, [34, 65, 72, 68, 73, 66, 51], ⟨456, true, (91063/500000)⟩⟩, ⟨.polynomial 44, [71, 2, 28, 21, 9, 61, 42], ⟨279, true, (19333/125000)⟩⟩, ⟨.polynomial 45, [36, 32, 63, 23, 14, 62, 50], ⟨157, true, (51013/500000)⟩⟩, ⟨.polynomial 25, [76, 75, 2], ⟨245, true, (184063/500000)⟩⟩, ⟨.polynomial 27, [75, 25, 1], ⟨125, true, (16243/40000)⟩⟩]
def state20 : List Endpoint := [⟨125, true, (16243/40000)⟩, ⟨245, true, (184063/500000)⟩, ⟨157, true, (51013/500000)⟩, ⟨279, true, (19333/125000)⟩, ⟨456, true, (91063/500000)⟩, ⟨46, true, (22961/200000)⟩, ⟨149, true, (19883/200000)⟩, ⟨48, true, (25911/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [80, 20], ⟨234, true, (122983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 79, 6, 91, 23, 80, 73], ⟨368, true, (7623/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 76, 84, 92, 89, 21, 35], ⟨467, true, (132981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 51, 89, 92, 87, 11, 67], ⟨169, true, (3121/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 51, 89, 92, 88, 12, 68], ⟨179, true, (9529/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 75, 35, 94, 12, 77, 16], ⟨468, true, (101203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [37, 69, 89, 91, 13, 73, 0], ⟨478, true, (99977/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 77, 21, 88, 10, 76, 2], ⟨679, true, (102031/1000000)⟩⟩]
def state21 : List Endpoint := [⟨679, true, (102031/1000000)⟩, ⟨478, true, (99977/1000000)⟩, ⟨468, true, (101203/1000000)⟩, ⟨179, true, (9529/100000)⟩, ⟨169, true, (3121/31250)⟩, ⟨467, true, (132981/1000000)⟩, ⟨368, true, (7623/62500)⟩, ⟨234, true, (122983/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [63, 12, 85, 86, 33, 8], ⟨126, true, (38041/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [63, 74, 35, 28, 8, 82], ⟨347, true, (8617/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 75, 36, 29, 34, 16], ⟨479, true, (110669/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 8, 86, 89, 102, 32, 40], ⟨16, true, (3553/25000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 1, 81, 2, 35, 33, 96], ⟨17, true, (37969/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 2, 82, 3, 83, 29, 9], ⟨167, true, (123253/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [60, 0, 11, 79, 80, 78, 29], ⟨579, true, (127143/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [60, 7, 4, 12, 40, 6, 24], ⟨127, true, (52881/250000)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (52881/250000)⟩, ⟨579, true, (127143/1000000)⟩, ⟨167, true, (123253/1000000)⟩, ⟨17, true, (37969/250000)⟩, ⟨16, true, (3553/25000)⟩, ⟨479, true, (110669/1000000)⟩, ⟨347, true, (8617/50000)⟩, ⟨126, true, (38041/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨127, true, (52881/250000)⟩, ⟨579, true, (127143/1000000)⟩, ⟨167, true, (123253/1000000)⟩, ⟨17, true, (37969/250000)⟩, ⟨16, true, (3553/25000)⟩, ⟨679, true, (102031/1000000)⟩, ⟨478, true, (99977/1000000)⟩, ⟨468, true, (101203/1000000)⟩, ⟨179, true, (9529/100000)⟩, ⟨467, true, (132981/1000000)⟩, ⟨368, true, (7623/62500)⟩, ⟨234, true, (122983/1000000)⟩, ⟨245, true, (184063/500000)⟩, ⟨157, true, (51013/500000)⟩, ⟨279, true, (19333/125000)⟩, ⟨149, true, (19883/200000)⟩, ⟨489, true, (107379/1000000)⟩, ⟨56, false, (596573/1000000)⟩, ⟨58, true, (194503/500000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (388428429/3125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 22, 26, 47, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 31, [49, 2], ⟨124, true, (723103/1000000)⟩⟩, ⟨.polynomial 32, [50, 6], ⟨249, true, (701881/1000000)⟩⟩, ⟨.polynomial 33, [65, 6, 46], ⟨13, true, (8203/25000)⟩⟩, ⟨.polynomial 34, [66, 59, 13], ⟨38, true, (4812/15625)⟩⟩, ⟨.polynomial 35, [65, 7, 43], ⟨14, true, (84469/250000)⟩⟩, ⟨.polynomial 37, [33, 5, 44], ⟨247, false, (571587/1000000)⟩⟩, ⟨.polynomial 38, [58, 55, 15], ⟨247, true, (318981/1000000)⟩⟩, ⟨.polynomial 39, [57, 7, 20], ⟨125, true, (8131/20000)⟩⟩]
def state23 : List Endpoint := [⟨125, true, (8131/20000)⟩, ⟨247, true, (318981/1000000)⟩, ⟨247, false, (571587/1000000)⟩, ⟨14, true, (84469/250000)⟩, ⟨38, true, (4812/15625)⟩, ⟨13, true, (8203/25000)⟩, ⟨249, true, (701881/1000000)⟩, ⟨124, true, (723103/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [58, 22, 9], ⟨259, true, (374807/1000000)⟩⟩, ⟨.polynomial 41, [48, 18, 11], ⟨146, true, (174617/500000)⟩⟩, ⟨.polynomial 42, [47, 11, 15], ⟨569, true, (161087/500000)⟩⟩, ⟨.polynomial 3, [10, 62, 63, 3, 40], ⟨126, true, (152257/1000000)⟩⟩, ⟨.polynomial 4, [64, 3, 10, 63, 41], ⟨269, true, (72559/500000)⟩⟩, ⟨.polynomial 43, [24, 29, 11, 59, 37], ⟨248, true, (1901/20000)⟩⟩, ⟨.polynomial 6, [13, 55, 0, 56, 43], ⟨148, true, (14323/125000)⟩⟩, ⟨.polynomial 7, [1, 55, 13, 56, 44], ⟨489, true, (26853/250000)⟩⟩]
def state24 : List Endpoint := [⟨489, true, (26853/250000)⟩, ⟨148, true, (14323/125000)⟩, ⟨248, true, (1901/20000)⟩, ⟨269, true, (72559/500000)⟩, ⟨126, true, (152257/1000000)⟩, ⟨569, true, (161087/500000)⟩, ⟨146, true, (174617/500000)⟩, ⟨259, true, (374807/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 8, [81, 31, 74, 15, 48], ⟨129, true, (25413/250000)⟩⟩, ⟨.polynomial 9, [14, 55, 75, 62, 48], ⟨139, true, (114691/1000000)⟩⟩, ⟨.polynomial 10, [14, 59, 36, 64, 41], ⟨48, true, (64783/500000)⟩⟩, ⟨.polynomial 11, [17, 57, 2, 59, 45], ⟨149, true, (24859/250000)⟩⟩, ⟨.polynomial 15, [27, 85, 76, 19, 1, 8, 45], ⟨46, true, (114871/1000000)⟩⟩, ⟨.polynomial 16, [33, 65, 72, 68, 73, 66, 51], ⟨456, true, (45539/250000)⟩⟩, ⟨.polynomial 44, [71, 2, 27, 21, 9, 61, 42], ⟨279, true, (38721/250000)⟩⟩, ⟨.polynomial 45, [35, 31, 63, 23, 14, 62, 50], ⟨157, true, (51121/500000)⟩⟩]
def state25 : List Endpoint := [⟨157, true, (51121/500000)⟩, ⟨279, true, (38721/250000)⟩, ⟨456, true, (45539/250000)⟩, ⟨46, true, (114871/1000000)⟩, ⟨149, true, (24859/250000)⟩, ⟨48, true, (64783/500000)⟩, ⟨139, true, (114691/1000000)⟩, ⟨129, true, (25413/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 25, [76, 75, 2], ⟨245, true, (92039/250000)⟩⟩, ⟨.polynomial 27, [75, 25, 1], ⟨125, true, (203383/500000)⟩⟩, ⟨.polynomial 46, [80, 20], ⟨234, true, (15389/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 79, 6, 91, 23, 80, 73], ⟨368, true, (121977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 76, 84, 92, 89, 21, 34], ⟨467, true, (133011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 51, 89, 92, 87, 11, 67], ⟨169, true, (19983/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 51, 89, 92, 88, 12, 68], ⟨179, true, (19061/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 75, 35, 94, 12, 77, 16], ⟨468, true, (25303/250000)⟩⟩]
def state26 : List Endpoint := [⟨468, true, (25303/250000)⟩, ⟨179, true, (19061/200000)⟩, ⟨169, true, (19983/200000)⟩, ⟨467, true, (133011/1000000)⟩, ⟨368, true, (121977/1000000)⟩, ⟨234, true, (15389/125000)⟩, ⟨125, true, (203383/500000)⟩, ⟨245, true, (92039/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 69, 89, 91, 13, 73, 0], ⟨478, true, (4999/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 77, 21, 88, 10, 76, 2], ⟨679, true, (20413/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [63, 12, 85, 86, 33, 8], ⟨126, true, (76143/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [63, 74, 35, 28, 8, 82], ⟨347, true, (172431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 75, 36, 29, 34, 16], ⟨479, true, (27677/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 8, 86, 89, 102, 32, 40], ⟨16, true, (142421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 1, 81, 2, 35, 33, 96], ⟨17, true, (76053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 2, 82, 3, 83, 29, 9], ⟨167, true, (24661/200000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (24661/200000)⟩, ⟨17, true, (76053/500000)⟩, ⟨16, true, (142421/1000000)⟩, ⟨479, true, (27677/250000)⟩, ⟨347, true, (172431/1000000)⟩, ⟨126, true, (76143/500000)⟩, ⟨679, true, (20413/200000)⟩, ⟨478, true, (4999/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨167, true, (24661/200000)⟩, ⟨17, true, (76053/500000)⟩, ⟨16, true, (142421/1000000)⟩, ⟨479, true, (27677/250000)⟩, ⟨126, true, (76143/500000)⟩, ⟨679, true, (20413/200000)⟩, ⟨478, true, (4999/50000)⟩, ⟨468, true, (25303/250000)⟩, ⟨179, true, (19061/200000)⟩, ⟨467, true, (133011/1000000)⟩, ⟨368, true, (121977/1000000)⟩, ⟨234, true, (15389/125000)⟩, ⟨245, true, (92039/250000)⟩, ⟨157, true, (51121/500000)⟩, ⟨279, true, (38721/250000)⟩, ⟨149, true, (24859/250000)⟩, ⟨129, true, (25413/250000)⟩, ⟨489, true, (26853/250000)⟩, ⟨569, true, (161087/500000)⟩, ⟨124, true, (723103/1000000)⟩, ⟨56, false, (596573/1000000)⟩, ⟨58, true, (194503/500000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨358, false, (27514972409/55000000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨128, false, (4615024997047/5500000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨24, false, (34496114087/50000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (388428429/3125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 20, 23, 24, 29, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 0, 9, 42, 43, 41, 18], ⟨579, true, (159/1250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [23, 6, 4, 10, 20, 5, 17], ⟨127, true, (211643/1000000)⟩⟩, ⟨.polynomial 31, [54, 2], ⟨124, true, (144631/200000)⟩⟩, ⟨.polynomial 32, [55, 8], ⟨249, true, (140383/200000)⟩⟩, ⟨.polynomial 33, [70, 6, 51], ⟨13, true, (328421/1000000)⟩⟩, ⟨.polynomial 34, [71, 64, 15], ⟨38, true, (307977/1000000)⟩⟩, ⟨.polynomial 35, [70, 7, 48], ⟨14, true, (169053/500000)⟩⟩, ⟨.polynomial 37, [38, 5, 49], ⟨247, false, (142867/250000)⟩⟩]
def state28 : List Endpoint := [⟨247, false, (142867/250000)⟩, ⟨14, true, (169053/500000)⟩, ⟨38, true, (307977/1000000)⟩, ⟨13, true, (328421/1000000)⟩, ⟨249, true, (140383/200000)⟩, ⟨124, true, (144631/200000)⟩, ⟨127, true, (211643/1000000)⟩, ⟨579, true, (159/1250)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [63, 60, 17], ⟨247, true, (319011/1000000)⟩⟩, ⟨.polynomial 39, [62, 7, 22], ⟨125, true, (81377/200000)⟩⟩, ⟨.polynomial 40, [63, 24, 9], ⟨259, true, (93771/250000)⟩⟩, ⟨.polynomial 41, [53, 20, 11], ⟨146, true, (87329/250000)⟩⟩, ⟨.polynomial 42, [52, 11, 17], ⟨569, true, (64453/200000)⟩⟩, ⟨.polynomial 3, [10, 67, 68, 3, 45], ⟨126, true, (152309/1000000)⟩⟩, ⟨.polynomial 4, [69, 3, 10, 68, 46], ⟨269, true, (3629/25000)⟩⟩, ⟨.polynomial 43, [26, 32, 11, 64, 42], ⟨248, true, (3803/40000)⟩⟩]
def state29 : List Endpoint := [⟨248, true, (3803/40000)⟩, ⟨269, true, (3629/25000)⟩, ⟨126, true, (152309/1000000)⟩, ⟨569, true, (64453/200000)⟩, ⟨146, true, (87329/250000)⟩, ⟨259, true, (93771/250000)⟩, ⟨125, true, (81377/200000)⟩, ⟨247, true, (319011/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 6, [13, 60, 0, 61, 48], ⟨148, true, (22919/200000)⟩⟩, ⟨.polynomial 8, [85, 32, 78, 14, 52], ⟨129, true, (101661/1000000)⟩⟩, ⟨.polynomial 9, [13, 59, 79, 66, 52], ⟨139, true, (114733/1000000)⟩⟩, ⟨.polynomial 10, [13, 63, 40, 68, 45], ⟨48, true, (4049/31250)⟩⟩, ⟨.polynomial 11, [16, 61, 2, 63, 49], ⟨149, true, (49721/500000)⟩⟩, ⟨.polynomial 15, [28, 89, 80, 18, 1, 7, 49], ⟨46, true, (57443/500000)⟩⟩, ⟨.polynomial 16, [34, 69, 76, 72, 77, 70, 55], ⟨456, true, (2277/12500)⟩⟩, ⟨.polynomial 44, [75, 2, 28, 20, 8, 65, 46], ⟨279, true, (154939/1000000)⟩⟩]
def state30 : List Endpoint := [⟨279, true, (154939/1000000)⟩, ⟨456, true, (2277/12500)⟩, ⟨46, true, (57443/500000)⟩, ⟨149, true, (49721/500000)⟩, ⟨48, true, (4049/31250)⟩, ⟨139, true, (114733/1000000)⟩, ⟨129, true, (101661/1000000)⟩, ⟨148, true, (22919/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 45, [36, 32, 67, 22, 13, 66, 54], ⟨157, true, (51147/500000)⟩⟩, ⟨.polynomial 25, [80, 79, 2], ⟨245, true, (2301/6250)⟩⟩, ⟨.polynomial 27, [79, 24, 1], ⟨125, true, (406937/1000000)⟩⟩, ⟨.polynomial 46, [84, 19], ⟨234, true, (24629/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 83, 6, 95, 22, 84, 77], ⟨368, true, (60989/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 80, 88, 96, 93, 20, 35], ⟨467, true, (16627/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 55, 93, 96, 91, 11, 71], ⟨169, true, (12491/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 55, 93, 96, 92, 12, 72], ⟨179, true, (95309/1000000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (95309/1000000)⟩, ⟨169, true, (12491/125000)⟩, ⟨467, true, (16627/125000)⟩, ⟨368, true, (60989/500000)⟩, ⟨234, true, (24629/200000)⟩, ⟨125, true, (406937/1000000)⟩, ⟨245, true, (2301/6250)⟩, ⟨157, true, (51147/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨179, true, (95309/1000000)⟩, ⟨169, true, (12491/125000)⟩, ⟨467, true, (16627/125000)⟩, ⟨368, true, (60989/500000)⟩, ⟨234, true, (24629/200000)⟩, ⟨125, true, (406937/1000000)⟩, ⟨245, true, (2301/6250)⟩, ⟨157, true, (51147/500000)⟩, ⟨279, true, (154939/1000000)⟩, ⟨456, true, (2277/12500)⟩, ⟨149, true, (49721/500000)⟩, ⟨48, true, (4049/31250)⟩, ⟨129, true, (101661/1000000)⟩, ⟨148, true, (22919/200000)⟩, ⟨126, true, (152309/1000000)⟩, ⟨569, true, (64453/200000)⟩, ⟨146, true, (87329/250000)⟩, ⟨247, true, (319011/1000000)⟩, ⟨247, false, (142867/250000)⟩, ⟨14, true, (169053/500000)⟩, ⟨13, true, (328421/1000000)⟩, ⟨249, true, (140383/200000)⟩, ⟨124, true, (144631/200000)⟩, ⟨127, true, (211643/1000000)⟩, ⟨17, true, (76053/500000)⟩, ⟨16, true, (142421/1000000)⟩, ⟨56, false, (596573/1000000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨13, false, (329259376553/500000000000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 33, 34, 52, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [39, 48, 25, 66, 11, 50, 13], ⟨468, true, (50607/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [27, 43, 61, 63, 12, 47, 0], ⟨478, true, (99981/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [38, 50, 16, 60, 10, 49, 2], ⟨679, true, (102073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [38, 12, 58, 59, 25, 8], ⟨126, true, (38079/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [38, 48, 27, 21, 8, 55], ⟨347, true, (3449/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [39, 49, 28, 22, 26, 15], ⟨479, true, (110717/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [24, 8, 59, 62, 74, 25, 30], ⟨16, true, (142507/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [38, 1, 54, 2, 27, 26, 68], ⟨17, true, (6087/40000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (6087/40000)⟩, ⟨16, true, (142507/1000000)⟩, ⟨479, true, (110717/1000000)⟩, ⟨347, true, (3449/20000)⟩, ⟨126, true, (38079/250000)⟩, ⟨679, true, (102073/1000000)⟩, ⟨478, true, (99981/1000000)⟩, ⟨468, true, (50607/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [39, 2, 55, 3, 56, 24, 9], ⟨167, true, (123317/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 0, 11, 53, 54, 52, 24], ⟨579, true, (127213/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [37, 7, 4, 12, 32, 6, 22], ⟨127, true, (211671/1000000)⟩⟩, ⟨.polynomial 31, [64, 2], ⟨124, true, (723167/1000000)⟩⟩, ⟨.polynomial 32, [65, 9], ⟨249, true, (701923/1000000)⟩⟩, ⟨.polynomial 33, [79, 6, 61], ⟨13, true, (328507/1000000)⟩⟩, ⟨.polynomial 34, [80, 73, 17], ⟨38, true, (153989/500000)⟩⟩, ⟨.polynomial 35, [79, 7, 59], ⟨14, true, (13527/40000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (13527/40000)⟩, ⟨38, true, (153989/500000)⟩, ⟨13, true, (328507/1000000)⟩, ⟨249, true, (701923/1000000)⟩, ⟨124, true, (723167/1000000)⟩, ⟨127, true, (211671/1000000)⟩, ⟨579, true, (127213/1000000)⟩, ⟨167, true, (123317/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 37, [50, 5, 60], ⟨247, false, (7143/12500)⟩⟩, ⟨.polynomial 38, [73, 70, 19], ⟨247, true, (39877/125000)⟩⟩, ⟨.polynomial 39, [72, 7, 25], ⟨125, true, (81393/200000)⟩⟩, ⟨.polynomial 40, [73, 27, 9], ⟨259, true, (23447/62500)⟩⟩, ⟨.polynomial 41, [64, 22, 11], ⟨146, true, (349333/1000000)⟩⟩, ⟨.polynomial 42, [63, 11, 18], ⟨569, true, (161143/500000)⟩⟩, ⟨.polynomial 3, [10, 77, 78, 3, 57], ⟨126, true, (76161/500000)⟩⟩, ⟨.polynomial 4, [79, 3, 10, 78, 58], ⟨269, true, (14517/100000)⟩⟩]
def state34 : List Endpoint := [⟨269, true, (14517/100000)⟩, ⟨126, true, (76161/500000)⟩, ⟨569, true, (161143/500000)⟩, ⟨146, true, (349333/1000000)⟩, ⟨259, true, (23447/62500)⟩, ⟨125, true, (81393/200000)⟩, ⟨247, true, (39877/125000)⟩, ⟨247, false, (7143/12500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨269, true, (14517/100000)⟩, ⟨126, true, (76161/500000)⟩, ⟨569, true, (161143/500000)⟩, ⟨146, true, (349333/1000000)⟩, ⟨259, true, (23447/62500)⟩, ⟨247, true, (39877/125000)⟩, ⟨247, false, (7143/12500)⟩, ⟨14, true, (13527/40000)⟩, ⟨38, true, (153989/500000)⟩, ⟨13, true, (328507/1000000)⟩, ⟨249, true, (701923/1000000)⟩, ⟨124, true, (723167/1000000)⟩, ⟨127, true, (211671/1000000)⟩, ⟨17, true, (6087/40000)⟩, ⟨679, true, (102073/1000000)⟩, ⟨478, true, (99981/1000000)⟩, ⟨179, true, (95309/1000000)⟩, ⟨245, true, (2301/6250)⟩, ⟨456, true, (2277/12500)⟩, ⟨149, true, (49721/500000)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨259, false, (751519/1000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨28, false, (595625338043/1100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 21, 22, 24, 30, 33, 34, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 47, [5, 19, 10, 36, 27], ⟨479, true, (110719/1000000)⟩⟩, ⟨.polynomial 8, [59, 20, 52, 12, 32], ⟨129, true, (101663/1000000)⟩⟩, ⟨.polynomial 9, [11, 37, 53, 42, 32], ⟨139, true, (22949/200000)⟩⟩, ⟨.polynomial 11, [13, 38, 1, 40, 28], ⟨149, true, (99443/1000000)⟩⟩, ⟨.polynomial 44, [48, 0, 18, 15, 4, 40, 25], ⟨279, true, (19369/125000)⟩⟩, ⟨.polynomial 45, [22, 21, 42, 17, 9, 41, 31], ⟨157, true, (51153/500000)⟩⟩, ⟨.polynomial 27, [51, 18, 0], ⟨125, true, (406977/1000000)⟩⟩, ⟨.polynomial 46, [55, 13], ⟨234, true, (7697/62500)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (7697/62500)⟩, ⟨125, true, (406977/1000000)⟩, ⟨157, true, (51153/500000)⟩, ⟨279, true, (19369/125000)⟩, ⟨149, true, (99443/1000000)⟩, ⟨139, true, (22949/200000)⟩, ⟨129, true, (101663/1000000)⟩, ⟨479, true, (110719/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [41, 51, 58, 65, 62, 13, 23], ⟨467, true, (133017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [41, 32, 62, 65, 60, 6, 44], ⟨169, true, (24983/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 32, 62, 65, 61, 7, 45], ⟨179, true, (9531/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [40, 50, 12, 60, 6, 49, 0], ⟨679, true, (4083/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [40, 30, 58, 59, 23, 5], ⟨126, true, (152323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [40, 49, 25, 18, 5, 55], ⟨347, true, (172453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [20, 5, 58, 61, 72, 21, 27], ⟨16, true, (142531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 14, 53, 1, 24, 22, 66], ⟨17, true, (30439/200000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (30439/200000)⟩, ⟨16, true, (142531/1000000)⟩, ⟨347, true, (172453/1000000)⟩, ⟨126, true, (152323/1000000)⟩, ⟨679, true, (4083/40000)⟩, ⟨179, true, (9531/100000)⟩, ⟨169, true, (24983/250000)⟩, ⟨467, true, (133017/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [40, 15, 54, 2, 55, 19, 6], ⟨167, true, (123319/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [38, 0, 8, 53, 54, 52, 19], ⟨579, true, (7951/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [38, 6, 17, 9, 29, 5, 16], ⟨127, true, (105839/500000)⟩⟩, ⟨.polynomial 31, [63, 2], ⟨124, true, (723169/1000000)⟩⟩, ⟨.polynomial 32, [64, 8], ⟨249, true, (28077/40000)⟩⟩, ⟨.polynomial 33, [77, 6, 60], ⟨13, true, (328531/1000000)⟩⟩, ⟨.polynomial 35, [76, 6, 58], ⟨14, true, (67639/200000)⟩⟩, ⟨.polynomial 37, [50, 4, 59], ⟨247, false, (571433/1000000)⟩⟩]
def state37 : List Endpoint := [⟨247, false, (571433/1000000)⟩, ⟨14, true, (67639/200000)⟩, ⟨13, true, (328531/1000000)⟩, ⟨249, true, (28077/40000)⟩, ⟨124, true, (723169/1000000)⟩, ⟨127, true, (105839/500000)⟩, ⟨579, true, (7951/62500)⟩, ⟨167, true, (123319/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [71, 68, 15], ⟨247, true, (319017/1000000)⟩⟩, ⟨.polynomial 39, [70, 6, 19], ⟨125, true, (50873/125000)⟩⟩, ⟨.polynomial 40, [71, 21, 8], ⟨259, true, (5862/15625)⟩⟩, ⟨.polynomial 41, [63, 18, 10], ⟨146, true, (43667/125000)⟩⟩, ⟨.polynomial 42, [62, 10, 16], ⟨569, true, (322291/1000000)⟩⟩, ⟨.polynomial 3, [9, 75, 76, 3, 57], ⟨126, true, (38081/250000)⟩⟩, ⟨.polynomial 4, [77, 3, 9, 76, 58], ⟨269, true, (145173/1000000)⟩⟩, ⟨.polynomial 47, [6, 27, 10, 67, 58], ⟨479, true, (346/3125)⟩⟩]
def state38 : List Endpoint := [⟨479, true, (346/3125)⟩, ⟨269, true, (145173/1000000)⟩, ⟨126, true, (38081/250000)⟩, ⟨569, true, (322291/1000000)⟩, ⟨146, true, (43667/125000)⟩, ⟨259, true, (5862/15625)⟩, ⟨125, true, (50873/125000)⟩, ⟨247, true, (319017/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨479, true, (346/3125)⟩, ⟨269, true, (145173/1000000)⟩, ⟨126, true, (38081/250000)⟩, ⟨569, true, (322291/1000000)⟩, ⟨146, true, (43667/125000)⟩, ⟨259, true, (5862/15625)⟩, ⟨247, true, (319017/1000000)⟩, ⟨247, false, (571433/1000000)⟩, ⟨14, true, (67639/200000)⟩, ⟨13, true, (328531/1000000)⟩, ⟨124, true, (723169/1000000)⟩, ⟨127, true, (105839/500000)⟩, ⟨679, true, (4083/40000)⟩, ⟨179, true, (9531/100000)⟩, ⟨467, true, (133017/1000000)⟩, ⟨149, true, (99443/1000000)⟩, ⟨38, true, (153989/500000)⟩, ⟨245, true, (2301/6250)⟩, ⟨456, true, (2277/12500)⟩, ⟨469, false, (39227/62500)⟩, ⟨146, false, (623189/1000000)⟩, ⟨357, true, (141363/1000000)⟩, ⟨356, true, (166363/1000000)⟩, ⟨349, false, (82567528327/100000000000)⟩, ⟨249, false, (438209/500000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (658520778307/1000000000000)⟩, ⟨15, false, (329259376553/500000000000)⟩, ⟨14, false, (376253/500000)⟩, ⟨35, false, (875101/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (483991546739/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (437705409203/1000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 20, 21, 23, 28, 40, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 8, [52, 15, 46, 10, 29], ⟨129, true, (3177/31250)⟩⟩, ⟨.polynomial 9, [10, 32, 47, 37, 29], ⟨139, true, (114749/1000000)⟩⟩, ⟨.polynomial 44, [41, 17, 14, 12, 3, 34, 22], ⟨279, true, (30991/200000)⟩⟩, ⟨.polynomial 45, [20, 16, 36, 14, 8, 35, 27], ⟨157, true, (102309/1000000)⟩⟩, ⟨.polynomial 27, [44, 15, 0], ⟨125, true, (406987/1000000)⟩⟩, ⟨.polynomial 46, [48, 12], ⟨234, true, (61577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [36, 28, 54, 57, 52, 4, 37], ⟨169, true, (49967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [37, 28, 54, 57, 53, 5, 38], ⟨179, true, (95311/1000000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (95311/1000000)⟩, ⟨169, true, (49967/500000)⟩, ⟨234, true, (61577/500000)⟩, ⟨125, true, (406987/1000000)⟩, ⟨157, true, (102309/1000000)⟩, ⟨279, true, (30991/200000)⟩, ⟨139, true, (114749/1000000)⟩, ⟨129, true, (3177/31250)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [35, 43, 10, 52, 5, 42, 0], ⟨679, true, (25519/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [35, 27, 50, 51, 19, 4], ⟨126, true, (6093/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [35, 42, 21, 16, 4, 48], ⟨347, true, (86227/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 11, 45, 0, 20, 19, 57], ⟨17, true, (152201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [35, 12, 46, 1, 47, 16, 5], ⟨167, true, (3083/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 0, 27, 45, 46, 44, 16], ⟨579, true, (127217/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 5, 14, 28, 24, 4, 13], ⟨127, true, (1323/6250)⟩⟩, ⟨.polynomial 31, [54, 2], ⟨124, true, (72317/100000)⟩⟩]
def state40 : List Endpoint := [⟨124, true, (72317/100000)⟩, ⟨127, true, (1323/6250)⟩, ⟨579, true, (127217/1000000)⟩, ⟨167, true, (3083/25000)⟩, ⟨17, true, (152201/1000000)⟩, ⟨347, true, (86227/500000)⟩, ⟨126, true, (6093/40000)⟩, ⟨679, true, (25519/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨124, true, (72317/100000)⟩, ⟨127, true, (1323/6250)⟩, ⟨579, true, (127217/1000000)⟩, ⟨17, true, (152201/1000000)⟩, ⟨126, true, (6093/40000)⟩, ⟨679, true, (25519/250000)⟩, ⟨279, true, (30991/200000)⟩, ⟨467, true, (133017/1000000)⟩, ⟨149, true, (99443/1000000)⟩, ⟨38, true, (153989/500000)⟩, ⟨146, false, (623189/1000000)⟩, ⟨124, false, (13689228649/15625000000)⟩, ⟨245, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 4, 6, 7, 13, 30, 31, 32, 36, 41, 42, 47, 48, 51, 53, 55, 56, 57, 58, 59, 60, 61, 65, 67, 68, 69] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 32, [17, 5], ⟨249, true, (350963/500000)⟩⟩, ⟨.polynomial 35, [25, 4, 15], ⟨14, true, (338201/1000000)⟩⟩, ⟨.polynomial 36, [24, 6, 17], ⟨123, true, (13533/40000)⟩⟩, ⟨.polynomial 37, [14, 4, 17], ⟨247, false, (571431/1000000)⟩⟩, ⟨.polynomial 40, [22, 10, 6], ⟨259, true, (93793/250000)⟩⟩, ⟨.polynomial 4, [25, 0, 4, 24, 17], ⟨269, true, (72587/500000)⟩⟩, ⟨.polynomial 44, [23, 14, 11, 6, 0, 20, 16], ⟨279, true, (154957/1000000)⟩⟩, ⟨.polynomial 48, [25, 0, 9], ⟨259, true, (187587/500000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (187587/500000)⟩, ⟨279, true, (154957/1000000)⟩, ⟨269, true, (72587/500000)⟩, ⟨259, true, (93793/250000)⟩, ⟨247, false, (571431/1000000)⟩, ⟨123, true, (13533/40000)⟩, ⟨14, true, (338201/1000000)⟩, ⟨249, true, (350963/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [4, 15, 25, 28, 34, 6, 11], ⟨16, true, (142541/1000000)⟩⟩, ⟨.polynomial 33, [34, 0, 24], ⟨13, true, (328541/1000000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (328541/1000000)⟩, ⟨16, true, (142541/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-328541/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-13533/40000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-350963/500000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-72317/100000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-187587/500000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-72587/500000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-154957/1000000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153989/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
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
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (328541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((328541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (13533/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((13533/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (350963/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((350963/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (72317/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((72317/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (187587/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((187587/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (72587/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((72587/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (154957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((154957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (153989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12397/100000),(25009/50000)), ((6183/50000),(243921/500000)), ((530039/1000000),(873823/1000000)), ((84897/200000),(873823/1000000)), ((498819/1000000),(873823/1000000)), ((579477/1000000),(87603/100000)), ((268819/1000000),(322007/500000)), ((12397/100000),(22787/50000)), ((139301/500000),(697029/1000000)), ((371911/1000000),(24453/31250)), ((710061/1000000),1), ((136969/1000000),(31657/55000)), ((6183/50000),(498851/1000000)), ((187251/250000),1)]

def box0 : Box := [((123747/1000000),(500821/1000000)), ((61791/500000),(488997/1000000)), ((132463/250000),(875101/1000000)), ((212227/500000),(875101/1000000)), ((124689/250000),(875101/1000000)), ((577781/1000000),(876253/1000000)), ((67189/250000),(645383/1000000)), ((123747/1000000),(229307/500000)), ((278539/1000000),(21867/31250)), ((185621/500000),(782953/1000000)), ((353121/500000),1), ((32629/250000),(31657/55000)), ((61791/500000),(499927/1000000)), ((186961/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(500821/1000000)⟩, ⟨1,1,false,(488997/1000000)⟩, ⟨2,13,true,(186961/250000)⟩, ⟨3,5,true,(577781/1000000)⟩, ⟨4,4,true,(124689/250000)⟩, ⟨4,12,false,(499927/1000000)⟩, ⟨5,6,true,(67189/250000)⟩, ⟨6,8,true,(278539/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpppm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123747/1000000),(500821/1000000)), ((61791/500000),(488997/1000000)), ((132463/250000),(34961/40000)), ((212227/500000),(875101/1000000)), ((124689/250000),(875101/1000000)), ((577781/1000000),(876253/1000000)), ((67189/250000),(644281/1000000)), ((61963/500000),(456071/1000000)), ((278539/1000000),(698291/1000000)), ((185621/500000),(782933/1000000)), ((141931/200000),1), ((4277/31250),(31657/55000)), ((61791/500000),(499927/1000000)), ((186961/250000),1)]
def cutGroup1 : List Cut := [⟨7,9,false,(782933/1000000)⟩, ⟨8,7,false,(456071/1000000)⟩, ⟨9,8,false,(698291/1000000)⟩, ⟨10,11,true,(4277/31250)⟩, ⟨11,2,false,(34961/40000)⟩, ⟨11,10,true,(141931/200000)⟩, ⟨12,7,true,(61963/500000)⟩, ⟨13,6,false,(644281/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((61963/500000),(500821/1000000)), ((24729/200000),(488997/1000000)), ((132463/250000),(34961/40000)), ((212227/500000),(34961/40000)), ((124689/250000),(34961/40000)), ((577781/1000000),(438037/500000)), ((67189/250000),(644281/1000000)), ((61963/500000),(113997/250000)), ((278539/1000000),(698291/1000000)), ((18589/50000),(782933/1000000)), ((141931/200000),1), ((4277/31250),(31657/55000)), ((24729/200000),(499927/1000000)), ((186961/250000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(18589/50000)⟩, ⟨8,7,false,(113997/250000)⟩, ⟨15,4,false,(34961/40000)⟩, ⟨16,0,true,(61963/500000)⟩, ⟨17,5,false,(438037/500000)⟩, ⟨18,12,true,(24729/200000)⟩, ⟨19,1,true,(24729/200000)⟩, ⟨20,3,false,(34961/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123937/1000000),(25009/50000)), ((24729/200000),(243921/500000)), ((132501/250000),(34961/40000)), ((84897/200000),(34961/40000)), ((124689/250000),(34961/40000)), ((579477/1000000),(438037/500000)), ((67189/250000),(644281/1000000)), ((61963/500000),(113997/250000)), ((278539/1000000),(698291/1000000)), ((18589/50000),(782933/1000000)), ((141931/200000),1), ((136969/1000000),(31657/55000)), ((24729/200000),(499927/1000000)), ((187251/250000),1)]
def cutGroup3 : List Cut := [⟨21,3,true,(84897/200000)⟩, ⟨22,2,true,(132501/250000)⟩, ⟨23,0,true,(123937/1000000)⟩, ⟨10,11,true,(136969/1000000)⟩, ⟨0,0,false,(25009/50000)⟩, ⟨1,1,false,(243921/500000)⟩, ⟨2,13,true,(187251/250000)⟩, ⟨3,5,true,(579477/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123937/1000000),(25009/50000)), ((24729/200000),(243921/500000)), ((132501/250000),(873823/1000000)), ((84897/200000),(34961/40000)), ((498819/1000000),(34961/40000)), ((579477/1000000),(876063/1000000)), ((268819/1000000),(322007/500000)), ((12397/100000),(113997/250000)), ((278539/1000000),(698291/1000000)), ((18589/50000),(782933/1000000)), ((710061/1000000),1), ((136969/1000000),(31657/55000)), ((24729/200000),(498851/1000000)), ((187251/250000),1)]
def cutGroup4 : List Cut := [⟨4,4,true,(498819/1000000)⟩, ⟨4,12,false,(498851/1000000)⟩, ⟨11,2,false,(873823/1000000)⟩, ⟨11,10,true,(710061/1000000)⟩, ⟨24,5,false,(876063/1000000)⟩, ⟨12,7,true,(12397/100000)⟩, ⟨13,6,false,(322007/500000)⟩, ⟨5,6,true,(268819/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12397/100000),(25009/50000)), ((24729/200000),(243921/500000)), ((132501/250000),(873823/1000000)), ((84897/200000),(34961/40000)), ((498819/1000000),(873823/1000000)), ((579477/1000000),(87603/100000)), ((268819/1000000),(322007/500000)), ((12397/100000),(22787/50000)), ((139301/500000),(697029/1000000)), ((371911/1000000),(24453/31250)), ((710061/1000000),1), ((136969/1000000),(31657/55000)), ((24729/200000),(498851/1000000)), ((187251/250000),1)]
def cutGroup5 : List Cut := [⟨14,9,true,(371911/1000000)⟩, ⟨6,8,true,(139301/500000)⟩, ⟨7,9,false,(24453/31250)⟩, ⟨8,7,false,(22787/50000)⟩, ⟨9,8,false,(697029/1000000)⟩, ⟨15,4,false,(873823/1000000)⟩, ⟨16,0,true,(12397/100000)⟩, ⟨17,5,false,(87603/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨18,12,true,(6183/50000)⟩, ⟨19,1,true,(6183/50000)⟩, ⟨20,3,false,(873823/1000000)⟩, ⟨22,2,true,(530039/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  exact coordinate_bounds p hbox hs hstate42


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-27266745973/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-157326161/62500000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((933355569/500000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-747499441/31250000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-44067107017/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((25258918803/550000000000))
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

def seeds : List Endpoint := [⟨359, false, (750163/1000000)⟩, ⟨358, false, (1341809327/2750000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨134, false, (874860203927/1000000000000)⟩, ⟨128, false, (46138211781/55000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (750163/1000000)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨235, false, (750163/1000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (311337313633/550000000000)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨25, false, (34045098829/50000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (97669704213/1000000000000)⟩, ⟨145, true, (125070893533/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (341056011843/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,9) true (750163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((750163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (1341809327/2750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((1341809327/2750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (825064316917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((825064316917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874860203927/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874860203927/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (46138211781/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((46138211781/55000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (750163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((750163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (43817/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((43817/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43787854119/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43787854119/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (750163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((750163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (65716529289/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((65716529289/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (750163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((750163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32858366269/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32858366269/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (37603/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((37603/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (311337313633/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((311337313633/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (32858366269/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((32858366269/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873823/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873823/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (147665147791/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((147665147791/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (34045098829/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((34045098829/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (341229374203/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((341229374203/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (97669704213/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-97669704213/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (125070893533/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125070893533/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (2513446717/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-2513446717/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (27752589099/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27752589099/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (341056011843/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-341056011843/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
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
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [50, 45, 33], ⟨245, true, (283669/1000000)⟩⟩, ⟨.polynomial 1, [7, 51, 41], ⟨469, false, (34517/50000)⟩⟩, ⟨.polynomial 2, [58, 50, 55, 53, 6], ⟨234, true, (107869/1000000)⟩⟩, ⟨.polynomial 3, [54, 48, 53, 49, 11], ⟨126, true, (139507/1000000)⟩⟩, ⟨.polynomial 4, [54, 47, 51, 49, 12], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [75, 41, 73, 42, 21], ⟨356, true, (169351/1000000)⟩⟩, ⟨.polynomial 6, [57, 38, 54, 40, 14], ⟨148, true, (27599/250000)⟩⟩, ⟨.polynomial 7, [55, 38, 54, 39, 15], ⟨489, true, (106073/1000000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (106073/1000000)⟩, ⟨148, true, (27599/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (139507/1000000)⟩, ⟨234, true, (107869/1000000)⟩, ⟨469, false, (34517/50000)⟩, ⟨245, true, (283669/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 37, 67, 59, 21], ⟨129, true, (2433/25000)⟩⟩, ⟨.polynomial 9, [78, 35, 68, 46, 21], ⟨139, true, (110621/1000000)⟩⟩, ⟨.polynomial 10, [76, 42, 70, 48, 11], ⟨48, true, (21271/200000)⟩⟩, ⟨.polynomial 11, [58, 37, 2, 42, 16], ⟨149, true, (49051/500000)⟩⟩, ⟨.polynomial 12, [48, 59, 35, 9, 2, 62, 19], ⟨369, true, (969/10000)⟩⟩, ⟨.polynomial 13, [35, 10, 48, 64, 3, 62, 19], ⟨137, true, (24063/200000)⟩⟩, ⟨.polynomial 14, [83, 59, 50, 87, 82, 60, 25], ⟨16, true, (55729/500000)⟩⟩, ⟨.polynomial 15, [43, 87, 72, 66, 4, 11, 19], ⟨46, true, (20987/200000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (20987/200000)⟩, ⟨16, true, (55729/500000)⟩, ⟨137, true, (24063/200000)⟩, ⟨369, true, (969/10000)⟩, ⟨149, true, (49051/500000)⟩, ⟨48, true, (21271/200000)⟩, ⟨139, true, (110621/1000000)⟩, ⟨129, true, (2433/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 52, 61, 55, 66, 53, 26], ⟨456, true, (87061/500000)⟩⟩, ⟨.polynomial 17, [67, 3, 59, 56, 66, 53, 27], ⟨467, true, (119349/1000000)⟩⟩, ⟨.polynomial 18, [91, 53, 62, 83, 79, 70, 18], ⟨27, true, (20753/200000)⟩⟩, ⟨.polynomial 19, [73, 7, 54, 70, 71, 49, 22], ⟨279, true, (67359/500000)⟩⟩, ⟨.polynomial 20, [71, 41, 8, 62, 11, 2, 26], ⟨167, true, (48657/500000)⟩⟩, ⟨.polynomial 21, [72, 42, 51, 16, 70, 44, 19], ⟨127, true, (29749/200000)⟩⟩, ⟨.polynomial 22, [93, 6, 72], ⟨24, true, (58187/200000)⟩⟩, ⟨.polynomial 23, [91, 8, 59], ⟨13, true, (148729/500000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (148729/500000)⟩, ⟨24, true, (58187/200000)⟩, ⟨127, true, (29749/200000)⟩, ⟨167, true, (48657/500000)⟩, ⟨279, true, (67359/500000)⟩, ⟨27, true, (20753/200000)⟩, ⟨467, true, (119349/1000000)⟩, ⟨456, true, (87061/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [79, 69, 18], ⟨235, true, (355351/1000000)⟩⟩, ⟨.polynomial 25, [80, 21, 61], ⟨123, true, (325507/1000000)⟩⟩, ⟨.polynomial 26, [76, 71, 9], ⟨245, true, (180061/500000)⟩⟩, ⟨.polynomial 27, [77, 69, 9], ⟨247, true, (305349/1000000)⟩⟩, ⟨.polynomial 28, [58, 10, 7], ⟨146, true, (309663/1000000)⟩⟩, ⟨.polynomial 29, [4, 37], ⟨234, true, (115671/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 80, 14, 101, 96, 83, 68], ⟨368, true, (59173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 75, 92, 12, 101, 6], ⟨357, true, (35831/250000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (35831/250000)⟩, ⟨368, true, (59173/500000)⟩, ⟨234, true, (115671/1000000)⟩, ⟨146, true, (309663/1000000)⟩, ⟨247, true, (305349/1000000)⟩, ⟨245, true, (180061/500000)⟩, ⟨123, true, (325507/1000000)⟩, ⟨235, true, (355351/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 76, 93, 13, 21, 80, 64], ⟨478, true, (11853/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 74, 90, 104, 96, 5, 0], ⟨467, true, (130093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 28, 96, 102, 93, 24, 60], ⟨169, true, (49313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 3, 96, 102, 94, 25, 61], ⟨179, true, (759/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [52, 72, 21, 104, 25, 74, 29], ⟨468, true, (97351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 73, 33, 92, 17, 72, 1], ⟨679, true, (99169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 25, 33, 93, 110, 14, 97], ⟨16, true, (128743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [47, 22, 84, 89, 46, 73], ⟨146, false, (622827/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (622827/1000000)⟩, ⟨16, true, (128743/1000000)⟩, ⟨679, true, (99169/1000000)⟩, ⟨468, true, (97351/1000000)⟩, ⟨179, true, (759/8000)⟩, ⟨169, true, (49313/500000)⟩, ⟨467, true, (130093/1000000)⟩, ⟨478, true, (11853/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, false, (622827/1000000)⟩, ⟨16, true, (128743/1000000)⟩, ⟨679, true, (99169/1000000)⟩, ⟨468, true, (97351/1000000)⟩, ⟨179, true, (759/8000)⟩, ⟨169, true, (49313/500000)⟩, ⟨467, true, (130093/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨368, true, (59173/500000)⟩, ⟨234, true, (115671/1000000)⟩, ⟨146, true, (309663/1000000)⟩, ⟨247, true, (305349/1000000)⟩, ⟨245, true, (180061/500000)⟩, ⟨123, true, (325507/1000000)⟩, ⟨13, true, (148729/500000)⟩, ⟨24, true, (58187/200000)⟩, ⟨127, true, (29749/200000)⟩, ⟨279, true, (67359/500000)⟩, ⟨456, true, (87061/500000)⟩, ⟨149, true, (49051/500000)⟩, ⟨129, true, (2433/25000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨126, true, (139507/1000000)⟩, ⟨358, false, (1341809327/2750000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨128, false, (46138211781/55000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (311337313633/550000000000)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨25, false, (34045098829/50000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125070893533/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 28, 31, 32, 34, 36, 41, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 87, 88, 90, 91, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 107, 108, 110, 111, 112] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [30, 18, 57, 60, 28, 46], ⟨469, false, (25103/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [30, 46, 17, 12, 10, 54], ⟨347, true, (83553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [31, 47, 18, 13, 60, 21], ⟨479, true, (107903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [28, 0, 52, 1, 17, 74, 70], ⟨17, true, (4397/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 1, 53, 2, 54, 14, 9], ⟨167, true, (118561/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [5, 0, 11, 50, 20, 81, 80], ⟨27, true, (65339/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 1, 12, 51, 52, 49, 47], ⟨579, true, (120773/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 9, 4, 13, 68, 30, 27], ⟨127, true, (9943/50000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (9943/50000)⟩, ⟨579, true, (120773/1000000)⟩, ⟨27, true, (65339/500000)⟩, ⟨167, true, (118561/1000000)⟩, ⟨17, true, (4397/31250)⟩, ⟨479, true, (107903/1000000)⟩, ⟨347, true, (83553/500000)⟩, ⟨469, false, (25103/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [82, 43], ⟨58, true, (389581/1000000)⟩⟩, ⟨.polynomial 31, [64, 4], ⟨124, true, (718411/1000000)⟩⟩, ⟨.polynomial 32, [65, 12], ⟨249, true, (699019/1000000)⟩⟩, ⟨.polynomial 33, [84, 12, 61], ⟨13, true, (314743/1000000)⟩⟩, ⟨.polynomial 34, [85, 77, 20], ⟨38, true, (152173/500000)⟩⟩, ⟨.polynomial 35, [83, 9, 58], ⟨14, true, (20419/62500)⟩⟩, ⟨.polynomial 36, [43, 6, 59], ⟨247, false, (291949/500000)⟩⟩, ⟨.polynomial 37, [75, 70, 21], ⟨247, true, (316093/1000000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (316093/1000000)⟩, ⟨247, false, (291949/500000)⟩, ⟨14, true, (20419/62500)⟩, ⟨38, true, (152173/500000)⟩, ⟨13, true, (314743/1000000)⟩, ⟨249, true, (699019/1000000)⟩, ⟨124, true, (718411/1000000)⟩, ⟨58, true, (389581/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [72, 8, 60], ⟨125, true, (19243/50000)⟩⟩, ⟨.polynomial 39, [73, 34, 10], ⟨259, true, (348491/1000000)⟩⟩, ⟨.polynomial 40, [63, 24, 13], ⟨146, true, (170827/500000)⟩⟩, ⟨.polynomial 41, [61, 12, 21], ⟨569, true, (156471/500000)⟩⟩, ⟨.polynomial 2, [33, 79, 82, 10, 46], ⟨234, true, (115731/1000000)⟩⟩, ⟨.polynomial 3, [11, 78, 81, 4, 51], ⟨126, true, (148701/1000000)⟩⟩, ⟨.polynomial 4, [82, 4, 11, 79, 52], ⟨269, true, (70593/500000)⟩⟩, ⟨.polynomial 42, [2, 44, 12, 75, 48], ⟨248, true, (93671/1000000)⟩⟩]
def state7 : List Endpoint := [⟨248, true, (93671/1000000)⟩, ⟨269, true, (70593/500000)⟩, ⟨126, true, (148701/1000000)⟩, ⟨234, true, (115731/1000000)⟩, ⟨569, true, (156471/500000)⟩, ⟨146, true, (170827/500000)⟩, ⟨259, true, (348491/1000000)⟩, ⟨125, true, (19243/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [14, 71, 0, 72, 54], ⟨148, true, (7113/62500)⟩⟩, ⟨.polynomial 7, [1, 71, 14, 72, 55], ⟨489, true, (2671/25000)⟩⟩, ⟨.polynomial 8, [102, 45, 93, 16, 59], ⟨129, true, (10097/100000)⟩⟩, ⟨.polynomial 9, [15, 70, 94, 78, 59], ⟨139, true, (723/6250)⟩⟩, ⟨.polynomial 10, [15, 75, 19, 80, 52], ⟨48, true, (132263/1000000)⟩⟩, ⟨.polynomial 11, [18, 72, 2, 75, 56], ⟨149, true, (99177/1000000)⟩⟩, ⟨.polynomial 15, [33, 106, 95, 20, 1, 8, 56], ⟨46, true, (56941/500000)⟩⟩, ⟨.polynomial 16, [43, 81, 88, 84, 91, 82, 62], ⟨456, true, (184941/1000000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (184941/1000000)⟩, ⟨46, true, (56941/500000)⟩, ⟨149, true, (99177/1000000)⟩, ⟨48, true, (132263/1000000)⟩, ⟨139, true, (723/6250)⟩, ⟨129, true, (10097/100000)⟩, ⟨489, true, (2671/25000)⟩, ⟨148, true, (7113/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [87, 2, 34, 22, 9, 77, 32], ⟨279, true, (150279/1000000)⟩⟩, ⟨.polynomial 44, [45, 37, 79, 25, 15, 78, 61], ⟨157, true, (48537/500000)⟩⟩, ⟨.polynomial 26, [94, 91, 2], ⟨245, true, (370941/1000000)⟩⟩, ⟨.polynomial 45, [91, 27, 1], ⟨125, true, (194467/500000)⟩⟩, ⟨.polynomial 46, [99, 21], ⟨234, true, (23951/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [77, 97, 6, 112, 76, 71], ⟨56, false, (118891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 98, 7, 113, 25, 100, 90], ⟨368, true, (609/5000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [78, 95, 107, 33, 10, 15, 86], ⟨478, true, (49227/500000)⟩⟩]
def state9 : List Endpoint := [⟨478, true, (49227/500000)⟩, ⟨368, true, (609/5000)⟩, ⟨56, false, (118891/200000)⟩, ⟨234, true, (23951/200000)⟩, ⟨125, true, (194467/500000)⟩, ⟨245, true, (370941/1000000)⟩, ⟨157, true, (48537/500000)⟩, ⟨279, true, (150279/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨478, true, (49227/500000)⟩, ⟨368, true, (609/5000)⟩, ⟨56, false, (118891/200000)⟩, ⟨234, true, (23951/200000)⟩, ⟨125, true, (194467/500000)⟩, ⟨245, true, (370941/1000000)⟩, ⟨157, true, (48537/500000)⟩, ⟨279, true, (150279/1000000)⟩, ⟨456, true, (184941/1000000)⟩, ⟨149, true, (99177/1000000)⟩, ⟨48, true, (132263/1000000)⟩, ⟨139, true, (723/6250)⟩, ⟨129, true, (10097/100000)⟩, ⟨489, true, (2671/25000)⟩, ⟨148, true, (7113/62500)⟩, ⟨126, true, (148701/1000000)⟩, ⟨569, true, (156471/500000)⟩, ⟨146, true, (170827/500000)⟩, ⟨247, true, (316093/1000000)⟩, ⟨247, false, (291949/500000)⟩, ⟨14, true, (20419/62500)⟩, ⟨13, true, (314743/1000000)⟩, ⟨249, true, (699019/1000000)⟩, ⟨124, true, (718411/1000000)⟩, ⟨58, true, (389581/1000000)⟩, ⟨127, true, (9943/50000)⟩, ⟨17, true, (4397/31250)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨16, true, (128743/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨358, false, (1341809327/2750000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨128, false, (46138211781/55000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨25, false, (34045098829/50000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125070893533/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 36, 39, 40, 41, 47, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 115, 116] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 59, 67, 75, 72, 18, 0], ⟨467, true, (132583/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 32, 72, 75, 70, 12, 50], ⟨169, true, (100241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 32, 72, 75, 71, 13, 51], ⟨179, true, (95413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 58, 32, 77, 13, 60, 17], ⟨468, true, (101501/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [6, 52, 72, 74, 14, 56, 0], ⟨478, true, (12559/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 60, 20, 71, 12, 59, 2], ⟨679, true, (101447/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [44, 14, 68, 69, 29, 10], ⟨126, true, (597/4000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [44, 57, 32, 25, 10, 65], ⟨347, true, (43247/250000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (43247/250000)⟩, ⟨126, true, (597/4000)⟩, ⟨679, true, (101447/1000000)⟩, ⟨478, true, (12559/125000)⟩, ⟨468, true, (101501/1000000)⟩, ⟨179, true, (95413/1000000)⟩, ⟨169, true, (100241/1000000)⟩, ⟨467, true, (132583/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [45, 58, 33, 26, 30, 17], ⟨479, true, (27507/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [28, 8, 69, 72, 85, 29, 35], ⟨16, true, (137821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 1, 64, 2, 31, 30, 79], ⟨17, true, (148913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 2, 65, 3, 66, 28, 9], ⟨167, true, (61273/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [40, 0, 11, 62, 63, 61, 28], ⟨579, true, (125841/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [40, 7, 4, 12, 36, 6, 25], ⟨127, true, (209243/1000000)⟩⟩, ⟨.polynomial 31, [74, 2], ⟨124, true, (180599/250000)⟩⟩, ⟨.polynomial 32, [75, 9], ⟨249, true, (701297/1000000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (701297/1000000)⟩, ⟨124, true, (180599/250000)⟩, ⟨127, true, (209243/1000000)⟩, ⟨579, true, (125841/1000000)⟩, ⟨167, true, (61273/500000)⟩, ⟨17, true, (148913/1000000)⟩, ⟨16, true, (137821/1000000)⟩, ⟨479, true, (27507/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 33, [90, 6, 71], ⟨13, true, (323821/1000000)⟩⟩, ⟨.polynomial 34, [91, 84, 18], ⟨38, true, (1539/5000)⟩⟩, ⟨.polynomial 35, [90, 7, 68], ⟨14, true, (334913/1000000)⟩⟩, ⟨.polynomial 36, [56, 5, 69], ⟨247, false, (114703/200000)⟩⟩, ⟨.polynomial 37, [83, 80, 19], ⟨247, true, (318583/1000000)⟩⟩, ⟨.polynomial 38, [82, 7, 27], ⟨125, true, (399317/1000000)⟩⟩, ⟨.polynomial 39, [83, 29, 9], ⟨259, true, (2307/6250)⟩⟩, ⟨.polynomial 40, [73, 22, 11], ⟨146, true, (348129/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (348129/1000000)⟩, ⟨259, true, (2307/6250)⟩, ⟨125, true, (399317/1000000)⟩, ⟨247, true, (318583/1000000)⟩, ⟨247, false, (114703/200000)⟩, ⟨14, true, (334913/1000000)⟩, ⟨38, true, (1539/5000)⟩, ⟨13, true, (323821/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 41, [72, 11, 18], ⟨569, true, (10009/31250)⟩⟩, ⟨.polynomial 3, [10, 87, 88, 3, 63], ⟨126, true, (151187/1000000)⟩⟩, ⟨.polynomial 4, [89, 3, 10, 88, 64], ⟨269, true, (144273/1000000)⟩⟩, ⟨.polynomial 42, [30, 40, 11, 84, 60], ⟨248, true, (23639/250000)⟩⟩, ⟨.polynomial 6, [13, 80, 0, 81, 66], ⟨148, true, (22901/200000)⟩⟩, ⟨.polynomial 7, [1, 80, 13, 81, 67], ⟨489, true, (107267/1000000)⟩⟩, ⟨.polynomial 8, [106, 39, 99, 15, 71], ⟨129, true, (25399/250000)⟩⟩, ⟨.polynomial 9, [14, 80, 100, 87, 71], ⟨139, true, (29241/250000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (29241/250000)⟩, ⟨129, true, (25399/250000)⟩, ⟨489, true, (107267/1000000)⟩, ⟨148, true, (22901/200000)⟩, ⟨248, true, (23639/250000)⟩, ⟨269, true, (144273/1000000)⟩, ⟨126, true, (151187/1000000)⟩, ⟨569, true, (10009/31250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨139, true, (29241/250000)⟩, ⟨129, true, (25399/250000)⟩, ⟨489, true, (107267/1000000)⟩, ⟨148, true, (22901/200000)⟩, ⟨269, true, (144273/1000000)⟩, ⟨126, true, (151187/1000000)⟩, ⟨569, true, (10009/31250)⟩, ⟨146, true, (348129/1000000)⟩, ⟨259, true, (2307/6250)⟩, ⟨247, true, (318583/1000000)⟩, ⟨247, false, (114703/200000)⟩, ⟨14, true, (334913/1000000)⟩, ⟨38, true, (1539/5000)⟩, ⟨13, true, (323821/1000000)⟩, ⟨249, true, (701297/1000000)⟩, ⟨124, true, (180599/250000)⟩, ⟨127, true, (209243/1000000)⟩, ⟨17, true, (148913/1000000)⟩, ⟨16, true, (137821/1000000)⟩, ⟨679, true, (101447/1000000)⟩, ⟨478, true, (12559/125000)⟩, ⟨468, true, (101501/1000000)⟩, ⟨179, true, (95413/1000000)⟩, ⟨245, true, (370941/1000000)⟩, ⟨58, true, (389581/1000000)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨358, false, (1341809327/2750000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨128, false, (46138211781/55000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨25, false, (34045098829/50000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125070893533/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 26, 27, 28, 29, 37, 56, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 10, [12, 49, 24, 54, 29], ⟨48, true, (132921/1000000)⟩⟩, ⟨.polynomial 11, [15, 47, 2, 49, 33], ⟨149, true, (99537/1000000)⟩⟩, ⟨.polynomial 15, [23, 75, 66, 17, 1, 7, 33], ⟨46, true, (23059/200000)⟩⟩, ⟨.polynomial 16, [26, 55, 62, 58, 63, 56, 39], ⟨456, true, (23309/125000)⟩⟩, ⟨.polynomial 43, [61, 2, 23, 19, 8, 51, 30], ⟨279, true, (15407/100000)⟩⟩, ⟨.polynomial 44, [28, 27, 53, 21, 13, 52, 38], ⟨157, true, (25441/250000)⟩⟩, ⟨.polynomial 26, [66, 65, 2], ⟨245, true, (46559/125000)⟩⟩, ⟨.polynomial 45, [65, 23, 1], ⟨125, true, (404007/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (404007/1000000)⟩, ⟨245, true, (46559/125000)⟩, ⟨157, true, (25441/250000)⟩, ⟨279, true, (15407/100000)⟩, ⟨456, true, (23309/125000)⟩, ⟨46, true, (23059/200000)⟩, ⟨149, true, (99537/1000000)⟩, ⟨48, true, (132921/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 46, [70, 18], ⟨234, true, (61293/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [53, 69, 6, 81, 52, 48], ⟨56, false, (148609/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 70, 7, 82, 22, 71, 64], ⟨368, true, (122271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [53, 67, 75, 83, 80, 20, 31], ⟨467, true, (33341/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 40, 80, 83, 78, 12, 58], ⟨169, true, (100651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 40, 80, 83, 79, 13, 59], ⟨179, true, (1911/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [54, 66, 32, 85, 13, 68, 17], ⟨468, true, (25423/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 60, 80, 82, 14, 64, 0], ⟨478, true, (20121/200000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (20121/200000)⟩, ⟨468, true, (25423/250000)⟩, ⟨179, true, (1911/20000)⟩, ⟨169, true, (100651/1000000)⟩, ⟨467, true, (33341/250000)⟩, ⟨368, true, (122271/1000000)⟩, ⟨56, false, (148609/250000)⟩, ⟨234, true, (61293/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 68, 21, 79, 11, 67, 2], ⟨679, true, (102003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [52, 13, 76, 77, 32, 9], ⟨126, true, (151819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [52, 65, 34, 27, 9, 73], ⟨347, true, (174551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [53, 66, 35, 28, 33, 17], ⟨479, true, (55341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [30, 8, 77, 80, 93, 31, 37], ⟨16, true, (70647/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [51, 1, 72, 2, 34, 32, 87], ⟨17, true, (2363/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 2, 73, 3, 74, 29, 9], ⟨167, true, (7711/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [49, 0, 11, 70, 71, 69, 29], ⟨579, true, (63469/500000)⟩⟩]
def state16 : List Endpoint := [⟨579, true, (63469/500000)⟩, ⟨167, true, (7711/62500)⟩, ⟨17, true, (2363/15625)⟩, ⟨16, true, (70647/500000)⟩, ⟨479, true, (55341/500000)⟩, ⟨347, true, (174551/1000000)⟩, ⟨126, true, (151819/1000000)⟩, ⟨679, true, (102003/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [49, 7, 4, 12, 39, 6, 25], ⟨127, true, (42271/200000)⟩⟩, ⟨.polynomial 31, [82, 2], ⟨124, true, (361613/500000)⟩⟩, ⟨.polynomial 32, [83, 9], ⟨249, true, (701853/1000000)⟩⟩, ⟨.polynomial 33, [98, 6, 79], ⟨13, true, (163647/500000)⟩⟩, ⟨.polynomial 34, [99, 92, 17], ⟨38, true, (308271/1000000)⟩⟩, ⟨.polynomial 35, [98, 7, 76], ⟨14, true, (21077/62500)⟩⟩, ⟨.polynomial 36, [64, 5, 77], ⟨247, false, (571403/1000000)⟩⟩, ⟨.polynomial 37, [91, 88, 19], ⟨247, true, (79841/250000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (79841/250000)⟩, ⟨247, false, (571403/1000000)⟩, ⟨14, true, (21077/62500)⟩, ⟨38, true, (308271/1000000)⟩, ⟨13, true, (163647/500000)⟩, ⟨249, true, (701853/1000000)⟩, ⟨124, true, (361613/500000)⟩, ⟨127, true, (42271/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨247, true, (79841/250000)⟩, ⟨247, false, (571403/1000000)⟩, ⟨14, true, (21077/62500)⟩, ⟨38, true, (308271/1000000)⟩, ⟨13, true, (163647/500000)⟩, ⟨249, true, (701853/1000000)⟩, ⟨124, true, (361613/500000)⟩, ⟨127, true, (42271/200000)⟩, ⟨579, true, (63469/500000)⟩, ⟨167, true, (7711/62500)⟩, ⟨17, true, (2363/15625)⟩, ⟨16, true, (70647/500000)⟩, ⟨679, true, (102003/1000000)⟩, ⟨478, true, (20121/200000)⟩, ⟨468, true, (25423/250000)⟩, ⟨179, true, (1911/20000)⟩, ⟨467, true, (33341/250000)⟩, ⟨234, true, (61293/500000)⟩, ⟨245, true, (46559/125000)⟩, ⟨157, true, (25441/250000)⟩, ⟨279, true, (15407/100000)⟩, ⟨149, true, (99537/1000000)⟩, ⟨489, true, (107267/1000000)⟩, ⟨58, true, (389581/1000000)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨358, false, (1341809327/2750000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨128, false, (46138211781/55000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨25, false, (34045098829/50000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125070893533/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 23, 25, 26, 27, 30, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 38, [57, 7, 19], ⟨125, true, (406119/1000000)⟩⟩, ⟨.polynomial 39, [58, 21, 9], ⟨259, true, (46751/125000)⟩⟩, ⟨.polynomial 40, [48, 18, 11], ⟨146, true, (17487/50000)⟩⟩, ⟨.polynomial 41, [47, 11, 15], ⟨569, true, (321941/1000000)⟩⟩, ⟨.polynomial 3, [10, 62, 63, 3, 38], ⟨126, true, (19027/125000)⟩⟩, ⟨.polynomial 4, [64, 3, 10, 63, 39], ⟨269, true, (145007/1000000)⟩⟩, ⟨.polynomial 42, [23, 28, 11, 59, 35], ⟨248, true, (95049/1000000)⟩⟩, ⟨.polynomial 6, [13, 55, 0, 56, 41], ⟨148, true, (114707/1000000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (114707/1000000)⟩, ⟨248, true, (95049/1000000)⟩, ⟨269, true, (145007/1000000)⟩, ⟨126, true, (19027/125000)⟩, ⟨569, true, (321941/1000000)⟩, ⟨146, true, (17487/50000)⟩, ⟨259, true, (46751/125000)⟩, ⟨125, true, (406119/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [1, 55, 13, 56, 42], ⟨489, true, (6713/62500)⟩⟩, ⟨.polynomial 8, [81, 30, 74, 15, 46], ⟨129, true, (101743/1000000)⟩⟩, ⟨.polynomial 9, [14, 55, 75, 62, 46], ⟨139, true, (7341/62500)⟩⟩, ⟨.polynomial 10, [14, 59, 34, 64, 39], ⟨48, true, (133011/1000000)⟩⟩, ⟨.polynomial 11, [17, 57, 2, 59, 43], ⟨149, true, (12453/125000)⟩⟩, ⟨.polynomial 15, [27, 85, 76, 19, 1, 8, 43], ⟨46, true, (115587/1000000)⟩⟩, ⟨.polynomial 16, [32, 65, 72, 68, 73, 66, 49], ⟨456, true, (186689/1000000)⟩⟩, ⟨.polynomial 43, [71, 2, 27, 21, 9, 61, 40], ⟨279, true, (154973/1000000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (154973/1000000)⟩, ⟨456, true, (186689/1000000)⟩, ⟨46, true, (115587/1000000)⟩, ⟨149, true, (12453/125000)⟩, ⟨48, true, (133011/1000000)⟩, ⟨139, true, (7341/62500)⟩, ⟨129, true, (101743/1000000)⟩, ⟨489, true, (6713/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [34, 31, 63, 23, 14, 62, 48], ⟨157, true, (25683/250000)⟩⟩, ⟨.polynomial 26, [76, 75, 2], ⟨245, true, (372689/1000000)⟩⟩, ⟨.polynomial 45, [75, 25, 1], ⟨125, true, (407087/1000000)⟩⟩, ⟨.polynomial 46, [80, 20], ⟨234, true, (61581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [63, 79, 6, 91, 62, 58], ⟨56, false, (9288/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 80, 7, 92, 24, 81, 74], ⟨368, true, (24467/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 77, 85, 93, 90, 22, 35], ⟨467, true, (66761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 50, 90, 93, 88, 12, 68], ⟨169, true, (12601/125000)⟩⟩]
def state20 : List Endpoint := [⟨169, true, (12601/125000)⟩, ⟨467, true, (66761/500000)⟩, ⟨368, true, (24467/200000)⟩, ⟨56, false, (9288/15625)⟩, ⟨234, true, (61581/500000)⟩, ⟨125, true, (407087/1000000)⟩, ⟨245, true, (372689/1000000)⟩, ⟨157, true, (25683/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 50, 90, 93, 89, 13, 69], ⟨179, true, (47801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 76, 36, 95, 13, 78, 17], ⟨468, true, (50867/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 70, 90, 92, 14, 74, 0], ⟨478, true, (50313/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 78, 22, 89, 11, 77, 2], ⟨679, true, (51069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [62, 13, 86, 87, 34, 9], ⟨126, true, (76173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [62, 75, 36, 29, 9, 83], ⟨347, true, (5469/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 76, 37, 30, 35, 17], ⟨479, true, (55431/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 8, 87, 90, 103, 33, 41], ⟨16, true, (35557/250000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (35557/250000)⟩, ⟨479, true, (55431/500000)⟩, ⟨347, true, (5469/31250)⟩, ⟨126, true, (76173/500000)⟩, ⟨679, true, (51069/500000)⟩, ⟨478, true, (50313/500000)⟩, ⟨468, true, (50867/500000)⟩, ⟨179, true, (47801/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨16, true, (35557/250000)⟩, ⟨479, true, (55431/500000)⟩, ⟨347, true, (5469/31250)⟩, ⟨126, true, (76173/500000)⟩, ⟨679, true, (51069/500000)⟩, ⟨478, true, (50313/500000)⟩, ⟨468, true, (50867/500000)⟩, ⟨179, true, (47801/500000)⟩, ⟨169, true, (12601/125000)⟩, ⟨467, true, (66761/500000)⟩, ⟨368, true, (24467/200000)⟩, ⟨234, true, (61581/500000)⟩, ⟨245, true, (372689/1000000)⟩, ⟨157, true, (25683/250000)⟩, ⟨279, true, (154973/1000000)⟩, ⟨149, true, (12453/125000)⟩, ⟨129, true, (101743/1000000)⟩, ⟨489, true, (6713/62500)⟩, ⟨569, true, (321941/1000000)⟩, ⟨146, true, (17487/50000)⟩, ⟨14, true, (21077/62500)⟩, ⟨13, true, (163647/500000)⟩, ⟨124, true, (361613/500000)⟩, ⟨58, true, (389581/1000000)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨358, false, (1341809327/2750000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨128, false, (46138211781/55000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨25, false, (34045098829/50000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125070893533/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 19, 22, 23, 28, 29, 34, 36, 38, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [29, 1, 50, 2, 21, 20, 65], ⟨17, true, (152011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [30, 2, 51, 3, 52, 20, 9], ⟨167, true, (24719/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 0, 11, 48, 49, 47, 20], ⟨579, true, (25437/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [27, 7, 4, 12, 25, 6, 19], ⟨127, true, (52957/250000)⟩⟩, ⟨.polynomial 31, [60, 2], ⟨124, true, (144689/200000)⟩⟩, ⟨.polynomial 32, [61, 9], ⟨249, true, (175497/250000)⟩⟩, ⟨.polynomial 33, [76, 6, 57], ⟨13, true, (82057/250000)⟩⟩, ⟨.polynomial 34, [77, 70, 17], ⟨38, true, (61667/200000)⟩⟩]
def state22 : List Endpoint := [⟨38, true, (61667/200000)⟩, ⟨13, true, (82057/250000)⟩, ⟨249, true, (175497/250000)⟩, ⟨124, true, (144689/200000)⟩, ⟨127, true, (52957/250000)⟩, ⟨579, true, (25437/200000)⟩, ⟨167, true, (24719/200000)⟩, ⟨17, true, (152011/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [76, 7, 54], ⟨14, true, (338011/1000000)⟩⟩, ⟨.polynomial 36, [42, 5, 55], ⟨247, false, (57093/100000)⟩⟩, ⟨.polynomial 37, [69, 66, 19], ⟨247, true, (159761/500000)⟩⟩, ⟨.polynomial 38, [68, 7, 24], ⟨125, true, (10189/25000)⟩⟩, ⟨.polynomial 39, [69, 26, 9], ⟨259, true, (187579/500000)⟩⟩, ⟨.polynomial 40, [59, 22, 11], ⟨146, true, (350117/1000000)⟩⟩, ⟨.polynomial 41, [58, 11, 18], ⟨569, true, (322323/1000000)⟩⟩, ⟨.polynomial 3, [10, 73, 74, 3, 49], ⟨126, true, (152439/1000000)⟩⟩]
def state23 : List Endpoint := [⟨126, true, (152439/1000000)⟩, ⟨569, true, (322323/1000000)⟩, ⟨146, true, (350117/1000000)⟩, ⟨259, true, (187579/500000)⟩, ⟨125, true, (10189/25000)⟩, ⟨247, true, (159761/500000)⟩, ⟨247, false, (57093/100000)⟩, ⟨14, true, (338011/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 4, [75, 3, 10, 74, 50], ⟨269, true, (7259/50000)⟩⟩, ⟨.polynomial 42, [28, 34, 11, 70, 46], ⟨248, true, (2379/25000)⟩⟩, ⟨.polynomial 6, [13, 66, 0, 67, 52], ⟨148, true, (28689/250000)⟩⟩, ⟨.polynomial 7, [1, 66, 13, 67, 53], ⟨489, true, (107441/1000000)⟩⟩, ⟨.polynomial 8, [92, 35, 85, 15, 57], ⟨129, true, (5089/50000)⟩⟩, ⟨.polynomial 9, [14, 66, 86, 73, 57], ⟨139, true, (29397/250000)⟩⟩, ⟨.polynomial 10, [14, 70, 45, 75, 50], ⟨48, true, (133023/1000000)⟩⟩, ⟨.polynomial 11, [17, 68, 2, 70, 54], ⟨149, true, (19929/200000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (19929/200000)⟩, ⟨48, true, (133023/1000000)⟩, ⟨139, true, (29397/250000)⟩, ⟨129, true, (5089/50000)⟩, ⟨489, true, (107441/1000000)⟩, ⟨148, true, (28689/250000)⟩, ⟨248, true, (2379/25000)⟩, ⟨269, true, (7259/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [30, 96, 87, 19, 1, 8, 54], ⟨46, true, (57827/500000)⟩⟩, ⟨.polynomial 16, [37, 76, 83, 79, 84, 77, 60], ⟨456, true, (1167/6250)⟩⟩, ⟨.polynomial 43, [82, 2, 30, 21, 9, 72, 51], ⟨279, true, (31039/200000)⟩⟩, ⟨.polynomial 44, [39, 34, 74, 23, 14, 73, 59], ⟨157, true, (2059/20000)⟩⟩, ⟨.polynomial 26, [87, 86, 2], ⟨245, true, (4659/12500)⟩⟩, ⟨.polynomial 45, [86, 25, 1], ⟨125, true, (203889/500000)⟩⟩, ⟨.polynomial 46, [91, 20], ⟨234, true, (123291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [74, 90, 6, 102, 73, 69], ⟨56, false, (594431/1000000)⟩⟩]
def state25 : List Endpoint := [⟨56, false, (594431/1000000)⟩, ⟨234, true, (123291/1000000)⟩, ⟨125, true, (203889/500000)⟩, ⟨245, true, (4659/12500)⟩, ⟨157, true, (2059/20000)⟩, ⟨279, true, (31039/200000)⟩, ⟨456, true, (1167/6250)⟩, ⟨46, true, (57827/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 91, 7, 103, 24, 92, 85], ⟨368, true, (15293/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 88, 96, 104, 101, 22, 38], ⟨467, true, (133553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 61, 101, 104, 99, 12, 79], ⟨169, true, (2017/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 61, 101, 104, 100, 13, 80], ⟨179, true, (1494/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [75, 87, 36, 106, 13, 89, 17], ⟨468, true, (50871/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 81, 101, 103, 14, 85, 0], ⟨478, true, (100629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 89, 22, 100, 11, 88, 2], ⟨679, true, (102171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [73, 13, 97, 98, 34, 9], ⟨126, true, (152469/1000000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (152469/1000000)⟩, ⟨679, true, (102171/1000000)⟩, ⟨478, true, (100629/1000000)⟩, ⟨468, true, (50871/500000)⟩, ⟨179, true, (1494/15625)⟩, ⟨169, true, (2017/20000)⟩, ⟨467, true, (133553/1000000)⟩, ⟨368, true, (15293/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨126, true, (152469/1000000)⟩, ⟨679, true, (102171/1000000)⟩, ⟨478, true, (100629/1000000)⟩, ⟨468, true, (50871/500000)⟩, ⟨179, true, (1494/15625)⟩, ⟨169, true, (2017/20000)⟩, ⟨467, true, (133553/1000000)⟩, ⟨368, true, (15293/125000)⟩, ⟨56, false, (594431/1000000)⟩, ⟨234, true, (123291/1000000)⟩, ⟨245, true, (4659/12500)⟩, ⟨157, true, (2059/20000)⟩, ⟨279, true, (31039/200000)⟩, ⟨149, true, (19929/200000)⟩, ⟨129, true, (5089/50000)⟩, ⟨489, true, (107441/1000000)⟩, ⟨569, true, (322323/1000000)⟩, ⟨146, true, (350117/1000000)⟩, ⟨247, true, (159761/500000)⟩, ⟨247, false, (57093/100000)⟩, ⟨14, true, (338011/1000000)⟩, ⟨13, true, (82057/250000)⟩, ⟨249, true, (175497/250000)⟩, ⟨124, true, (144689/200000)⟩, ⟨127, true, (52957/250000)⟩, ⟨17, true, (152011/1000000)⟩, ⟨58, true, (389581/1000000)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨358, false, (1341809327/2750000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨128, false, (46138211781/55000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (125070893533/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 19, 20, 25, 26, 29, 30, 31, 33, 34, 35, 36, 39, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [36, 47, 24, 18, 9, 55], ⟨347, true, (87551/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [37, 48, 25, 19, 23, 14], ⟨479, true, (55451/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [21, 8, 59, 62, 75, 22, 27], ⟨16, true, (71261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 1, 54, 2, 24, 23, 69], ⟨17, true, (30447/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 2, 55, 3, 56, 21, 9], ⟨167, true, (123647/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 0, 11, 52, 53, 51, 21], ⟨579, true, (63621/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [33, 7, 4, 12, 29, 6, 20], ⟨127, true, (105973/500000)⟩⟩, ⟨.polynomial 31, [64, 2], ⟨124, true, (723497/1000000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (723497/1000000)⟩, ⟨127, true, (105973/500000)⟩, ⟨579, true, (63621/500000)⟩, ⟨167, true, (123647/1000000)⟩, ⟨17, true, (30447/200000)⟩, ⟨16, true, (71261/500000)⟩, ⟨479, true, (55451/500000)⟩, ⟨347, true, (87551/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 32, [65, 9], ⟨249, true, (702021/1000000)⟩⟩, ⟨.polynomial 33, [80, 6, 61], ⟨13, true, (164261/500000)⟩⟩, ⟨.polynomial 34, [81, 74, 17], ⟨38, true, (38543/125000)⟩⟩, ⟨.polynomial 35, [80, 7, 58], ⟨14, true, (67647/200000)⟩⟩, ⟨.polynomial 36, [48, 5, 59], ⟨247, false, (142703/250000)⟩⟩, ⟨.polynomial 37, [73, 70, 19], ⟨247, true, (319553/1000000)⟩⟩, ⟨.polynomial 38, [72, 7, 25], ⟨125, true, (50987/125000)⟩⟩, ⟨.polynomial 39, [73, 27, 9], ⟨259, true, (375437/1000000)⟩⟩]
def state28 : List Endpoint := [⟨259, true, (375437/1000000)⟩, ⟨125, true, (50987/125000)⟩, ⟨247, true, (319553/1000000)⟩, ⟨247, false, (142703/250000)⟩, ⟨14, true, (67647/200000)⟩, ⟨38, true, (38543/125000)⟩, ⟨13, true, (164261/500000)⟩, ⟨249, true, (702021/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 40, [63, 22, 11], ⟨146, true, (1751/5000)⟩⟩, ⟨.polynomial 41, [62, 11, 18], ⟨569, true, (322413/1000000)⟩⟩, ⟨.polynomial 3, [10, 77, 78, 3, 55], ⟨126, true, (38123/250000)⟩⟩, ⟨.polynomial 4, [79, 3, 10, 78, 56], ⟨269, true, (72611/500000)⟩⟩, ⟨.polynomial 42, [29, 35, 11, 74, 52], ⟨248, true, (19037/200000)⟩⟩, ⟨.polynomial 6, [13, 70, 0, 71, 58], ⟨148, true, (7173/62500)⟩⟩, ⟨.polynomial 8, [95, 35, 88, 14, 62], ⟨129, true, (10179/100000)⟩⟩, ⟨.polynomial 9, [13, 69, 89, 76, 62], ⟨139, true, (11763/100000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (11763/100000)⟩, ⟨129, true, (10179/100000)⟩, ⟨148, true, (7173/62500)⟩, ⟨248, true, (19037/200000)⟩, ⟨269, true, (72611/500000)⟩, ⟨126, true, (38123/250000)⟩, ⟨569, true, (322413/1000000)⟩, ⟨146, true, (1751/5000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 10, [13, 73, 50, 78, 55], ⟨48, true, (5321/40000)⟩⟩, ⟨.polynomial 11, [16, 71, 2, 73, 59], ⟨149, true, (1993/20000)⟩⟩, ⟨.polynomial 15, [29, 99, 90, 18, 1, 7, 59], ⟨46, true, (115669/1000000)⟩⟩, ⟨.polynomial 16, [37, 79, 86, 82, 87, 80, 65], ⟨456, true, (46681/250000)⟩⟩, ⟨.polynomial 43, [85, 2, 29, 20, 8, 75, 56], ⟨279, true, (155249/1000000)⟩⟩, ⟨.polynomial 44, [39, 33, 77, 22, 13, 76, 64], ⟨157, true, (103001/1000000)⟩⟩, ⟨.polynomial 26, [90, 89, 2], ⟨245, true, (93181/250000)⟩⟩, ⟨.polynomial 45, [89, 24, 1], ⟨125, true, (407947/1000000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (407947/1000000)⟩, ⟨245, true, (93181/250000)⟩, ⟨157, true, (103001/1000000)⟩, ⟨279, true, (155249/1000000)⟩, ⟨456, true, (46681/250000)⟩, ⟨46, true, (115669/1000000)⟩, ⟨149, true, (1993/20000)⟩, ⟨48, true, (5321/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨125, true, (407947/1000000)⟩, ⟨245, true, (93181/250000)⟩, ⟨157, true, (103001/1000000)⟩, ⟨279, true, (155249/1000000)⟩, ⟨456, true, (46681/250000)⟩, ⟨46, true, (115669/1000000)⟩, ⟨149, true, (1993/20000)⟩, ⟨48, true, (5321/40000)⟩, ⟨139, true, (11763/100000)⟩, ⟨129, true, (10179/100000)⟩, ⟨148, true, (7173/62500)⟩, ⟨126, true, (38123/250000)⟩, ⟨569, true, (322413/1000000)⟩, ⟨146, true, (1751/5000)⟩, ⟨247, true, (319553/1000000)⟩, ⟨247, false, (142703/250000)⟩, ⟨14, true, (67647/200000)⟩, ⟨38, true, (38543/125000)⟩, ⟨13, true, (164261/500000)⟩, ⟨249, true, (702021/1000000)⟩, ⟨124, true, (723497/1000000)⟩, ⟨127, true, (105973/500000)⟩, ⟨17, true, (30447/200000)⟩, ⟨16, true, (71261/500000)⟩, ⟨478, true, (100629/1000000)⟩, ⟨56, false, (594431/1000000)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨13, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨24, false, (341229374203/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 34, 40, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 46, [58, 15], ⟨234, true, (30831/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [42, 57, 6, 69, 18, 58, 51], ⟨368, true, (24469/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [42, 54, 62, 70, 67, 16, 26], ⟨467, true, (133559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [42, 32, 67, 70, 65, 11, 46], ⟨169, true, (1576/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 32, 67, 70, 66, 12, 47], ⟨179, true, (95621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [43, 53, 28, 72, 12, 55, 15], ⟨468, true, (6359/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 48, 67, 69, 13, 52, 0], ⟨478, true, (10063/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [42, 55, 18, 66, 10, 54, 2], ⟨679, true, (5109/50000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (5109/50000)⟩, ⟨478, true, (10063/100000)⟩, ⟨468, true, (6359/62500)⟩, ⟨179, true, (95621/1000000)⟩, ⟨169, true, (1576/15625)⟩, ⟨467, true, (133559/1000000)⟩, ⟨368, true, (24469/200000)⟩, ⟨234, true, (30831/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [42, 12, 63, 64, 28, 8], ⟨126, true, (76249/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [42, 53, 30, 23, 8, 60], ⟨347, true, (175121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [43, 54, 31, 24, 29, 16], ⟨479, true, (110911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [26, 8, 64, 67, 80, 27, 33], ⟨16, true, (71303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 1, 59, 2, 30, 28, 74], ⟨17, true, (152303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 2, 60, 3, 61, 26, 9], ⟨167, true, (6183/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [41, 0, 11, 58, 59, 57, 26], ⟨579, true, (25451/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [41, 7, 4, 12, 35, 6, 24], ⟨127, true, (26497/125000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (26497/125000)⟩, ⟨579, true, (25451/200000)⟩, ⟨167, true, (6183/50000)⟩, ⟨17, true, (152303/1000000)⟩, ⟨16, true, (71303/500000)⟩, ⟨479, true, (110911/1000000)⟩, ⟨347, true, (175121/1000000)⟩, ⟨126, true, (76249/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨127, true, (26497/125000)⟩, ⟨579, true, (25451/200000)⟩, ⟨167, true, (6183/50000)⟩, ⟨17, true, (152303/1000000)⟩, ⟨16, true, (71303/500000)⟩, ⟨679, true, (5109/50000)⟩, ⟨478, true, (10063/100000)⟩, ⟨179, true, (95621/1000000)⟩, ⟨467, true, (133559/1000000)⟩, ⟨368, true, (24469/200000)⟩, ⟨245, true, (93181/250000)⟩, ⟨157, true, (103001/1000000)⟩, ⟨279, true, (155249/1000000)⟩, ⟨149, true, (1993/20000)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨259, false, (750163/1000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨14, false, (37603/50000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨28, false, (147665147791/275000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 8, 9, 11, 13, 14, 17, 18, 19, 22, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 31, [38, 2], ⟨124, true, (72351/100000)⟩⟩, ⟨.polynomial 32, [39, 6], ⟨249, true, (70203/100000)⟩⟩, ⟨.polynomial 33, [52, 6, 35], ⟨13, true, (164303/500000)⟩⟩, ⟨.polynomial 34, [53, 47, 12], ⟨38, true, (61669/200000)⟩⟩, ⟨.polynomial 35, [52, 7, 34], ⟨14, true, (338303/1000000)⟩⟩, ⟨.polynomial 36, [26, 5, 35], ⟨247, false, (285391/500000)⟩⟩, ⟨.polynomial 37, [47, 44, 14], ⟨247, true, (319559/1000000)⟩⟩, ⟨.polynomial 38, [46, 7, 18], ⟨125, true, (407977/1000000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (407977/1000000)⟩, ⟨247, true, (319559/1000000)⟩, ⟨247, false, (285391/500000)⟩, ⟨14, true, (338303/1000000)⟩, ⟨38, true, (61669/200000)⟩, ⟨13, true, (164303/500000)⟩, ⟨249, true, (70203/100000)⟩, ⟨124, true, (72351/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [47, 20, 9], ⟨259, true, (23469/62500)⟩⟩, ⟨.polynomial 40, [39, 17, 11], ⟨146, true, (350219/1000000)⟩⟩, ⟨.polynomial 41, [38, 11, 15], ⟨569, true, (64487/200000)⟩⟩, ⟨.polynomial 3, [10, 51, 52, 3, 33], ⟨126, true, (19063/125000)⟩⟩, ⟨.polynomial 4, [53, 3, 10, 52, 34], ⟨269, true, (9077/62500)⟩⟩, ⟨.polynomial 8, [65, 26, 58, 12, 38], ⟨129, true, (3181/31250)⟩⟩, ⟨.polynomial 9, [11, 43, 59, 48, 38], ⟨139, true, (117641/1000000)⟩⟩, ⟨.polynomial 11, [13, 44, 1, 46, 34], ⟨149, true, (24913/250000)⟩⟩]
def state34 : List Endpoint := [⟨149, true, (24913/250000)⟩, ⟨139, true, (117641/1000000)⟩, ⟨129, true, (3181/31250)⟩, ⟨269, true, (9077/62500)⟩, ⟨126, true, (19063/125000)⟩, ⟨569, true, (64487/200000)⟩, ⟨146, true, (350219/1000000)⟩, ⟨259, true, (23469/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 16, [26, 49, 56, 52, 57, 50, 39], ⟨456, true, (7469/40000)⟩⟩, ⟨.polynomial 43, [55, 1, 22, 16, 4, 47, 32], ⟨279, true, (155263/1000000)⟩⟩, ⟨.polynomial 44, [28, 25, 49, 18, 9, 48, 38], ⟨157, true, (51507/500000)⟩⟩, ⟨.polynomial 26, [60, 59, 2], ⟨245, true, (14909/40000)⟩⟩, ⟨.polynomial 45, [59, 20, 1], ⟨125, true, (40799/100000)⟩⟩, ⟨.polynomial 46, [63, 15], ⟨234, true, (30833/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 59, 66, 73, 70, 15, 28], ⟨467, true, (3339/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 40, 70, 73, 68, 8, 52], ⟨169, true, (100867/1000000)⟩⟩]
def state35 : List Endpoint := [⟨169, true, (100867/1000000)⟩, ⟨467, true, (3339/25000)⟩, ⟨234, true, (30833/250000)⟩, ⟨125, true, (40799/100000)⟩, ⟨245, true, (14909/40000)⟩, ⟨157, true, (51507/500000)⟩, ⟨279, true, (155263/1000000)⟩, ⟨456, true, (7469/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 40, 70, 73, 69, 9, 53], ⟨179, true, (47811/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 58, 13, 68, 7, 57, 0], ⟨679, true, (51091/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [48, 9, 66, 67, 25, 5], ⟨126, true, (76253/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [48, 57, 27, 20, 5, 63], ⟨347, true, (1401/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [49, 58, 28, 21, 26, 12], ⟨479, true, (110913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [23, 6, 67, 70, 81, 24, 32], ⟨16, true, (14263/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 1, 62, 2, 27, 25, 75], ⟨17, true, (76161/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 2, 63, 3, 64, 21, 7], ⟨167, true, (123663/1000000)⟩⟩]
def state36 : List Endpoint := [⟨167, true, (123663/1000000)⟩, ⟨17, true, (76161/500000)⟩, ⟨16, true, (14263/100000)⟩, ⟨479, true, (110913/1000000)⟩, ⟨347, true, (1401/8000)⟩, ⟨126, true, (76253/500000)⟩, ⟨679, true, (51091/500000)⟩, ⟨179, true, (47811/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨167, true, (123663/1000000)⟩, ⟨17, true, (76161/500000)⟩, ⟨16, true, (14263/100000)⟩, ⟨479, true, (110913/1000000)⟩, ⟨126, true, (76253/500000)⟩, ⟨679, true, (51091/500000)⟩, ⟨179, true, (47811/500000)⟩, ⟨467, true, (3339/25000)⟩, ⟨245, true, (14909/40000)⟩, ⟨279, true, (155263/1000000)⟩, ⟨456, true, (7469/40000)⟩, ⟨149, true, (24913/250000)⟩, ⟨129, true, (3181/31250)⟩, ⟨569, true, (64487/200000)⟩, ⟨38, true, (61669/200000)⟩, ⟨124, true, (72351/100000)⟩, ⟨469, false, (25103/40000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨249, false, (43817/50000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27752589099/62500000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 9, 12, 14, 15, 16, 18, 21, 28, 31, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [17, 0, 7, 28, 29, 27, 13], ⟨579, true, (127259/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [17, 6, 4, 8, 16, 5, 13], ⟨127, true, (211983/1000000)⟩⟩, ⟨.polynomial 31, [37, 2], ⟨124, true, (723513/1000000)⟩⟩, ⟨.polynomial 32, [38, 8], ⟨249, true, (43877/62500)⟩⟩, ⟨.polynomial 33, [51, 6, 35], ⟨13, true, (32863/100000)⟩⟩, ⟨.polynomial 35, [50, 6, 33], ⟨14, true, (169161/500000)⟩⟩, ⟨.polynomial 36, [28, 4, 34], ⟨247, false, (22831/40000)⟩⟩, ⟨.polynomial 37, [45, 42, 14], ⟨247, true, (7989/25000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (7989/25000)⟩, ⟨247, false, (22831/40000)⟩, ⟨14, true, (169161/500000)⟩, ⟨13, true, (32863/100000)⟩, ⟨249, true, (43877/62500)⟩, ⟨124, true, (723513/1000000)⟩, ⟨127, true, (211983/1000000)⟩, ⟨579, true, (127259/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 39, [44, 17, 7], ⟨259, true, (187761/500000)⟩⟩, ⟨.polynomial 40, [37, 16, 9], ⟨146, true, (350223/1000000)⟩⟩, ⟨.polynomial 4, [48, 1, 6, 47, 33], ⟨269, true, (29047/200000)⟩⟩, ⟨.polynomial 47, [3, 22, 7, 39, 33], ⟨479, true, (55457/500000)⟩⟩, ⟨.polynomial 43, [47, 23, 17, 9, 1, 40, 29], ⟨279, true, (155267/1000000)⟩⟩, ⟨.polynomial 44, [21, 19, 42, 11, 4, 41, 34], ⟨157, true, (103017/1000000)⟩⟩, ⟨.polynomial 45, [50, 12, 0], ⟨125, true, (51/125)⟩⟩, ⟨.polynomial 48, [51, 2, 14], ⟨259, true, (187763/500000)⟩⟩]
def state38 : List Endpoint := [⟨259, true, (187763/500000)⟩, ⟨125, true, (51/125)⟩, ⟨157, true, (103017/1000000)⟩, ⟨279, true, (155267/1000000)⟩, ⟨479, true, (55457/500000)⟩, ⟨269, true, (29047/200000)⟩, ⟨146, true, (350223/1000000)⟩, ⟨259, true, (187761/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 46, [55, 9], ⟨234, true, (61667/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [40, 27, 54, 55, 14, 2], ⟨126, true, (38127/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [41, 28, 55, 56, 14, 2], ⟨269, true, (36309/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [41, 47, 17, 11, 2, 53], ⟨347, true, (87563/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [13, 27, 55, 58, 68, 14, 21], ⟨16, true, (142637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 9, 51, 1, 16, 15, 63], ⟨17, true, (19041/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [38, 27, 10, 29, 19, 4, 34], ⟨127, true, (13249/62500)⟩⟩, ⟨.polynomial 33, [70, 2, 54], ⟨13, true, (328637/1000000)⟩⟩]
def state39 : List Endpoint := [⟨13, true, (328637/1000000)⟩, ⟨127, true, (13249/62500)⟩, ⟨17, true, (19041/125000)⟩, ⟨16, true, (142637/1000000)⟩, ⟨347, true, (87563/500000)⟩, ⟨269, true, (36309/250000)⟩, ⟨126, true, (38127/250000)⟩, ⟨234, true, (61667/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨13, true, (328637/1000000)⟩, ⟨127, true, (13249/62500)⟩, ⟨17, true, (19041/125000)⟩, ⟨347, true, (87563/500000)⟩, ⟨269, true, (36309/250000)⟩, ⟨126, true, (38127/250000)⟩, ⟨279, true, (155267/1000000)⟩, ⟨479, true, (55457/500000)⟩, ⟨146, true, (350223/1000000)⟩, ⟨579, true, (127259/1000000)⟩, ⟨467, true, (3339/25000)⟩, ⟨149, true, (24913/250000)⟩, ⟨38, true, (61669/200000)⟩, ⟨146, false, (622827/1000000)⟩, ⟨357, true, (35831/250000)⟩, ⟨356, true, (169351/1000000)⟩, ⟨349, false, (825064316917/1000000000000)⟩, ⟨124, false, (43787854119/50000000000)⟩, ⟨123, false, (65716529289/100000000000)⟩, ⟨15, false, (32858366269/50000000000)⟩, ⟨35, false, (873823/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (2513446717/5000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 4, 5, 6, 11, 12, 14, 23, 31, 35, 38, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 35, [36, 2, 22], ⟨14, true, (42291/125000)⟩⟩, ⟨.polynomial 49, [32, 6, 25], ⟨123, true, (84627/250000)⟩⟩, ⟨.polynomial 36, [19, 3, 24], ⟨247, false, (285387/500000)⟩⟩, ⟨.polynomial 9, [3, 24, 36, 28, 22], ⟨139, true, (58823/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [24, 19, 39, 42, 37, 0, 25], ⟨169, true, (100869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [25, 19, 39, 42, 38, 1, 26], ⟨179, true, (95623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [24, 30, 11, 37, 12, 29, 0], ⟨679, true, (102183/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [4, 17, 34, 36, 46, 6, 9], ⟨16, true, (142639/1000000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (142639/1000000)⟩, ⟨679, true, (102183/1000000)⟩, ⟨179, true, (95623/1000000)⟩, ⟨169, true, (100869/1000000)⟩, ⟨139, true, (58823/500000)⟩, ⟨247, false, (285387/500000)⟩, ⟨123, true, (84627/250000)⟩, ⟨14, true, (42291/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [24, 15, 31, 11, 32, 16, 3], ⟨167, true, (7729/62500)⟩⟩, ⟨.polynomial 31, [36, 0], ⟨124, true, (361757/500000)⟩⟩, ⟨.polynomial 32, [37, 3], ⟨249, true, (702033/1000000)⟩⟩, ⟨.polynomial 33, [49, 3, 35], ⟨13, true, (328639/1000000)⟩⟩, ⟨.polynomial 43, [39, 23, 5, 2, 16, 34, 25], ⟨279, true, (38817/250000)⟩⟩, ⟨.polynomial 48, [41, 0, 22], ⟨259, true, (375527/1000000)⟩⟩]
def state41 : List Endpoint := [⟨259, true, (375527/1000000)⟩, ⟨279, true, (38817/250000)⟩, ⟨13, true, (328639/1000000)⟩, ⟨249, true, (702033/1000000)⟩, ⟨124, true, (361757/500000)⟩, ⟨167, true, (7729/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-61669/200000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-328639/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-84627/250000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-702033/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-361757/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-375527/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-36309/250000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-38817/250000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (61669/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((61669/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (328639/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((328639/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (84627/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((84627/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (702033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((702033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (361757/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((361757/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (375527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((375527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (36309/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((36309/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (38817/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((38817/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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

def terminalBox : Box := [((124031/1000000),(49973/100000)), ((4947/40000),(97409/200000)), ((265043/500000),(873443/1000000)), ((849/2000),(873443/1000000)), ((249601/500000),(873443/1000000)), ((1816/3125),(875969/1000000)), ((268911/1000000),(321801/500000)), ((124031/1000000),(455549/1000000)), ((278943/1000000),(696347/1000000)), ((74423/200000),(195569/250000)), ((35557/50000),1), ((69319/500000),(31657/55000)), ((4947/40000),(124489/250000)), ((374921/500000),1)]

def box0 : Box := [((12397/100000),(499937/1000000)), ((6183/50000),(121853/250000)), ((530039/1000000),(27299/31250)), ((84897/200000),(873823/1000000)), ((499187/1000000),(873823/1000000)), ((580587/1000000),(87603/100000)), ((268819/1000000),(322007/500000)), ((12397/100000),(22787/50000)), ((139301/500000),(697029/1000000)), ((371911/1000000),(24453/31250)), ((710061/1000000),1), ((138253/1000000),(31657/55000)), ((6183/50000),(62287/125000)), ((749487/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(138253/1000000)⟩, ⟨1,0,false,(499937/1000000)⟩, ⟨2,1,false,(121853/250000)⟩, ⟨3,13,true,(749487/1000000)⟩, ⟨4,5,true,(580587/1000000)⟩, ⟨5,4,true,(499187/1000000)⟩, ⟨5,12,false,(62287/125000)⟩, ⟨6,2,false,(27299/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12397/100000),(499937/1000000)), ((6183/50000),(121853/250000)), ((530039/1000000),(27299/31250)), ((84897/200000),(873823/1000000)), ((499187/1000000),(873823/1000000)), ((580587/1000000),(87603/100000)), ((8403/31250),(643741/1000000)), ((24803/200000),(455633/1000000)), ((17433/62500),(697029/1000000)), ((74409/200000),(156483/200000)), ((710823/1000000),1), ((138253/1000000),(31657/55000)), ((6183/50000),(62287/125000)), ((749487/1000000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(710823/1000000)⟩, ⟨7,7,true,(24803/200000)⟩, ⟨8,6,false,(643741/1000000)⟩, ⟨9,6,true,(8403/31250)⟩, ⟨10,9,true,(74409/200000)⟩, ⟨11,8,true,(17433/62500)⟩, ⟨12,9,false,(156483/200000)⟩, ⟨13,7,false,(455633/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24803/200000),(499937/1000000)), ((4947/40000),(121853/250000)), ((530039/1000000),(27299/31250)), ((849/2000),(27299/31250)), ((499187/1000000),(27299/31250)), ((580587/1000000),(175197/200000)), ((8403/31250),(643741/1000000)), ((24803/200000),(455633/1000000)), ((17433/62500),(348373/500000)), ((74409/200000),(156483/200000)), ((710823/1000000),1), ((138253/1000000),(31657/55000)), ((4947/40000),(62287/125000)), ((749487/1000000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(348373/500000)⟩, ⟨15,4,false,(27299/31250)⟩, ⟨16,0,true,(24803/200000)⟩, ⟨17,5,false,(175197/200000)⟩, ⟨18,12,true,(4947/40000)⟩, ⟨19,1,true,(4947/40000)⟩, ⟨20,3,false,(27299/31250)⟩, ⟨21,3,true,(849/2000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24803/200000),(249891/500000)), ((4947/40000),(487137/1000000)), ((265037/500000),(27299/31250)), ((849/2000),(27299/31250)), ((249601/500000),(27299/31250)), ((290493/500000),(175197/200000)), ((8403/31250),(643741/1000000)), ((24803/200000),(455633/1000000)), ((17433/62500),(348373/500000)), ((74409/200000),(156483/200000)), ((710823/1000000),1), ((138493/1000000),(31657/55000)), ((4947/40000),(498041/1000000)), ((2343/3125),1)]
def cutGroup3 : List Cut := [⟨22,2,true,(265037/500000)⟩, ⟨0,11,true,(138493/1000000)⟩, ⟨1,0,false,(249891/500000)⟩, ⟨2,1,false,(487137/1000000)⟩, ⟨3,13,true,(2343/3125)⟩, ⟨4,5,true,(290493/500000)⟩, ⟨5,4,true,(249601/500000)⟩, ⟨5,12,false,(498041/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24803/200000),(249891/500000)), ((4947/40000),(487137/1000000)), ((265037/500000),(873483/1000000)), ((849/2000),(27299/31250)), ((249601/500000),(27299/31250)), ((290493/500000),(175197/200000)), ((268911/1000000),(643641/1000000)), ((124031/1000000),(455633/1000000)), ((278943/1000000),(348373/500000)), ((74419/200000),(782311/1000000)), ((355517/500000),1), ((138493/1000000),(31657/55000)), ((4947/40000),(498041/1000000)), ((2343/3125),1)]
def cutGroup4 : List Cut := [⟨6,2,false,(873483/1000000)⟩, ⟨6,10,true,(355517/500000)⟩, ⟨7,7,true,(124031/1000000)⟩, ⟨8,6,false,(643641/1000000)⟩, ⟨9,6,true,(268911/1000000)⟩, ⟨10,9,true,(74419/200000)⟩, ⟨11,8,true,(278943/1000000)⟩, ⟨12,9,false,(782311/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124031/1000000),(249891/500000)), ((4947/40000),(487137/1000000)), ((265043/500000),(873483/1000000)), ((849/2000),(873483/1000000)), ((249601/500000),(873483/1000000)), ((290493/500000),(875969/1000000)), ((268911/1000000),(643641/1000000)), ((124031/1000000),(45557/100000)), ((278943/1000000),(696447/1000000)), ((74419/200000),(782311/1000000)), ((355517/500000),1), ((69319/500000),(31657/55000)), ((4947/40000),(498041/1000000)), ((2343/3125),1)]
def cutGroup5 : List Cut := [⟨13,7,false,(45557/100000)⟩, ⟨14,8,false,(696447/1000000)⟩, ⟨15,4,false,(873483/1000000)⟩, ⟨16,0,true,(124031/1000000)⟩, ⟨17,5,false,(875969/1000000)⟩, ⟨20,3,false,(873483/1000000)⟩, ⟨22,2,true,(265043/500000)⟩, ⟨0,11,true,(69319/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124031/1000000),(49973/100000)), ((4947/40000),(97409/200000)), ((265043/500000),(873443/1000000)), ((849/2000),(873483/1000000)), ((249601/500000),(873483/1000000)), ((1816/3125),(875969/1000000)), ((268911/1000000),(321801/500000)), ((124031/1000000),(45557/100000)), ((278943/1000000),(696447/1000000)), ((74419/200000),(782311/1000000)), ((35557/50000),1), ((69319/500000),(31657/55000)), ((4947/40000),(124489/250000)), ((374921/500000),1)]
def cutGroup6 : List Cut := [⟨1,0,false,(49973/100000)⟩, ⟨2,1,false,(97409/200000)⟩, ⟨3,13,true,(374921/500000)⟩, ⟨4,5,true,(1816/3125)⟩, ⟨5,12,false,(124489/250000)⟩, ⟨6,2,false,(873443/1000000)⟩, ⟨6,10,true,(35557/50000)⟩, ⟨8,6,false,(321801/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨10,9,true,(74423/200000)⟩, ⟨12,9,false,(195569/250000)⟩, ⟨13,7,false,(455549/1000000)⟩, ⟨14,8,false,(696347/1000000)⟩, ⟨15,4,false,(873443/1000000)⟩, ⟨20,3,false,(873443/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state41, e.Holds (areaVars W)) :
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  exact coordinate_bounds p hbox hs hstate41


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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmpppm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppmp
