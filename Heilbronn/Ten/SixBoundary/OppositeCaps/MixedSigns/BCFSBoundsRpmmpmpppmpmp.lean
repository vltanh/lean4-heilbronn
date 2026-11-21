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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmmpmpppmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmpmpppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppmpmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1708888833/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-14697908213/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4142909827/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((53059145713/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-568210237/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5311180871/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((12683077749/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (6,9,3) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (39137955659/62500000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨145, false, (22139684267/40000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨359, false, (149571/200000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149571/200000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨235, false, (149571/200000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨18, false, (75129/100000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1266936877/12500000000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17860315733/40000000000)⟩, ⟨345, true, (25673/200000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348321207881/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (39137955659/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((39137955659/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (19879629023/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((19879629023/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (36273981761/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((36273981761/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (22139684267/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((22139684267/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (137942751081/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((137942751081/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (149571/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((149571/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174327/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174327/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (32906157093/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((32906157093/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (3493901157/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((3493901157/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (43811/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((43811/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (20892882623/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((20892882623/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (149571/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((149571/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82331586991/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82331586991/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (43811/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((43811/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (4375743211/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((4375743211/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (149571/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((149571/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (26194219659/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((26194219659/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (149571/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((149571/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (21820254761/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((21820254761/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (75129/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((75129/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (432088423201/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((432088423201/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (27300896151/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((27300896151/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (13097013183/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((13097013183/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174327/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174327/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41184995739/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41184995739/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (131176184901/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((131176184901/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (338329657753/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((338329657753/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (169650369489/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((169650369489/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (1266936877/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-1266936877/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (12636300349/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-12636300349/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (50576373973/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-50576373973/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (17860315733/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-17860315733/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25673/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25673/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (348321207881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-348321207881/1000000000000))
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
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(1,[124, 478]), (-1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(-1,[24, 178]), (1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(-1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    signed_clause hs C88.terms (by
      have h := p.upper_area.1
      norm_num [C88.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [25, 83, 79], ⟨356, false, (99927/200000)⟩⟩, ⟨.polynomial 1, [69, 64, 46], ⟨245, true, (143677/500000)⟩⟩, ⟨.polynomial 2, [16, 69, 44], ⟨127, false, (503149/1000000)⟩⟩, ⟨.polynomial 3, [91, 58, 89, 62, 13], ⟨29, true, (108277/1000000)⟩⟩, ⟨.polynomial 4, [78, 70, 75, 73, 14], ⟨234, true, (108277/1000000)⟩⟩, ⟨.polynomial 5, [74, 68, 73, 69, 20], ⟨126, true, (70243/500000)⟩⟩, ⟨.polynomial 6, [74, 66, 71, 69, 21], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [92, 59, 89, 61, 33], ⟨358, true, (24367/200000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (24367/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (70243/500000)⟩, ⟨234, true, (108277/1000000)⟩, ⟨29, true, (108277/1000000)⟩, ⟨127, false, (503149/1000000)⟩, ⟨245, true, (143677/500000)⟩, ⟨356, false, (99927/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [93, 58, 91, 59, 32], ⟨356, true, (85193/500000)⟩⟩, ⟨.polynomial 9, [93, 1, 91, 60, 34], ⟨138, true, (100443/500000)⟩⟩, ⟨.polynomial 10, [5, 51, 79, 62, 18], ⟨248, true, (27119/250000)⟩⟩, ⟨.polynomial 11, [78, 51, 76, 53, 25], ⟨479, true, (51699/500000)⟩⟩, ⟨.polynomial 12, [96, 43, 89, 2, 32], ⟨139, true, (32119/250000)⟩⟩, ⟨.polynomial 13, [96, 52, 92, 63, 12], ⟨16, true, (103863/1000000)⟩⟩, ⟨.polynomial 14, [81, 47, 70, 56, 11], ⟨478, true, (51569/500000)⟩⟩, ⟨.polynomial 15, [11, 46, 92, 70, 34], ⟨129, true, (54279/500000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (54279/500000)⟩, ⟨478, true, (51569/500000)⟩, ⟨16, true, (103863/1000000)⟩, ⟨139, true, (32119/250000)⟩, ⟨479, true, (51699/500000)⟩, ⟨248, true, (27119/250000)⟩, ⟨138, true, (100443/500000)⟩, ⟨356, true, (85193/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 46, 71, 64, 20], ⟨279, true, (131197/1000000)⟩⟩, ⟨.polynomial 17, [82, 54, 1, 60, 28], ⟨149, true, (49901/500000)⟩⟩, ⟨.polynomial 18, [87, 100, 59, 108, 7, 102, 44], ⟨128, true, (303311/1000000)⟩⟩, ⟨.polynomial 19, [50, 109, 74, 103, 3, 101, 29], ⟨39, true, (149489/500000)⟩⟩, ⟨.polynomial 20, [89, 95, 61, 107, 9, 6, 30], ⟨46, true, (60879/500000)⟩⟩, ⟨.polynomial 21, [53, 16, 69, 90, 8, 88, 34], ⟨137, true, (6303/50000)⟩⟩, ⟨.polynomial 22, [52, 17, 69, 89, 70, 11, 35], ⟨378, true, (55921/500000)⟩⟩, ⟨.polynomial 23, [107, 86, 73, 112, 106, 87, 41], ⟨16, true, (56353/500000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (56353/500000)⟩, ⟨378, true, (55921/500000)⟩, ⟨137, true, (6303/50000)⟩, ⟨46, true, (60879/500000)⟩, ⟨39, true, (149489/500000)⟩, ⟨128, true, (303311/1000000)⟩, ⟨149, true, (49901/500000)⟩, ⟨279, true, (131197/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [22, 74, 87, 77, 92, 75, 41], ⟨456, true, (88023/500000)⟩⟩, ⟨.polynomial 25, [93, 3, 83, 78, 92, 75, 42], ⟨467, true, (15117/125000)⟩⟩, ⟨.polynomial 26, [57, 99, 81, 76, 10, 75, 36], ⟨369, true, (120357/1000000)⟩⟩, ⟨.polynomial 27, [8, 75, 58, 99, 11, 4, 36], ⟨137, true, (67443/500000)⟩⟩, ⟨.polynomial 28, [95, 75, 16, 99, 11, 80, 41], ⟨378, true, (14217/125000)⟩⟩, ⟨.polynomial 29, [118, 77, 91, 9, 107, 99, 34], ⟨27, true, (10657/100000)⟩⟩, ⟨.polynomial 30, [99, 78, 72, 100, 97, 17, 37], ⟨127, true, (4799/31250)⟩⟩, ⟨.polynomial 31, [103, 13, 79, 100, 101, 73, 39], ⟨279, true, (67737/500000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (67737/500000)⟩, ⟨127, true, (4799/31250)⟩, ⟨27, true, (10657/100000)⟩, ⟨378, true, (14217/125000)⟩, ⟨137, true, (67443/500000)⟩, ⟨369, true, (120357/1000000)⟩, ⟨467, true, (15117/125000)⟩, ⟨456, true, (88023/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨279, true, (67737/500000)⟩, ⟨127, true, (4799/31250)⟩, ⟨27, true, (10657/100000)⟩, ⟨378, true, (14217/125000)⟩, ⟨137, true, (67443/500000)⟩, ⟨369, true, (120357/1000000)⟩, ⟨467, true, (15117/125000)⟩, ⟨456, true, (88023/500000)⟩, ⟨16, true, (56353/500000)⟩, ⟨46, true, (60879/500000)⟩, ⟨149, true, (49901/500000)⟩, ⟨129, true, (54279/500000)⟩, ⟨478, true, (51569/500000)⟩, ⟨248, true, (27119/250000)⟩, ⟨356, true, (85193/500000)⟩, ⟨358, true, (24367/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (70243/500000)⟩, ⟨189, false, (39137955659/62500000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨145, false, (22139684267/40000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149571/200000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨235, false, (149571/200000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17860315733/40000000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 16, 17, 21, 23, 24, 25, 26, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 78, 80, 82, 83, 84, 85, 87, 88, 89, 90, 93, 94, 95, 97, 100, 101, 103, 105, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [67, 52, 63, 56, 66, 53, 31], ⟨578, true, (49791/500000)⟩⟩, ⟨.polynomial 33, [85, 10, 71], ⟨24, true, (153879/500000)⟩⟩, ⟨.polynomial 34, [83, 10, 60], ⟨13, true, (149353/500000)⟩⟩, ⟨.polynomial 35, [76, 71, 17], ⟨235, true, (178193/500000)⟩⟩, ⟨.polynomial 36, [77, 21, 62], ⟨123, true, (163243/500000)⟩⟩, ⟨.polynomial 37, [78, 21, 10], ⟨239, true, (689/2000)⟩⟩, ⟨.polynomial 38, [76, 74, 13], ⟨245, true, (181023/500000)⟩⟩, ⟨.polynomial 39, [77, 72, 13], ⟨247, true, (38367/125000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (38367/125000)⟩, ⟨245, true, (181023/500000)⟩, ⟨239, true, (689/2000)⟩, ⟨123, true, (163243/500000)⟩, ⟨235, true, (178193/500000)⟩, ⟨13, true, (149353/500000)⟩, ⟨24, true, (153879/500000)⟩, ⟨578, true, (49791/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [75, 8, 55], ⟨259, true, (160737/500000)⟩⟩, ⟨.polynomial 41, [9, 35, 53], ⟨278, false, (323873/500000)⟩⟩, ⟨.polynomial 42, [13, 67, 54], ⟨389, true, (37467/125000)⟩⟩, ⟨.polynomial 43, [64, 23, 57], ⟨148, true, (144569/500000)⟩⟩, ⟨.polynomial 44, [75, 53], ⟨78, true, (67949/500000)⟩⟩, ⟨.polynomial 45, [9, 45], ⟨234, true, (14501/125000)⟩⟩, ⟨.polynomial 46, [2, 32], ⟨489, true, (28037/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [58, 85, 24, 99, 57, 53], ⟨56, false, (118609/200000)⟩⟩]
def state5 : List Endpoint := [⟨56, false, (118609/200000)⟩, ⟨489, true, (28037/250000)⟩, ⟨234, true, (14501/125000)⟩, ⟨78, true, (67949/500000)⟩, ⟨148, true, (144569/500000)⟩, ⟨389, true, (37467/125000)⟩, ⟨278, false, (323873/500000)⟩, ⟨259, true, (160737/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 86, 25, 100, 96, 88, 76], ⟨368, true, (11849/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 84, 94, 19, 99, 13], ⟨357, true, (36091/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 82, 92, 102, 97, 89, 6], ⟨146, true, (22147/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 83, 93, 103, 97, 11, 31], ⟨467, true, (26543/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 69, 95, 97, 100, 35, 3], ⟨378, true, (28837/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 20, 8, 98, 97, 71, 66], ⟨179, true, (14127/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [56, 80, 39, 95, 85, 1, 68], ⟨678, true, (26079/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 81, 40, 96, 23, 80, 1], ⟨679, true, (50937/500000)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (50937/500000)⟩, ⟨678, true, (26079/200000)⟩, ⟨179, true, (14127/125000)⟩, ⟨378, true, (28837/200000)⟩, ⟨467, true, (26543/200000)⟩, ⟨146, true, (22147/62500)⟩, ⟨357, true, (36091/250000)⟩, ⟨368, true, (11849/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [58, 82, 41, 97, 86, 13, 69], ⟨689, true, (68477/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 30, 41, 98, 110, 22, 101], ⟨16, true, (8067/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [58, 33, 94, 96, 95, 17], ⟨269, true, (34217/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [59, 34, 95, 97, 58, 83], ⟨146, false, (9722/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [60, 35, 96, 98, 58, 82], ⟨469, false, (627487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [61, 36, 97, 99, 58, 50], ⟨156, false, (33799/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [61, 83, 31, 22, 16, 91], ⟨347, true, (168929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 84, 32, 23, 26, 56], ⟨137, false, (43961/100000)⟩⟩]
def state7 : List Endpoint := [⟨137, false, (43961/100000)⟩, ⟨347, true, (168929/1000000)⟩, ⟨156, false, (33799/50000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨146, false, (9722/15625)⟩, ⟨269, true, (34217/250000)⟩, ⟨16, true, (8067/62500)⟩, ⟨689, true, (68477/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 85, 33, 24, 101, 42], ⟨479, true, (6797/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 0, 33, 25, 105, 93, 22], ⟨378, true, (82709/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [24, 11, 98, 99, 45, 12, 79], ⟨169, true, (133669/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 10, 8, 99, 28, 90, 89], ⟨456, true, (19813/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 80, 36, 99, 29, 91, 90], ⟨457, true, (24311/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 4, 94, 6, 34, 116, 113], ⟨17, true, (7061/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [62, 5, 95, 7, 96, 19, 3], ⟨167, true, (8181/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 90, 43, 21, 99, 94, 27], ⟨478, true, (25097/200000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (25097/200000)⟩, ⟨167, true, (8181/62500)⟩, ⟨17, true, (7061/50000)⟩, ⟨457, true, (24311/200000)⟩, ⟨456, true, (19813/100000)⟩, ⟨169, true, (133669/1000000)⟩, ⟨378, true, (82709/500000)⟩, ⟨479, true, (6797/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (25097/200000)⟩, ⟨167, true, (8181/62500)⟩, ⟨17, true, (7061/50000)⟩, ⟨457, true, (24311/200000)⟩, ⟨456, true, (19813/100000)⟩, ⟨169, true, (133669/1000000)⟩, ⟨378, true, (82709/500000)⟩, ⟨479, true, (6797/62500)⟩, ⟨137, false, (43961/100000)⟩, ⟨156, false, (33799/50000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨146, false, (9722/15625)⟩, ⟨269, true, (34217/250000)⟩, ⟨16, true, (8067/62500)⟩, ⟨679, true, (50937/500000)⟩, ⟨678, true, (26079/200000)⟩, ⟨179, true, (14127/125000)⟩, ⟨467, true, (26543/200000)⟩, ⟨368, true, (11849/100000)⟩, ⟨489, true, (28037/250000)⟩, ⟨239, true, (689/2000)⟩, ⟨123, true, (163243/500000)⟩, ⟨24, true, (153879/500000)⟩, ⟨578, true, (49791/500000)⟩, ⟨369, true, (120357/1000000)⟩, ⟨149, true, (49901/500000)⟩, ⟨129, true, (54279/500000)⟩, ⟨248, true, (27119/250000)⟩, ⟨356, true, (85193/500000)⟩, ⟨126, true, (70243/500000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149571/200000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨235, false, (149571/200000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 25, 34, 35, 38, 39, 45, 50, 51, 53, 54, 57, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 121, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [32, 51, 61, 6, 20, 65], ⟨279, true, (140029/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [12, 2, 18, 59, 60, 57, 55], ⟨579, true, (151/1250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [33, 55, 2, 60, 24, 83, 81], ⟨27, true, (144373/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [13, 17, 10, 20, 74, 32, 29], ⟨127, true, (209139/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 57, 27, 61, 32, 66, 22], ⟨367, true, (105031/1000000)⟩⟩, ⟨.polynomial 47, [57, 37], ⟨139, true, (174961/1000000)⟩⟩, ⟨.polynomial 48, [1, 61], ⟨35, true, (704881/1000000)⟩⟩, ⟨.polynomial 49, [74, 8], ⟨124, true, (365373/500000)⟩⟩]
def state9 : List Endpoint := [⟨124, true, (365373/500000)⟩, ⟨35, true, (704881/1000000)⟩, ⟨139, true, (174961/1000000)⟩, ⟨367, true, (105031/1000000)⟩, ⟨127, true, (209139/1000000)⟩, ⟨27, true, (144373/1000000)⟩, ⟨579, true, (151/1250)⟩, ⟨279, true, (140029/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [75, 22], ⟨249, true, (175431/250000)⟩⟩, ⟨.polynomial 51, [76, 23], ⟨289, true, (175431/250000)⟩⟩, ⟨.polynomial 52, [7, 86, 78], ⟨25, true, (330373/1000000)⟩⟩, ⟨.polynomial 53, [89, 24, 73], ⟨13, true, (4923/15625)⟩⟩, ⟨.polynomial 54, [90, 86, 30], ⟨38, true, (30449/100000)⟩⟩, ⟨.polynomial 55, [90, 15, 71], ⟨14, true, (16361/50000)⟩⟩, ⟨.polynomial 56, [87, 26, 38], ⟨239, true, (14009/40000)⟩⟩, ⟨.polynomial 1, [85, 84, 19], ⟨245, true, (38413/100000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (38413/100000)⟩, ⟨239, true, (14009/40000)⟩, ⟨14, true, (16361/50000)⟩, ⟨38, true, (30449/100000)⟩, ⟨13, true, (4923/15625)⟩, ⟨25, true, (330373/1000000)⟩, ⟨289, true, (175431/250000)⟩, ⟨249, true, (175431/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [56, 12, 74], ⟨247, false, (57301/100000)⟩⟩, ⟨.polynomial 57, [87, 84, 34], ⟨247, true, (63743/200000)⟩⟩, ⟨.polynomial 58, [86, 14, 75], ⟨125, true, (395139/1000000)⟩⟩, ⟨.polynomial 59, [87, 18, 17], ⟨259, true, (353829/1000000)⟩⟩, ⟨.polynomial 60, [87, 86, 35], ⟨278, true, (63279/200000)⟩⟩, ⟨.polynomial 61, [27, 82, 72], ⟨389, true, (175709/500000)⟩⟩, ⟨.polynomial 62, [80, 22, 75], ⟨148, true, (62297/200000)⟩⟩, ⟨.polynomial 63, [78, 21, 37], ⟨569, true, (157837/500000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (157837/500000)⟩, ⟨148, true, (62297/200000)⟩, ⟨389, true, (175709/500000)⟩, ⟨278, true, (63279/200000)⟩, ⟨259, true, (353829/1000000)⟩, ⟨125, true, (395139/1000000)⟩, ⟨247, true, (63743/200000)⟩, ⟨247, false, (57301/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [77, 40, 75], ⟨189, true, (37377/125000)⟩⟩, ⟨.polynomial 3, [106, 15, 104, 51, 61], ⟨29, true, (11433/100000)⟩⟩, ⟨.polynomial 4, [47, 53, 98, 18, 62], ⟨234, true, (7731/62500)⟩⟩, ⟨.polynomial 6, [97, 7, 18, 96, 68], ⟨269, true, (14227/100000)⟩⟩, ⟨.polynomial 65, [20, 95, 98, 24, 11], ⟨126, true, (4767/31250)⟩⟩, ⟨.polynomial 8, [22, 91, 107, 92, 77], ⟨356, true, (42983/250000)⟩⟩, ⟨.polynomial 10, [3, 7, 22, 94, 64], ⟨248, true, (121913/1000000)⟩⟩, ⟨.polynomial 66, [13, 8, 0, 89, 71], ⟨478, true, (126393/1000000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (126393/1000000)⟩, ⟨248, true, (121913/1000000)⟩, ⟨356, true, (42983/250000)⟩, ⟨126, true, (4767/31250)⟩, ⟨269, true, (14227/100000)⟩, ⟨234, true, (7731/62500)⟩, ⟨29, true, (11433/100000)⟩, ⟨189, true, (37377/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [14, 57, 23, 90, 72], ⟨479, true, (27729/250000)⟩⟩, ⟨.polynomial 15, [7, 8, 108, 23, 78], ⟨129, true, (56969/500000)⟩⟩, ⟨.polynomial 17, [25, 90, 0, 93, 71], ⟨149, true, (12679/125000)⟩⟩, ⟨.polynomial 18, [27, 22, 12, 117, 4, 23, 71], ⟨34, true, (346869/1000000)⟩⟩, ⟨.polynomial 20, [28, 110, 13, 116, 5, 49, 72], ⟨46, true, (13481/100000)⟩⟩, ⟨.polynomial 23, [25, 106, 99, 26, 115, 18, 81], ⟨16, true, (64701/500000)⟩⟩, ⟨.polynomial 67, [30, 56, 15, 111, 7, 100, 74], ⟨346, true, (37959/250000)⟩⟩, ⟨.polynomial 26, [14, 112, 29, 101, 5, 57, 75], ⟨369, true, (63759/500000)⟩⟩]
def state13 : List Endpoint := [⟨369, true, (63759/500000)⟩, ⟨346, true, (37959/250000)⟩, ⟨16, true, (64701/500000)⟩, ⟨46, true, (13481/100000)⟩, ⟨34, true, (346869/1000000)⟩, ⟨149, true, (12679/125000)⟩, ⟨129, true, (56969/500000)⟩, ⟨479, true, (27729/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨369, true, (63759/500000)⟩, ⟨346, true, (37959/250000)⟩, ⟨16, true, (64701/500000)⟩, ⟨46, true, (13481/100000)⟩, ⟨34, true, (346869/1000000)⟩, ⟨149, true, (12679/125000)⟩, ⟨129, true, (56969/500000)⟩, ⟨479, true, (27729/250000)⟩, ⟨478, true, (126393/1000000)⟩, ⟨248, true, (121913/1000000)⟩, ⟨356, true, (42983/250000)⟩, ⟨126, true, (4767/31250)⟩, ⟨269, true, (14227/100000)⟩, ⟨189, true, (37377/125000)⟩, ⟨569, true, (157837/500000)⟩, ⟨389, true, (175709/500000)⟩, ⟨278, true, (63279/200000)⟩, ⟨259, true, (353829/1000000)⟩, ⟨247, true, (63743/200000)⟩, ⟨247, false, (57301/100000)⟩, ⟨245, true, (38413/100000)⟩, ⟨239, true, (14009/40000)⟩, ⟨14, true, (16361/50000)⟩, ⟨38, true, (30449/100000)⟩, ⟨289, true, (175431/250000)⟩, ⟨249, true, (175431/250000)⟩, ⟨124, true, (365373/500000)⟩, ⟨139, true, (174961/1000000)⟩, ⟨127, true, (209139/1000000)⟩, ⟨579, true, (151/1250)⟩, ⟨17, true, (7061/50000)⟩, ⟨457, true, (24311/200000)⟩, ⟨456, true, (19813/100000)⟩, ⟨169, true, (133669/1000000)⟩, ⟨378, true, (82709/500000)⟩, ⟨137, false, (43961/100000)⟩, ⟨156, false, (33799/50000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨146, false, (9722/15625)⟩, ⟨679, true, (50937/500000)⟩, ⟨179, true, (14127/125000)⟩, ⟨467, true, (26543/200000)⟩, ⟨489, true, (28037/250000)⟩, ⟨24, true, (153879/500000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149571/200000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 36, 38, 42, 43, 44, 45, 46, 48, 49, 50, 51, 54, 56, 57, 59, 62, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [75, 5, 39, 26, 12, 67, 38], ⟨279, true, (15607/100000)⟩⟩, ⟨.polynomial 69, [80, 8, 16, 19, 22, 9, 49], ⟨347, true, (38023/200000)⟩⟩, ⟨.polynomial 70, [11, 31, 44, 78, 26, 33, 54], ⟨578, true, (63029/500000)⟩⟩, ⟨.polynomial 71, [82, 36, 18, 14, 27, 74, 58], ⟨168, true, (87783/500000)⟩⟩, ⟨.polynomial 72, [8, 68, 77, 34, 27, 71, 39], ⟨48, true, (16767/100000)⟩⟩, ⟨.polynomial 73, [25, 45, 73, 33, 22, 72, 57], ⟨157, true, (109297/1000000)⟩⟩, ⟨.polynomial 74, [49, 70, 28, 22, 93, 14, 59], ⟨78, true, (41109/250000)⟩⟩, ⟨.polynomial 33, [93, 10, 85], ⟨24, true, (32081/100000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (32081/100000)⟩, ⟨78, true, (41109/250000)⟩, ⟨157, true, (109297/1000000)⟩, ⟨48, true, (16767/100000)⟩, ⟨168, true, (87783/500000)⟩, ⟨578, true, (63029/500000)⟩, ⟨347, true, (38023/200000)⟩, ⟨279, true, (15607/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [93, 11, 9], ⟨34, true, (189823/500000)⟩⟩, ⟨.polynomial 34, [94, 11, 80], ⟨13, true, (157701/500000)⟩⟩, ⟨.polynomial 36, [90, 21, 81], ⟨123, true, (21159/62500)⟩⟩, ⟨.polynomial 76, [64, 29, 78], ⟨127, false, (231717/500000)⟩⟩, ⟨.polynomial 77, [88, 40, 6], ⟨125, true, (102859/250000)⟩⟩, ⟨.polynomial 40, [89, 12, 42], ⟨259, true, (36987/100000)⟩⟩, ⟨.polynomial 43, [81, 22, 78], ⟨148, true, (312393/1000000)⟩⟩, ⟨.polynomial 78, [56, 22, 54], ⟨469, true, (69101/200000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (69101/200000)⟩, ⟨148, true, (312393/1000000)⟩, ⟨259, true, (36987/100000)⟩, ⟨125, true, (102859/250000)⟩, ⟨127, false, (231717/500000)⟩, ⟨123, true, (21159/62500)⟩, ⟨13, true, (157701/500000)⟩, ⟨34, true, (189823/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 94, 19, 102, 39, 95, 89], ⟨368, true, (121983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 91, 98, 103, 39, 43, 2], ⟨146, true, (38917/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [79, 92, 99, 104, 102, 36, 26], ⟨467, true, (34731/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [79, 90, 21, 104, 14, 92, 4], ⟨468, true, (134761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [79, 3, 101, 105, 102, 47, 33], ⟨169, true, (142049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 18, 14, 104, 103, 87, 34], ⟨179, true, (11517/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 93, 33, 102, 38, 56, 86], ⟨678, true, (70797/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 94, 34, 103, 22, 93, 1], ⟨679, true, (21021/200000)⟩⟩]
def state16 : List Endpoint := [⟨679, true, (21021/200000)⟩, ⟨678, true, (70797/500000)⟩, ⟨179, true, (11517/100000)⟩, ⟨169, true, (142049/1000000)⟩, ⟨468, true, (134761/1000000)⟩, ⟨467, true, (34731/250000)⟩, ⟨146, true, (38917/100000)⟩, ⟨368, true, (121983/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 95, 35, 104, 48, 39, 37], ⟨689, true, (368413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [79, 57, 102, 103, 51, 12], ⟨126, true, (76973/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [80, 58, 103, 104, 51, 12], ⟨269, true, (9027/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [80, 94, 55, 45, 16, 74], ⟨137, false, (106643/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [81, 95, 56, 46, 53, 33], ⟨479, true, (11151/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [48, 10, 104, 107, 116, 51, 59], ⟨16, true, (3471/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [82, 14, 3, 108, 39, 54], ⟨268, true, (47287/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 2, 30, 49, 110, 104, 46], ⟨378, true, (46749/250000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (46749/250000)⟩, ⟨268, true, (47287/500000)⟩, ⟨16, true, (3471/25000)⟩, ⟨479, true, (11151/100000)⟩, ⟨137, false, (106643/250000)⟩, ⟨269, true, (9027/62500)⟩, ⟨126, true, (76973/500000)⟩, ⟨689, true, (368413/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨378, true, (46749/250000)⟩, ⟨268, true, (47287/500000)⟩, ⟨16, true, (3471/25000)⟩, ⟨479, true, (11151/100000)⟩, ⟨137, false, (106643/250000)⟩, ⟨269, true, (9027/62500)⟩, ⟨126, true, (76973/500000)⟩, ⟨689, true, (368413/1000000)⟩, ⟨679, true, (21021/200000)⟩, ⟨678, true, (70797/500000)⟩, ⟨179, true, (11517/100000)⟩, ⟨169, true, (142049/1000000)⟩, ⟨468, true, (134761/1000000)⟩, ⟨467, true, (34731/250000)⟩, ⟨146, true, (38917/100000)⟩, ⟨368, true, (121983/1000000)⟩, ⟨148, true, (312393/1000000)⟩, ⟨127, false, (231717/500000)⟩, ⟨13, true, (157701/500000)⟩, ⟨34, true, (189823/500000)⟩, ⟨24, true, (32081/100000)⟩, ⟨157, true, (109297/1000000)⟩, ⟨168, true, (87783/500000)⟩, ⟨578, true, (63029/500000)⟩, ⟨347, true, (38023/200000)⟩, ⟨279, true, (15607/100000)⟩, ⟨369, true, (63759/500000)⟩, ⟨149, true, (12679/125000)⟩, ⟨129, true, (56969/500000)⟩, ⟨248, true, (121913/1000000)⟩, ⟨356, true, (42983/250000)⟩, ⟨189, true, (37377/125000)⟩, ⟨569, true, (157837/500000)⟩, ⟨245, true, (38413/100000)⟩, ⟨14, true, (16361/50000)⟩, ⟨124, true, (365373/500000)⟩, ⟨156, false, (33799/50000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨146, false, (9722/15625)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 23, 24, 26, 28, 29, 30, 31, 32, 37, 38, 41, 42, 45, 46, 52, 54, 58, 68, 69, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [43, 7, 5, 1, 33, 63, 62], ⟨456, true, (215407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 4, 65, 25, 19, 35, 76], ⟨17, true, (18703/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 5, 66, 26, 67, 16, 13], ⟨167, true, (17227/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [41, 0, 16, 64, 65, 63, 35], ⟨579, true, (63141/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [41, 12, 7, 17, 39, 10, 32], ⟨127, true, (56091/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [41, 2, 64, 26, 68, 21, 17], ⟨478, true, (25987/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 64, 29, 27, 36, 71, 21], ⟨367, true, (21243/200000)⟩⟩, ⟨.polynomial 47, [38, 47], ⟨139, true, (187513/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (187513/1000000)⟩, ⟨367, true, (21243/200000)⟩, ⟨478, true, (25987/200000)⟩, ⟨127, true, (56091/250000)⟩, ⟨579, true, (63141/500000)⟩, ⟨167, true, (17227/125000)⟩, ⟨17, true, (18703/125000)⟩, ⟨456, true, (215407/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 48, [1, 67], ⟨35, true, (141213/200000)⟩⟩, ⟨.polynomial 49, [77, 6], ⟨124, true, (368833/500000)⟩⟩, ⟨.polynomial 50, [78, 18], ⟨249, true, (140991/200000)⟩⟩, ⟨.polynomial 51, [79, 19], ⟨289, true, (140991/200000)⟩⟩, ⟨.polynomial 79, [91, 86, 13], ⟨28, true, (140287/500000)⟩⟩, ⟨.polynomial 53, [91, 15, 78], ⟨13, true, (8121/25000)⟩⟩, ⟨.polynomial 54, [92, 88, 29], ⟨38, true, (307983/1000000)⟩⟩, ⟨.polynomial 55, [92, 13, 76], ⟨14, true, (41953/125000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (41953/125000)⟩, ⟨38, true, (307983/1000000)⟩, ⟨13, true, (8121/25000)⟩, ⟨28, true, (140287/500000)⟩, ⟨289, true, (140991/200000)⟩, ⟨249, true, (140991/200000)⟩, ⟨124, true, (368833/500000)⟩, ⟨35, true, (141213/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 80, [89, 22, 81], ⟨123, true, (169973/500000)⟩⟩, ⟨.polynomial 81, [90, 85, 10], ⟨237, true, (58443/200000)⟩⟩, ⟨.polynomial 56, [91, 23, 44], ⟨239, true, (7299/20000)⟩⟩, ⟨.polynomial 1, [90, 89, 18], ⟨245, true, (401407/1000000)⟩⟩, ⟨.polynomial 2, [68, 15, 81], ⟨247, false, (111557/200000)⟩⟩, ⟨.polynomial 57, [92, 89, 34], ⟨247, true, (81231/250000)⟩⟩, ⟨.polynomial 59, [91, 47, 18], ⟨259, true, (46919/125000)⟩⟩, ⟨.polynomial 82, [29, 24, 45], ⟨128, true, (212043/500000)⟩⟩]
def state20 : List Endpoint := [⟨128, true, (212043/500000)⟩, ⟨259, true, (46919/125000)⟩, ⟨247, true, (81231/250000)⟩, ⟨247, false, (111557/200000)⟩, ⟨245, true, (401407/1000000)⟩, ⟨239, true, (7299/20000)⟩, ⟨237, true, (58443/200000)⟩, ⟨123, true, (169973/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [92, 25, 33], ⟨278, true, (20573/62500)⟩⟩, ⟨.polynomial 61, [25, 89, 82], ⟨389, true, (93249/250000)⟩⟩, ⟨.polynomial 62, [87, 20, 84], ⟨148, true, (63187/200000)⟩⟩, ⟨.polynomial 63, [86, 23, 35], ⟨569, true, (324387/1000000)⟩⟩, ⟨.polynomial 64, [86, 38, 85], ⟨189, true, (30117/100000)⟩⟩, ⟨.polynomial 3, [109, 17, 16, 57, 73], ⟨29, true, (116701/1000000)⟩⟩, ⟨.polynomial 4, [13, 59, 102, 20, 74], ⟨234, true, (131679/1000000)⟩⟩, ⟨.polynomial 6, [102, 8, 20, 101, 80], ⟨269, true, (72803/500000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (72803/500000)⟩, ⟨234, true, (131679/1000000)⟩, ⟨29, true, (116701/1000000)⟩, ⟨189, true, (30117/100000)⟩, ⟨569, true, (324387/1000000)⟩, ⟨148, true, (63187/200000)⟩, ⟨389, true, (93249/250000)⟩, ⟨278, true, (20573/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [22, 100, 103, 27, 11], ⟨126, true, (401/2500)⟩⟩, ⟨.polynomial 83, [104, 21, 62, 1, 80], ⟨268, true, (95081/1000000)⟩⟩, ⟨.polynomial 8, [25, 99, 112, 100, 88], ⟨356, true, (1721/10000)⟩⟩, ⟨.polynomial 10, [4, 8, 25, 102, 77], ⟨248, true, (15771/125000)⟩⟩, ⟨.polynomial 11, [14, 63, 25, 97, 84], ⟨479, true, (112573/1000000)⟩⟩, ⟨.polynomial 14, [15, 95, 12, 98, 54], ⟨478, true, (6563/50000)⟩⟩, ⟨.polynomial 15, [8, 9, 113, 26, 89], ⟨129, true, (115383/1000000)⟩⟩, ⟨.polynomial 17, [28, 99, 0, 101, 84], ⟨149, true, (102013/1000000)⟩⟩]
def state22 : List Endpoint := [⟨149, true, (102013/1000000)⟩, ⟨129, true, (115383/1000000)⟩, ⟨478, true, (6563/50000)⟩, ⟨479, true, (112573/1000000)⟩, ⟨248, true, (15771/125000)⟩, ⟨356, true, (1721/10000)⟩, ⟨268, true, (95081/1000000)⟩, ⟨126, true, (401/2500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨149, true, (102013/1000000)⟩, ⟨129, true, (115383/1000000)⟩, ⟨478, true, (6563/50000)⟩, ⟨479, true, (112573/1000000)⟩, ⟨248, true, (15771/125000)⟩, ⟨356, true, (1721/10000)⟩, ⟨268, true, (95081/1000000)⟩, ⟨126, true, (401/2500)⟩, ⟨269, true, (72803/500000)⟩, ⟨189, true, (30117/100000)⟩, ⟨569, true, (324387/1000000)⟩, ⟨148, true, (63187/200000)⟩, ⟨389, true, (93249/250000)⟩, ⟨278, true, (20573/62500)⟩, ⟨128, true, (212043/500000)⟩, ⟨259, true, (46919/125000)⟩, ⟨247, true, (81231/250000)⟩, ⟨247, false, (111557/200000)⟩, ⟨245, true, (401407/1000000)⟩, ⟨239, true, (7299/20000)⟩, ⟨237, true, (58443/200000)⟩, ⟨14, true, (41953/125000)⟩, ⟨38, true, (307983/1000000)⟩, ⟨13, true, (8121/25000)⟩, ⟨289, true, (140991/200000)⟩, ⟨249, true, (140991/200000)⟩, ⟨124, true, (368833/500000)⟩, ⟨139, true, (187513/1000000)⟩, ⟨127, true, (56091/250000)⟩, ⟨579, true, (63141/500000)⟩, ⟨17, true, (18703/125000)⟩, ⟨456, true, (215407/1000000)⟩, ⟨378, true, (46749/250000)⟩, ⟨16, true, (3471/25000)⟩, ⟨137, false, (106643/250000)⟩, ⟨679, true, (21021/200000)⟩, ⟨678, true, (70797/500000)⟩, ⟨179, true, (11517/100000)⟩, ⟨467, true, (34731/250000)⟩, ⟨368, true, (121983/1000000)⟩, ⟨34, true, (189823/500000)⟩, ⟨24, true, (32081/100000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨146, false, (9722/15625)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 35, 36, 38, 39, 40, 42, 44, 48, 49, 50, 53, 55, 59, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [26, 79, 11, 84, 4, 33, 49], ⟨46, true, (138207/1000000)⟩⟩, ⟨.polynomial 26, [10, 79, 25, 71, 2, 40, 50], ⟨369, true, (25761/200000)⟩⟩, ⟨.polynomial 27, [16, 71, 11, 22, 3, 34, 50], ⟨137, true, (85037/500000)⟩⟩, ⟨.polynomial 68, [76, 3, 38, 29, 11, 69, 46], ⟨279, true, (161619/1000000)⟩⟩, ⟨.polynomial 69, [81, 7, 16, 20, 23, 6, 52], ⟨347, true, (102467/500000)⟩⟩, ⟨.polynomial 72, [45, 68, 77, 35, 27, 71, 39], ⟨48, true, (36507/200000)⟩⟩, ⟨.polynomial 73, [24, 43, 73, 34, 21, 72, 58], ⟨157, true, (116413/1000000)⟩⟩, ⟨.polynomial 74, [48, 70, 28, 20, 92, 9, 60], ⟨78, true, (87139/500000)⟩⟩]
def state23 : List Endpoint := [⟨78, true, (87139/500000)⟩, ⟨157, true, (116413/1000000)⟩, ⟨48, true, (36507/200000)⟩, ⟨347, true, (102467/500000)⟩, ⟨279, true, (161619/1000000)⟩, ⟨137, true, (85037/500000)⟩, ⟨369, true, (25761/200000)⟩, ⟨46, true, (138207/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 84, [26, 70, 75, 21, 23, 10, 60], ⟨578, true, (13377/100000)⟩⟩, ⟨.polynomial 33, [93, 8, 85], ⟨24, true, (324207/1000000)⟩⟩, ⟨.polynomial 36, [88, 17, 80], ⟨123, true, (433/1250)⟩⟩, ⟨.polynomial 85, [64, 87, 18], ⟨146, false, (621749/1000000)⟩⟩, ⟨.polynomial 76, [65, 28, 78], ⟨127, false, (18289/40000)⟩⟩, ⟨.polynomial 40, [87, 9, 42], ⟨259, true, (380901/1000000)⟩⟩, ⟨.polynomial 86, [87, 20, 50], ⟨278, true, (13187/40000)⟩⟩, ⟨.polynomial 87, [10, 12, 81], ⟨134, true, (58501/125000)⟩⟩]
def state24 : List Endpoint := [⟨134, true, (58501/125000)⟩, ⟨278, true, (13187/40000)⟩, ⟨259, true, (380901/1000000)⟩, ⟨127, false, (18289/40000)⟩, ⟨146, false, (621749/1000000)⟩, ⟨123, true, (433/1250)⟩, ⟨24, true, (324207/1000000)⟩, ⟨578, true, (13377/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [82, 18, 79], ⟨148, true, (15863/50000)⟩⟩, ⟨.polynomial 78, [55, 20, 52], ⟨469, true, (178301/500000)⟩⟩, ⟨.polynomial 88, [2], ⟨145, false, (66499/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 95, 18, 103, 41, 96, 91], ⟨368, true, (61231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 26, 99, 104, 41, 46, 3], ⟨146, true, (395101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 27, 100, 105, 103, 37, 23], ⟨467, true, (17611/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [81, 92, 55, 105, 16, 94, 5], ⟨468, true, (34391/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [81, 3, 102, 106, 103, 50, 32], ⟨169, true, (72277/500000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (72277/500000)⟩, ⟨468, true, (34391/250000)⟩, ⟨467, true, (17611/125000)⟩, ⟨146, true, (395101/1000000)⟩, ⟨368, true, (61231/500000)⟩, ⟨145, false, (66499/125000)⟩, ⟨469, true, (178301/500000)⟩, ⟨148, true, (15863/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [81, 15, 16, 105, 104, 89, 33], ⟨179, true, (57701/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [80, 95, 32, 103, 10, 57, 88], ⟨678, true, (74817/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [81, 96, 33, 104, 22, 95, 1], ⟨679, true, (52963/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [82, 97, 34, 105, 51, 39, 36], ⟨689, true, (188053/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [82, 59, 103, 104, 53, 14], ⟨269, true, (73177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [83, 60, 104, 105, 80, 10], ⟨156, false, (336541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [83, 96, 58, 46, 55, 30], ⟨479, true, (112789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [48, 9, 104, 107, 116, 52, 61], ⟨16, true, (142893/1000000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (142893/1000000)⟩, ⟨479, true, (112789/1000000)⟩, ⟨156, false, (336541/500000)⟩, ⟨269, true, (73177/500000)⟩, ⟨689, true, (188053/500000)⟩, ⟨679, true, (52963/500000)⟩, ⟨678, true, (74817/500000)⟩, ⟨179, true, (57701/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨16, true, (142893/1000000)⟩, ⟨479, true, (112789/1000000)⟩, ⟨156, false, (336541/500000)⟩, ⟨269, true, (73177/500000)⟩, ⟨689, true, (188053/500000)⟩, ⟨679, true, (52963/500000)⟩, ⟨678, true, (74817/500000)⟩, ⟨179, true, (57701/500000)⟩, ⟨169, true, (72277/500000)⟩, ⟨468, true, (34391/250000)⟩, ⟨467, true, (17611/125000)⟩, ⟨146, true, (395101/1000000)⟩, ⟨469, true, (178301/500000)⟩, ⟨148, true, (15863/50000)⟩, ⟨127, false, (18289/40000)⟩, ⟨146, false, (621749/1000000)⟩, ⟨123, true, (433/1250)⟩, ⟨24, true, (324207/1000000)⟩, ⟨578, true, (13377/100000)⟩, ⟨157, true, (116413/1000000)⟩, ⟨347, true, (102467/500000)⟩, ⟨279, true, (161619/1000000)⟩, ⟨369, true, (25761/200000)⟩, ⟨129, true, (115383/1000000)⟩, ⟨248, true, (15771/125000)⟩, ⟨356, true, (1721/10000)⟩, ⟨126, true, (401/2500)⟩, ⟨189, true, (30117/100000)⟩, ⟨569, true, (324387/1000000)⟩, ⟨389, true, (93249/250000)⟩, ⟨247, true, (81231/250000)⟩, ⟨245, true, (401407/1000000)⟩, ⟨14, true, (41953/125000)⟩, ⟨13, true, (8121/25000)⟩, ⟨289, true, (140991/200000)⟩, ⟨124, true, (368833/500000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 19, 20, 21, 22, 23, 25, 27, 28, 30, 33, 36, 37, 39, 41, 42, 44, 48, 50, 53, 55, 56, 58, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [44, 12, 3, 67, 24, 34], ⟨268, true, (11987/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [45, 13, 4, 68, 69, 64, 30], ⟨368, true, (61359/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 3, 23, 32, 70, 65, 31], ⟨378, true, (196829/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [44, 7, 6, 2, 34, 62, 61], ⟨456, true, (225379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [43, 5, 64, 24, 37, 36, 75], ⟨17, true, (76107/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 6, 65, 25, 66, 16, 13], ⟨167, true, (69997/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [21, 0, 16, 63, 64, 62, 34], ⟨579, true, (12761/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [43, 12, 8, 17, 42, 33, 30], ⟨127, true, (114261/500000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (114261/500000)⟩, ⟨579, true, (12761/100000)⟩, ⟨167, true, (69997/500000)⟩, ⟨17, true, (76107/500000)⟩, ⟨456, true, (225379/1000000)⟩, ⟨378, true, (196829/1000000)⟩, ⟨368, true, (61359/500000)⟩, ⟨268, true, (11987/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [10, 2, 63, 27, 67, 21, 17], ⟨478, true, (131693/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 63, 27, 28, 34, 70, 7], ⟨367, true, (106601/1000000)⟩⟩, ⟨.polynomial 47, [37, 48], ⟨139, true, (2951/15625)⟩⟩, ⟨.polynomial 48, [1, 66], ⟨35, true, (706451/1000000)⟩⟩, ⟨.polynomial 49, [76, 6], ⟨124, true, (184961/250000)⟩⟩, ⟨.polynomial 50, [77, 18], ⟨249, true, (44111/62500)⟩⟩, ⟨.polynomial 51, [78, 19], ⟨289, true, (44111/62500)⟩⟩, ⟨.polynomial 53, [89, 15, 76], ⟨13, true, (328893/1000000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (328893/1000000)⟩, ⟨289, true, (44111/62500)⟩, ⟨249, true, (44111/62500)⟩, ⟨124, true, (184961/250000)⟩, ⟨35, true, (706451/1000000)⟩, ⟨139, true, (2951/15625)⟩, ⟨367, true, (106601/1000000)⟩, ⟨478, true, (131693/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [89, 11, 73], ⟨14, true, (169107/500000)⟩⟩, ⟨.polynomial 56, [86, 20, 39], ⟨239, true, (368159/1000000)⟩⟩, ⟨.polynomial 1, [85, 84, 14], ⟨245, true, (411379/1000000)⟩⟩, ⟨.polynomial 2, [64, 11, 76], ⟨247, false, (553627/1000000)⟩⟩, ⟨.polynomial 57, [87, 84, 30], ⟨247, true, (40861/125000)⟩⟩, ⟨.polynomial 59, [86, 42, 14], ⟨259, true, (382229/1000000)⟩⟩, ⟨.polynomial 60, [86, 21, 28], ⟨278, true, (33853/100000)⟩⟩, ⟨.polynomial 61, [20, 83, 76], ⟨389, true, (382829/1000000)⟩⟩]
def state29 : List Endpoint := [⟨389, true, (382829/1000000)⟩, ⟨278, true, (33853/100000)⟩, ⟨259, true, (382229/1000000)⟩, ⟨247, true, (40861/125000)⟩, ⟨247, false, (553627/1000000)⟩, ⟨245, true, (411379/1000000)⟩, ⟨239, true, (368159/1000000)⟩, ⟨14, true, (169107/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [81, 15, 78], ⟨148, true, (317693/1000000)⟩⟩, ⟨.polynomial 63, [80, 18, 30], ⟨569, true, (40817/125000)⟩⟩, ⟨.polynomial 64, [80, 33, 79], ⟨189, true, (150701/500000)⟩⟩, ⟨.polynomial 89, [44, 50, 103, 13, 72], ⟨29, true, (23549/200000)⟩⟩, ⟨.polynomial 4, [44, 52, 96, 15, 70], ⟨234, true, (134627/1000000)⟩⟩, ⟨.polynomial 6, [96, 7, 15, 95, 75], ⟨269, true, (36661/250000)⟩⟩, ⟨.polynomial 65, [17, 94, 97, 22, 10], ⟨126, true, (162669/1000000)⟩⟩, ⟨.polynomial 83, [98, 16, 55, 1, 75], ⟨268, true, (12003/125000)⟩⟩]
def state30 : List Endpoint := [⟨268, true, (12003/125000)⟩, ⟨126, true, (162669/1000000)⟩, ⟨269, true, (36661/250000)⟩, ⟨234, true, (134627/1000000)⟩, ⟨29, true, (23549/200000)⟩, ⟨189, true, (150701/500000)⟩, ⟨569, true, (40817/125000)⟩, ⟨148, true, (317693/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 8, [20, 93, 106, 94, 83], ⟨356, true, (34431/200000)⟩⟩, ⟨.polynomial 10, [4, 8, 20, 96, 73], ⟨248, true, (127737/1000000)⟩⟩, ⟨.polynomial 14, [13, 88, 11, 91, 48], ⟨478, true, (67673/500000)⟩⟩, ⟨.polynomial 90, [14, 42, 56, 92, 49], ⟨479, true, (57689/500000)⟩⟩, ⟨.polynomial 15, [8, 9, 107, 21, 84], ⟨129, true, (57931/500000)⟩⟩, ⟨.polynomial 17, [23, 93, 0, 95, 80], ⟨149, true, (4087/40000)⟩⟩, ⟨.polynomial 20, [25, 108, 13, 113, 4, 38, 80], ⟨46, true, (5581/40000)⟩⟩, ⟨.polynomial 26, [12, 108, 24, 100, 2, 37, 81], ⟨369, true, (64547/500000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (64547/500000)⟩, ⟨46, true, (5581/40000)⟩, ⟨149, true, (4087/40000)⟩, ⟨129, true, (57931/500000)⟩, ⟨479, true, (57689/500000)⟩, ⟨478, true, (67673/500000)⟩, ⟨248, true, (127737/1000000)⟩, ⟨356, true, (34431/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨369, true, (64547/500000)⟩, ⟨46, true, (5581/40000)⟩, ⟨149, true, (4087/40000)⟩, ⟨129, true, (57931/500000)⟩, ⟨479, true, (57689/500000)⟩, ⟨478, true, (67673/500000)⟩, ⟨248, true, (127737/1000000)⟩, ⟨356, true, (34431/200000)⟩, ⟨268, true, (12003/125000)⟩, ⟨126, true, (162669/1000000)⟩, ⟨269, true, (36661/250000)⟩, ⟨189, true, (150701/500000)⟩, ⟨569, true, (40817/125000)⟩, ⟨389, true, (382829/1000000)⟩, ⟨278, true, (33853/100000)⟩, ⟨259, true, (382229/1000000)⟩, ⟨247, true, (40861/125000)⟩, ⟨247, false, (553627/1000000)⟩, ⟨245, true, (411379/1000000)⟩, ⟨239, true, (368159/1000000)⟩, ⟨14, true, (169107/500000)⟩, ⟨13, true, (328893/1000000)⟩, ⟨289, true, (44111/62500)⟩, ⟨249, true, (44111/62500)⟩, ⟨124, true, (184961/250000)⟩, ⟨139, true, (2951/15625)⟩, ⟨127, true, (114261/500000)⟩, ⟨579, true, (12761/100000)⟩, ⟨17, true, (76107/500000)⟩, ⟨456, true, (225379/1000000)⟩, ⟨378, true, (196829/1000000)⟩, ⟨368, true, (61359/500000)⟩, ⟨679, true, (52963/500000)⟩, ⟨678, true, (74817/500000)⟩, ⟨179, true, (57701/500000)⟩, ⟨467, true, (17611/125000)⟩, ⟨146, false, (621749/1000000)⟩, ⟨24, true, (324207/1000000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 35, 36, 37, 38, 45, 46, 47, 50, 55, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 68, [66, 2, 32, 24, 10, 59, 36], ⟨279, true, (163263/1000000)⟩⟩, ⟨.polynomial 69, [71, 5, 14, 17, 20, 6, 44], ⟨347, true, (105967/500000)⟩⟩, ⟨.polynomial 73, [20, 36, 62, 28, 17, 61, 48], ⟨157, true, (29751/250000)⟩⟩, ⟨.polynomial 74, [40, 59, 23, 17, 81, 8, 50], ⟨78, true, (35933/200000)⟩⟩, ⟨.polynomial 84, [22, 59, 64, 18, 19, 9, 50], ⟨578, true, (69317/500000)⟩⟩, ⟨.polynomial 33, [82, 6, 74], ⟨24, true, (13021/40000)⟩⟩, ⟨.polynomial 36, [77, 15, 69], ⟨123, true, (348669/1000000)⟩⟩, ⟨.polynomial 85, [54, 76, 16], ⟨146, false, (15487/25000)⟩⟩]
def state32 : List Endpoint := [⟨146, false, (15487/25000)⟩, ⟨123, true, (348669/1000000)⟩, ⟨24, true, (13021/40000)⟩, ⟨578, true, (69317/500000)⟩, ⟨78, true, (35933/200000)⟩, ⟨157, true, (29751/250000)⟩, ⟨347, true, (105967/500000)⟩, ⟨279, true, (163263/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 76, [55, 24, 67], ⟨127, false, (455261/1000000)⟩⟩, ⟨.polynomial 40, [76, 8, 36], ⟨259, true, (383873/1000000)⟩⟩, ⟨.polynomial 86, [76, 18, 43], ⟨278, true, (169329/500000)⟩⟩, ⟨.polynomial 43, [70, 16, 67], ⟨148, true, (160673/500000)⟩⟩, ⟨.polynomial 78, [47, 16, 44], ⟨469, true, (22637/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 21, 85, 90, 33, 37, 1], ⟨146, true, (24913/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 22, 86, 91, 89, 30, 19], ⟨467, true, (3549/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [67, 46, 87, 91, 88, 40, 26], ⟨169, true, (144823/1000000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (144823/1000000)⟩, ⟨467, true, (3549/25000)⟩, ⟨146, true, (24913/62500)⟩, ⟨469, true, (22637/62500)⟩, ⟨148, true, (160673/500000)⟩, ⟨278, true, (169329/500000)⟩, ⟨259, true, (383873/1000000)⟩, ⟨127, false, (455261/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [67, 11, 12, 90, 89, 74, 27], ⟨179, true, (115427/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [66, 80, 26, 88, 6, 47, 73], ⟨678, true, (76839/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 81, 27, 89, 17, 80, 1], ⟨679, true, (106163/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [68, 82, 28, 90, 41, 32, 30], ⟨689, true, (23691/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 49, 88, 89, 43, 10], ⟨269, true, (29373/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [38, 6, 87, 90, 99, 41, 49], ⟨16, true, (72069/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [68, 9, 1, 91, 28, 44], ⟨268, true, (96319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 10, 2, 92, 93, 88, 36], ⟨368, true, (123761/1000000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (123761/1000000)⟩, ⟨268, true, (96319/1000000)⟩, ⟨16, true, (72069/500000)⟩, ⟨269, true, (29373/200000)⟩, ⟨689, true, (23691/62500)⟩, ⟨679, true, (106163/1000000)⟩, ⟨678, true, (76839/500000)⟩, ⟨179, true, (115427/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 28, 23, 40, 94, 89, 37], ⟨378, true, (1609/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [68, 5, 4, 2, 43, 86, 85], ⟨456, true, (230731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 30, 88, 24, 47, 46, 99], ⟨17, true, (30761/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 31, 89, 25, 90, 13, 11], ⟨167, true, (140899/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [20, 0, 13, 87, 88, 86, 40], ⟨579, true, (128059/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [67, 10, 33, 14, 53, 38, 32], ⟨127, true, (115019/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 86, 25, 27, 37, 93, 6], ⟨367, true, (106861/1000000)⟩⟩, ⟨.polynomial 47, [42, 71], ⟨139, true, (189009/1000000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (189009/1000000)⟩, ⟨367, true, (106861/1000000)⟩, ⟨127, true, (115019/500000)⟩, ⟨579, true, (128059/1000000)⟩, ⟨167, true, (140899/1000000)⟩, ⟨17, true, (30761/200000)⟩, ⟨456, true, (230731/1000000)⟩, ⟨378, true, (1609/8000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨139, true, (189009/1000000)⟩, ⟨367, true, (106861/1000000)⟩, ⟨127, true, (115019/500000)⟩, ⟨579, true, (128059/1000000)⟩, ⟨167, true, (140899/1000000)⟩, ⟨17, true, (30761/200000)⟩, ⟨456, true, (230731/1000000)⟩, ⟨378, true, (1609/8000)⟩, ⟨368, true, (123761/1000000)⟩, ⟨268, true, (96319/1000000)⟩, ⟨16, true, (72069/500000)⟩, ⟨269, true, (29373/200000)⟩, ⟨679, true, (106163/1000000)⟩, ⟨678, true, (76839/500000)⟩, ⟨179, true, (115427/1000000)⟩, ⟨467, true, (3549/25000)⟩, ⟨148, true, (160673/500000)⟩, ⟨127, false, (455261/1000000)⟩, ⟨146, false, (15487/25000)⟩, ⟨123, true, (348669/1000000)⟩, ⟨24, true, (13021/40000)⟩, ⟨279, true, (163263/1000000)⟩, ⟨369, true, (64547/500000)⟩, ⟨149, true, (4087/40000)⟩, ⟨129, true, (57931/500000)⟩, ⟨248, true, (127737/1000000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 23, 24, 25, 26, 31, 32, 34, 35, 38, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 48, [1, 45], ⟨35, true, (706711/1000000)⟩⟩, ⟨.polynomial 49, [55, 5], ⟨124, true, (740749/1000000)⟩⟩, ⟨.polynomial 50, [56, 14], ⟨249, true, (706013/1000000)⟩⟩, ⟨.polynomial 51, [57, 15], ⟨289, true, (706013/1000000)⟩⟩, ⟨.polynomial 53, [68, 14, 55], ⟨13, true, (165069/500000)⟩⟩, ⟨.polynomial 55, [68, 10, 52], ⟨14, true, (67961/200000)⟩⟩, ⟨.polynomial 56, [65, 17, 28], ⟨239, true, (368959/1000000)⟩⟩, ⟨.polynomial 1, [64, 63, 13], ⟨245, true, (416731/1000000)⟩⟩]
def state36 : List Endpoint := [⟨245, true, (416731/1000000)⟩, ⟨239, true, (368959/1000000)⟩, ⟨14, true, (67961/200000)⟩, ⟨13, true, (165069/500000)⟩, ⟨289, true, (706013/1000000)⟩, ⟨249, true, (706013/1000000)⟩, ⟨124, true, (740749/1000000)⟩, ⟨35, true, (706711/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 2, [43, 10, 55], ⟨247, false, (552111/1000000)⟩⟩, ⟨.polynomial 57, [66, 63, 24], ⟨247, true, (8199/25000)⟩⟩, ⟨.polynomial 59, [65, 31, 13], ⟨259, true, (192161/500000)⟩⟩, ⟨.polynomial 60, [65, 20, 24], ⟨278, true, (342997/1000000)⟩⟩, ⟨.polynomial 61, [19, 62, 55], ⟨389, true, (3097/8000)⟩⟩, ⟨.polynomial 63, [58, 16, 25], ⟨569, true, (163611/500000)⟩⟩, ⟨.polynomial 64, [58, 28, 57], ⟨189, true, (301427/1000000)⟩⟩, ⟨.polynomial 89, [35, 39, 81, 12, 50], ⟨29, true, (118123/1000000)⟩⟩]
def state37 : List Endpoint := [⟨29, true, (118123/1000000)⟩, ⟨189, true, (301427/1000000)⟩, ⟨569, true, (163611/500000)⟩, ⟨389, true, (3097/8000)⟩, ⟨278, true, (342997/1000000)⟩, ⟨259, true, (192161/500000)⟩, ⟨247, true, (8199/25000)⟩, ⟨247, false, (552111/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 4, [35, 41, 74, 14, 48], ⟨234, true, (5429/40000)⟩⟩, ⟨.polynomial 6, [74, 6, 14, 73, 53], ⟨269, true, (73479/500000)⟩⟩, ⟨.polynomial 65, [16, 72, 75, 20, 9], ⟨126, true, (163523/1000000)⟩⟩, ⟨.polynomial 83, [76, 15, 44, 1, 53], ⟨268, true, (48179/500000)⟩⟩, ⟨.polynomial 8, [19, 71, 84, 72, 61], ⟨356, true, (5381/31250)⟩⟩, ⟨.polynomial 10, [4, 37, 19, 74, 51], ⟨248, true, (161/1250)⟩⟩, ⟨.polynomial 91, [14, 45, 20, 70, 56], ⟨145, true, (25443/200000)⟩⟩, ⟨.polynomial 14, [13, 67, 11, 70, 40], ⟨478, true, (68531/500000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (68531/500000)⟩, ⟨145, true, (25443/200000)⟩, ⟨248, true, (161/1250)⟩, ⟨356, true, (5381/31250)⟩, ⟨268, true, (48179/500000)⟩, ⟨126, true, (163523/1000000)⟩, ⟨269, true, (73479/500000)⟩, ⟨234, true, (5429/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 90, [14, 38, 45, 71, 41], ⟨479, true, (58251/500000)⟩⟩, ⟨.polynomial 15, [9, 10, 86, 21, 63], ⟨129, true, (116021/1000000)⟩⟩, ⟨.polynomial 17, [23, 72, 0, 74, 59], ⟨149, true, (6389/62500)⟩⟩, ⟨.polynomial 20, [25, 87, 43, 92, 5, 37, 59], ⟨46, true, (70203/500000)⟩⟩, ⟨.polynomial 26, [13, 87, 24, 79, 2, 36, 60], ⟨369, true, (129291/1000000)⟩⟩, ⟨.polynomial 68, [83, 2, 41, 27, 11, 76, 47], ⟨279, true, (82177/500000)⟩⟩, ⟨.polynomial 69, [88, 5, 17, 20, 23, 6, 61], ⟨347, true, (3359/15625)⟩⟩, ⟨.polynomial 73, [23, 45, 79, 33, 20, 78, 65], ⟨157, true, (120103/1000000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (120103/1000000)⟩, ⟨347, true, (3359/15625)⟩, ⟨279, true, (82177/500000)⟩, ⟨369, true, (129291/1000000)⟩, ⟨46, true, (70203/500000)⟩, ⟨149, true, (6389/62500)⟩, ⟨129, true, (116021/1000000)⟩, ⟨479, true, (58251/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 74, [52, 76, 26, 20, 98, 8, 67], ⟨78, true, (182337/1000000)⟩⟩, ⟨.polynomial 84, [25, 76, 81, 21, 22, 9, 67], ⟨578, true, (140753/1000000)⟩⟩, ⟨.polynomial 33, [99, 6, 91], ⟨24, true, (163203/500000)⟩⟩, ⟨.polynomial 36, [94, 16, 86], ⟨123, true, (349523/1000000)⟩⟩, ⟨.polynomial 85, [71, 93, 17], ⟨146, false, (309313/500000)⟩⟩, ⟨.polynomial 76, [72, 27, 84], ⟨127, false, (454189/1000000)⟩⟩, ⟨.polynomial 40, [93, 8, 41], ⟨259, true, (385413/1000000)⟩⟩, ⟨.polynomial 86, [93, 19, 52], ⟨278, true, (85759/250000)⟩⟩]
def state40 : List Endpoint := [⟨278, true, (85759/250000)⟩, ⟨259, true, (385413/1000000)⟩, ⟨127, false, (454189/1000000)⟩, ⟨146, false, (309313/500000)⟩, ⟨123, true, (349523/1000000)⟩, ⟨24, true, (163203/500000)⟩, ⟨578, true, (140753/1000000)⟩, ⟨78, true, (182337/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [87, 16, 84], ⟨148, true, (161531/500000)⟩⟩, ⟨.polynomial 78, [56, 16, 53], ⟨469, true, (2917/8000)⟩⟩, ⟨.polynomial 88, [19], ⟨134, false, (174557/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 23, 103, 108, 37, 41, 2], ⟨146, true, (50021/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 24, 104, 109, 107, 34, 20], ⟨467, true, (71227/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [85, 53, 105, 109, 106, 45, 30], ⟨169, true, (36213/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 12, 13, 108, 107, 92, 31], ⟨179, true, (11543/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [84, 98, 28, 106, 7, 54, 91], ⟨678, true, (38877/250000)⟩⟩]
def state41 : List Endpoint := [⟨678, true, (38877/250000)⟩, ⟨179, true, (11543/100000)⟩, ⟨169, true, (36213/250000)⟩, ⟨467, true, (71227/500000)⟩, ⟨146, true, (50021/125000)⟩, ⟨134, false, (174557/200000)⟩, ⟨469, true, (2917/8000)⟩, ⟨148, true, (161531/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨678, true, (38877/250000)⟩, ⟨179, true, (11543/100000)⟩, ⟨169, true, (36213/250000)⟩, ⟨467, true, (71227/500000)⟩, ⟨146, true, (50021/125000)⟩, ⟨134, false, (174557/200000)⟩, ⟨469, true, (2917/8000)⟩, ⟨148, true, (161531/500000)⟩, ⟨259, true, (385413/1000000)⟩, ⟨127, false, (454189/1000000)⟩, ⟨146, false, (309313/500000)⟩, ⟨123, true, (349523/1000000)⟩, ⟨24, true, (163203/500000)⟩, ⟨578, true, (140753/1000000)⟩, ⟨157, true, (120103/1000000)⟩, ⟨347, true, (3359/15625)⟩, ⟨279, true, (82177/500000)⟩, ⟨369, true, (129291/1000000)⟩, ⟨149, true, (6389/62500)⟩, ⟨129, true, (116021/1000000)⟩, ⟨479, true, (58251/500000)⟩, ⟨248, true, (161/1250)⟩, ⟨356, true, (5381/31250)⟩, ⟨126, true, (163523/1000000)⟩, ⟨189, true, (301427/1000000)⟩, ⟨569, true, (163611/500000)⟩, ⟨389, true, (3097/8000)⟩, ⟨247, true, (8199/25000)⟩, ⟨247, false, (552111/1000000)⟩, ⟨245, true, (416731/1000000)⟩, ⟨14, true, (67961/200000)⟩, ⟨13, true, (165069/500000)⟩, ⟨289, true, (706013/1000000)⟩, ⟨249, true, (706013/1000000)⟩, ⟨124, true, (740749/1000000)⟩, ⟨17, true, (30761/200000)⟩, ⟨456, true, (230731/1000000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨389, false, (137942751081/200000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 40, 42, 43, 44, 45, 46, 53, 54, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [47, 60, 23, 68, 16, 59, 1], ⟨679, true, (53159/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [48, 61, 24, 69, 33, 27, 25], ⟨689, true, (95071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [48, 38, 67, 68, 35, 10], ⟨269, true, (29421/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 6, 66, 69, 77, 33, 38], ⟨16, true, (28963/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [48, 10, 1, 70, 25, 36], ⟨268, true, (48279/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [49, 11, 2, 71, 72, 67, 31], ⟨368, true, (124217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [50, 26, 22, 33, 73, 68, 32], ⟨378, true, (203087/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [48, 5, 4, 2, 36, 65, 64], ⟨456, true, (467/2000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (467/2000)⟩, ⟨378, true, (203087/1000000)⟩, ⟨368, true, (124217/1000000)⟩, ⟨268, true, (48279/500000)⟩, ⟨16, true, (28963/200000)⟩, ⟨269, true, (29421/200000)⟩, ⟨689, true, (95071/250000)⟩, ⟨679, true, (53159/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [48, 28, 67, 23, 39, 38, 78], ⟨17, true, (154483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 29, 68, 24, 69, 13, 11], ⟨167, true, (70637/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [20, 0, 13, 66, 67, 65, 35], ⟨579, true, (128211/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 10, 31, 14, 45, 34, 30], ⟨127, true, (23069/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [50, 65, 25, 26, 34, 72, 6], ⟨367, true, (3343/31250)⟩⟩, ⟨.polynomial 47, [37, 52], ⟨139, true, (7561/40000)⟩⟩, ⟨.polynomial 48, [1, 68], ⟨35, true, (353413/500000)⟩⟩, ⟨.polynomial 49, [78, 5], ⟨124, true, (185281/250000)⟩⟩]
def state43 : List Endpoint := [⟨124, true, (185281/250000)⟩, ⟨35, true, (353413/500000)⟩, ⟨139, true, (7561/40000)⟩, ⟨367, true, (3343/31250)⟩, ⟨127, true, (23069/100000)⟩, ⟨579, true, (128211/1000000)⟩, ⟨167, true, (70637/500000)⟩, ⟨17, true, (154483/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [79, 15], ⟨249, true, (88271/125000)⟩⟩, ⟨.polynomial 51, [80, 16], ⟨289, true, (88271/125000)⟩⟩, ⟨.polynomial 53, [90, 14, 78], ⟨13, true, (66163/200000)⟩⟩, ⟨.polynomial 55, [90, 10, 75], ⟨14, true, (340483/1000000)⟩⟩, ⟨.polynomial 56, [88, 17, 37], ⟨239, true, (92349/250000)⟩⟩, ⟨.polynomial 1, [87, 86, 13], ⟨245, true, (839/2000)⟩⟩, ⟨.polynomial 2, [67, 10, 78], ⟨247, false, (551459/1000000)⟩⟩, ⟨.polynomial 57, [89, 86, 26], ⟨247, true, (164227/500000)⟩⟩]
def state44 : List Endpoint := [⟨247, true, (164227/500000)⟩, ⟨247, false, (551459/1000000)⟩, ⟨245, true, (839/2000)⟩, ⟨239, true, (92349/250000)⟩, ⟨14, true, (340483/1000000)⟩, ⟨13, true, (66163/200000)⟩, ⟨289, true, (88271/125000)⟩, ⟨249, true, (88271/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 59, [88, 40, 13], ⟨259, true, (77113/200000)⟩⟩, ⟨.polynomial 60, [88, 20, 25], ⟨278, true, (172533/500000)⟩⟩, ⟨.polynomial 61, [19, 85, 78], ⟨389, true, (389087/1000000)⟩⟩, ⟨.polynomial 63, [81, 16, 26], ⟨569, true, (327529/1000000)⟩⟩, ⟨.polynomial 64, [81, 29, 80], ⟨189, true, (30143/100000)⟩⟩, ⟨.polynomial 89, [41, 48, 103, 12, 74], ⟨29, true, (23663/200000)⟩⟩, ⟨.polynomial 4, [41, 51, 97, 14, 72], ⟨234, true, (136341/1000000)⟩⟩, ⟨.polynomial 6, [97, 6, 14, 96, 77], ⟨269, true, (73573/500000)⟩⟩]
def state45 : List Endpoint := [⟨269, true, (73573/500000)⟩, ⟨234, true, (136341/1000000)⟩, ⟨29, true, (23663/200000)⟩, ⟨189, true, (30143/100000)⟩, ⟨569, true, (327529/1000000)⟩, ⟨389, true, (389087/1000000)⟩, ⟨278, true, (172533/500000)⟩, ⟨259, true, (77113/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨269, true, (73573/500000)⟩, ⟨234, true, (136341/1000000)⟩, ⟨29, true, (23663/200000)⟩, ⟨189, true, (30143/100000)⟩, ⟨569, true, (327529/1000000)⟩, ⟨389, true, (389087/1000000)⟩, ⟨278, true, (172533/500000)⟩, ⟨259, true, (77113/200000)⟩, ⟨247, true, (164227/500000)⟩, ⟨247, false, (551459/1000000)⟩, ⟨245, true, (839/2000)⟩, ⟨239, true, (92349/250000)⟩, ⟨14, true, (340483/1000000)⟩, ⟨13, true, (66163/200000)⟩, ⟨289, true, (88271/125000)⟩, ⟨249, true, (88271/125000)⟩, ⟨124, true, (185281/250000)⟩, ⟨35, true, (353413/500000)⟩, ⟨139, true, (7561/40000)⟩, ⟨127, true, (23069/100000)⟩, ⟨579, true, (128211/1000000)⟩, ⟨17, true, (154483/1000000)⟩, ⟨456, true, (467/2000)⟩, ⟨378, true, (203087/1000000)⟩, ⟨368, true, (124217/1000000)⟩, ⟨16, true, (28963/200000)⟩, ⟨679, true, (53159/500000)⟩, ⟨678, true, (38877/250000)⟩, ⟨179, true, (11543/100000)⟩, ⟨467, true, (71227/500000)⟩, ⟨134, false, (174557/200000)⟩, ⟨148, true, (161531/500000)⟩, ⟨127, false, (454189/1000000)⟩, ⟨146, false, (309313/500000)⟩, ⟨279, true, (82177/500000)⟩, ⟨149, true, (6389/62500)⟩, ⟨248, true, (161/1250)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 31, 32, 33, 35, 37, 39, 41, 42, 48, 50, 53, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 65, [16, 62, 65, 19, 9], ⟨126, true, (16389/100000)⟩⟩, ⟨.polynomial 83, [66, 15, 37, 1, 44], ⟨268, true, (4829/50000)⟩⟩, ⟨.polynomial 8, [19, 61, 73, 62, 51], ⟨356, true, (10763/62500)⟩⟩, ⟨.polynomial 10, [4, 34, 19, 64, 33], ⟨248, true, (129437/1000000)⟩⟩, ⟨.polynomial 91, [14, 39, 20, 60, 47], ⟨145, true, (63801/500000)⟩⟩, ⟨.polynomial 14, [13, 57, 11, 60, 37], ⟨478, true, (13791/100000)⟩⟩, ⟨.polynomial 90, [14, 34, 40, 61, 38], ⟨479, true, (14641/125000)⟩⟩, ⟨.polynomial 15, [9, 10, 76, 21, 54], ⟨129, true, (14513/125000)⟩⟩]
def state46 : List Endpoint := [⟨129, true, (14513/125000)⟩, ⟨479, true, (14641/125000)⟩, ⟨478, true, (13791/100000)⟩, ⟨145, true, (63801/500000)⟩, ⟨248, true, (129437/1000000)⟩, ⟨356, true, (10763/62500)⟩, ⟨268, true, (4829/50000)⟩, ⟨126, true, (16389/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 17, [23, 62, 0, 64, 50], ⟨149, true, (51127/500000)⟩⟩, ⟨.polynomial 20, [25, 77, 40, 81, 5, 34, 50], ⟨46, true, (140853/1000000)⟩⟩, ⟨.polynomial 26, [13, 77, 24, 69, 2, 34, 51], ⟨369, true, (16173/125000)⟩⟩, ⟨.polynomial 68, [73, 2, 37, 27, 11, 66, 44], ⟨279, true, (164863/1000000)⟩⟩, ⟨.polynomial 69, [78, 5, 17, 20, 23, 6, 52], ⟨347, true, (108211/500000)⟩⟩, ⟨.polynomial 73, [23, 41, 69, 32, 20, 68, 56], ⟨157, true, (120671/1000000)⟩⟩, ⟨.polynomial 84, [24, 65, 70, 20, 21, 8, 57], ⟨578, true, (70917/500000)⟩⟩, ⟨.polynomial 33, [87, 5, 80], ⟨24, true, (326853/1000000)⟩⟩]
def state47 : List Endpoint := [⟨24, true, (326853/1000000)⟩, ⟨578, true, (70917/500000)⟩, ⟨157, true, (120671/1000000)⟩, ⟨347, true, (108211/500000)⟩, ⟨279, true, (164863/1000000)⟩, ⟨369, true, (16173/125000)⟩, ⟨46, true, (140853/1000000)⟩, ⟨149, true, (51127/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 36, [83, 15, 75], ⟨123, true, (34989/100000)⟩⟩, ⟨.polynomial 85, [61, 82, 16], ⟨146, false, (618259/1000000)⟩⟩, ⟨.polynomial 76, [62, 26, 73], ⟨127, false, (90739/200000)⟩⟩, ⟨.polynomial 40, [82, 7, 39], ⟨259, true, (193037/500000)⟩⟩, ⟨.polynomial 86, [82, 18, 47], ⟨278, true, (5392/15625)⟩⟩, ⟨.polynomial 43, [76, 15, 73], ⟨148, true, (32391/100000)⟩⟩, ⟨.polynomial 78, [51, 15, 48], ⟨469, true, (3659/10000)⟩⟩, ⟨.polynomial 88, [18], ⟨134, false, (436199/500000)⟩⟩]
def state48 : List Endpoint := [⟨134, false, (436199/500000)⟩, ⟨469, true, (3659/10000)⟩, ⟨148, true, (32391/100000)⟩, ⟨278, true, (5392/15625)⟩, ⟨259, true, (193037/500000)⟩, ⟨127, false, (90739/200000)⟩, ⟨146, false, (618259/1000000)⟩, ⟨123, true, (34989/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 22, 92, 96, 36, 40, 2], ⟨146, true, (100227/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 23, 93, 97, 95, 33, 19], ⟨467, true, (35673/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [74, 50, 94, 97, 95, 44, 29], ⟨169, true, (18107/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [73, 86, 26, 94, 6, 50, 79], ⟨678, true, (156351/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 87, 27, 95, 16, 86, 56], ⟨679, true, (106391/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 88, 28, 96, 43, 34, 32], ⟨689, true, (380847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 52, 94, 95, 45, 10], ⟨269, true, (29443/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [40, 5, 93, 96, 104, 43, 52], ⟨16, true, (29021/200000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (29021/200000)⟩, ⟨269, true, (29443/200000)⟩, ⟨689, true, (380847/1000000)⟩, ⟨679, true, (106391/1000000)⟩, ⟨678, true, (156351/1000000)⟩, ⟨169, true, (18107/125000)⟩, ⟨467, true, (35673/250000)⟩, ⟨146, true, (100227/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨16, true, (29021/200000)⟩, ⟨269, true, (29443/200000)⟩, ⟨689, true, (380847/1000000)⟩, ⟨679, true, (106391/1000000)⟩, ⟨678, true, (156351/1000000)⟩, ⟨169, true, (18107/125000)⟩, ⟨467, true, (35673/250000)⟩, ⟨146, true, (100227/250000)⟩, ⟨134, false, (436199/500000)⟩, ⟨469, true, (3659/10000)⟩, ⟨148, true, (32391/100000)⟩, ⟨127, false, (90739/200000)⟩, ⟨146, false, (618259/1000000)⟩, ⟨123, true, (34989/100000)⟩, ⟨24, true, (326853/1000000)⟩, ⟨578, true, (70917/500000)⟩, ⟨157, true, (120671/1000000)⟩, ⟨347, true, (108211/500000)⟩, ⟨279, true, (164863/1000000)⟩, ⟨369, true, (16173/125000)⟩, ⟨149, true, (51127/500000)⟩, ⟨129, true, (14513/125000)⟩, ⟨479, true, (14641/125000)⟩, ⟨248, true, (129437/1000000)⟩, ⟨356, true, (10763/62500)⟩, ⟨126, true, (16389/100000)⟩, ⟨189, true, (30143/100000)⟩, ⟨569, true, (327529/1000000)⟩, ⟨389, true, (389087/1000000)⟩, ⟨247, true, (164227/500000)⟩, ⟨245, true, (839/2000)⟩, ⟨14, true, (340483/1000000)⟩, ⟨13, true, (66163/200000)⟩, ⟨289, true, (88271/125000)⟩, ⟨124, true, (185281/250000)⟩, ⟨179, true, (11543/100000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 31, 35, 36, 37, 40, 42, 44, 45, 46, 48, 60, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [42, 9, 1, 63, 23, 33], ⟨268, true, (96697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [43, 10, 2, 64, 65, 60, 29], ⟨368, true, (62213/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [44, 24, 20, 31, 66, 61, 30], ⟨378, true, (203989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [42, 5, 4, 2, 33, 58, 57], ⟨456, true, (7341/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 26, 60, 21, 36, 35, 71], ⟨17, true, (154837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 27, 61, 22, 62, 12, 10], ⟨167, true, (2829/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 0, 12, 59, 60, 58, 33], ⟨579, true, (64139/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [43, 10, 29, 13, 41, 32, 28], ⟨127, true, (57749/250000)⟩⟩]
def state50 : List Endpoint := [⟨127, true, (57749/250000)⟩, ⟨579, true, (64139/500000)⟩, ⟨167, true, (2829/20000)⟩, ⟨17, true, (154837/1000000)⟩, ⟨456, true, (7341/31250)⟩, ⟨378, true, (203989/1000000)⟩, ⟨368, true, (62213/500000)⟩, ⟨268, true, (96697/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 58, 23, 24, 32, 65, 6], ⟨367, true, (13379/125000)⟩⟩, ⟨.polynomial 48, [0, 60], ⟨35, true, (353441/500000)⟩⟩, ⟨.polynomial 49, [70, 4], ⟨124, true, (7413/10000)⟩⟩, ⟨.polynomial 50, [71, 14], ⟨249, true, (706241/1000000)⟩⟩, ⟨.polynomial 51, [72, 15], ⟨289, true, (706241/1000000)⟩⟩, ⟨.polynomial 53, [82, 13, 70], ⟨13, true, (66221/200000)⟩⟩, ⟨.polynomial 55, [82, 9, 67], ⟨14, true, (340837/1000000)⟩⟩, ⟨.polynomial 56, [80, 16, 34], ⟨239, true, (369599/1000000)⟩⟩]
def state51 : List Endpoint := [⟨239, true, (369599/1000000)⟩, ⟨14, true, (340837/1000000)⟩, ⟨13, true, (66221/200000)⟩, ⟨289, true, (706241/1000000)⟩, ⟨249, true, (706241/1000000)⟩, ⟨124, true, (7413/10000)⟩, ⟨35, true, (353441/500000)⟩, ⟨367, true, (13379/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 1, [79, 78, 12], ⟨245, true, (26307/62500)⟩⟩, ⟨.polynomial 2, [60, 9, 70], ⟨247, false, (551153/1000000)⟩⟩, ⟨.polynomial 57, [81, 78, 24], ⟨247, true, (82173/250000)⟩⟩, ⟨.polynomial 59, [80, 37, 12], ⟨259, true, (386141/1000000)⟩⟩, ⟨.polynomial 60, [80, 19, 24], ⟨278, true, (5407/15625)⟩⟩, ⟨.polynomial 61, [18, 77, 70], ⟨389, true, (389989/1000000)⟩⟩, ⟨.polynomial 63, [73, 15, 25], ⟨569, true, (327669/1000000)⟩⟩, ⟨.polynomial 89, [37, 44, 94, 11, 66], ⟨29, true, (118413/1000000)⟩⟩]
def state52 : List Endpoint := [⟨29, true, (118413/1000000)⟩, ⟨569, true, (327669/1000000)⟩, ⟨389, true, (389989/1000000)⟩, ⟨278, true, (5407/15625)⟩, ⟨259, true, (386141/1000000)⟩, ⟨247, true, (82173/250000)⟩, ⟨247, false, (551153/1000000)⟩, ⟨245, true, (26307/62500)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 4, [37, 47, 88, 13, 64], ⟨234, true, (34171/250000)⟩⟩, ⟨.polynomial 6, [88, 5, 13, 87, 69], ⟨269, true, (73617/500000)⟩⟩, ⟨.polynomial 65, [15, 86, 89, 18, 8], ⟨126, true, (82031/500000)⟩⟩, ⟨.polynomial 83, [90, 14, 50, 1, 69], ⟨268, true, (24177/250000)⟩⟩, ⟨.polynomial 8, [18, 85, 97, 86, 75], ⟨356, true, (21527/125000)⟩⟩, ⟨.polynomial 10, [4, 39, 18, 88, 37], ⟨248, true, (129773/1000000)⟩⟩, ⟨.polynomial 91, [13, 50, 19, 84, 72], ⟨145, true, (127799/1000000)⟩⟩, ⟨.polynomial 14, [12, 81, 10, 84, 42], ⟨478, true, (13831/100000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (13831/100000)⟩, ⟨145, true, (127799/1000000)⟩, ⟨248, true, (129773/1000000)⟩, ⟨356, true, (21527/125000)⟩, ⟨268, true, (24177/250000)⟩, ⟨126, true, (82031/500000)⟩, ⟨269, true, (73617/500000)⟩, ⟨234, true, (34171/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 90, [13, 67, 50, 85, 43], ⟨479, true, (5871/50000)⟩⟩, ⟨.polynomial 15, [9, 59, 100, 20, 79], ⟨129, true, (58073/500000)⟩⟩, ⟨.polynomial 17, [22, 86, 0, 88, 75], ⟨149, true, (25567/250000)⟩⟩, ⟨.polynomial 20, [24, 101, 45, 105, 5, 35, 75], ⟨46, true, (141071/1000000)⟩⟩, ⟨.polynomial 26, [62, 101, 23, 93, 2, 34, 76], ⟨369, true, (32357/250000)⟩⟩, ⟨.polynomial 68, [97, 2, 40, 26, 11, 90, 49], ⟨279, true, (82547/500000)⟩⟩, ⟨.polynomial 69, [102, 5, 16, 19, 22, 6, 77], ⟨347, true, (217097/1000000)⟩⟩, ⟨.polynomial 73, [22, 74, 93, 31, 19, 92, 81], ⟨157, true, (2419/20000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (2419/20000)⟩, ⟨347, true, (217097/1000000)⟩, ⟨279, true, (82547/500000)⟩, ⟨369, true, (32357/250000)⟩, ⟨46, true, (141071/1000000)⟩, ⟨149, true, (25567/250000)⟩, ⟨129, true, (58073/500000)⟩, ⟨479, true, (5871/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨157, true, (2419/20000)⟩, ⟨347, true, (217097/1000000)⟩, ⟨279, true, (82547/500000)⟩, ⟨369, true, (32357/250000)⟩, ⟨46, true, (141071/1000000)⟩, ⟨149, true, (25567/250000)⟩, ⟨129, true, (58073/500000)⟩, ⟨479, true, (5871/50000)⟩, ⟨478, true, (13831/100000)⟩, ⟨145, true, (127799/1000000)⟩, ⟨248, true, (129773/1000000)⟩, ⟨356, true, (21527/125000)⟩, ⟨268, true, (24177/250000)⟩, ⟨126, true, (82031/500000)⟩, ⟨569, true, (327669/1000000)⟩, ⟨389, true, (389989/1000000)⟩, ⟨278, true, (5407/15625)⟩, ⟨259, true, (386141/1000000)⟩, ⟨247, true, (82173/250000)⟩, ⟨247, false, (551153/1000000)⟩, ⟨245, true, (26307/62500)⟩, ⟨14, true, (340837/1000000)⟩, ⟨13, true, (66221/200000)⟩, ⟨289, true, (706241/1000000)⟩, ⟨249, true, (706241/1000000)⟩, ⟨124, true, (7413/10000)⟩, ⟨579, true, (64139/500000)⟩, ⟨17, true, (154837/1000000)⟩, ⟨456, true, (7341/31250)⟩, ⟨378, true, (203989/1000000)⟩, ⟨679, true, (106391/1000000)⟩, ⟨678, true, (156351/1000000)⟩, ⟨169, true, (18107/125000)⟩, ⟨467, true, (35673/250000)⟩, ⟨189, true, (30143/100000)⟩, ⟨179, true, (11543/100000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 33, 35, 36, 37, 43, 44, 45, 46, 66, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 84, [20, 49, 54, 16, 17, 8, 42], ⟨578, true, (28471/200000)⟩⟩, ⟨.polynomial 33, [71, 5, 64], ⟨24, true, (327071/1000000)⟩⟩, ⟨.polynomial 36, [67, 15, 59], ⟨123, true, (175031/500000)⟩⟩, ⟨.polynomial 85, [46, 66, 16], ⟨146, false, (618087/1000000)⟩⟩, ⟨.polynomial 76, [47, 22, 57], ⟨127, false, (453457/1000000)⟩⟩, ⟨.polynomial 40, [66, 7, 31], ⟨259, true, (96593/250000)⟩⟩, ⟨.polynomial 86, [66, 18, 37], ⟨278, true, (346059/1000000)⟩⟩, ⟨.polynomial 43, [60, 15, 57], ⟨148, true, (32431/100000)⟩⟩]
def state55 : List Endpoint := [⟨148, true, (32431/100000)⟩, ⟨278, true, (346059/1000000)⟩, ⟨259, true, (96593/250000)⟩, ⟨127, false, (453457/1000000)⟩, ⟨146, false, (618087/1000000)⟩, ⟨123, true, (175031/500000)⟩, ⟨24, true, (327071/1000000)⟩, ⟨578, true, (28471/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 78, [41, 15, 38], ⟨469, true, (366503/1000000)⟩⟩, ⟨.polynomial 88, [18], ⟨134, false, (872201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 22, 76, 80, 31, 35, 2], ⟨146, true, (25079/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 23, 77, 81, 79, 29, 19], ⟨467, true, (28561/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [57, 69, 25, 77, 5, 41, 62], ⟨678, true, (19593/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 70, 26, 78, 15, 69, 48], ⟨679, true, (106423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 71, 27, 79, 37, 29, 48], ⟨689, true, (190553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [59, 43, 77, 78, 39, 9], ⟨269, true, (29453/200000)⟩⟩]
def state56 : List Endpoint := [⟨269, true, (29453/200000)⟩, ⟨689, true, (190553/500000)⟩, ⟨679, true, (106423/1000000)⟩, ⟨678, true, (19593/125000)⟩, ⟨467, true, (28561/200000)⟩, ⟨146, true, (25079/62500)⟩, ⟨134, false, (872201/1000000)⟩, ⟨469, true, (366503/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [35, 4, 76, 79, 87, 37, 43], ⟨16, true, (145253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [59, 8, 1, 80, 27, 40], ⟨268, true, (96769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [60, 9, 2, 81, 82, 77, 33], ⟨368, true, (124521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 26, 21, 37, 83, 78, 34], ⟨378, true, (204407/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [59, 5, 4, 2, 40, 75, 74], ⟨456, true, (235623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [59, 28, 77, 22, 43, 42, 88], ⟨17, true, (155003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 29, 78, 23, 79, 11, 54], ⟨167, true, (141533/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 0, 11, 76, 77, 75, 37], ⟨579, true, (128309/1000000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (128309/1000000)⟩, ⟨167, true, (141533/1000000)⟩, ⟨17, true, (155003/1000000)⟩, ⟨456, true, (235623/1000000)⟩, ⟨378, true, (204407/1000000)⟩, ⟨368, true, (124521/1000000)⟩, ⟨268, true, (96769/1000000)⟩, ⟨16, true, (145253/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [60, 10, 31, 12, 49, 37, 30], ⟨127, true, (231139/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 75, 24, 25, 36, 82, 6], ⟨367, true, (107059/1000000)⟩⟩, ⟨.polynomial 48, [0, 77], ⟨35, true, (706909/1000000)⟩⟩, ⟨.polynomial 49, [87, 4], ⟨124, true, (741383/1000000)⟩⟩, ⟨.polynomial 50, [88, 14], ⟨249, true, (706273/1000000)⟩⟩, ⟨.polynomial 51, [89, 15], ⟨289, true, (706273/1000000)⟩⟩, ⟨.polynomial 53, [99, 13, 87], ⟨13, true, (331253/1000000)⟩⟩, ⟨.polynomial 55, [99, 9, 84], ⟨14, true, (341003/1000000)⟩⟩]
def state58 : List Endpoint := [⟨14, true, (341003/1000000)⟩, ⟨13, true, (331253/1000000)⟩, ⟨289, true, (706273/1000000)⟩, ⟨249, true, (706273/1000000)⟩, ⟨124, true, (741383/1000000)⟩, ⟨35, true, (706909/1000000)⟩, ⟨367, true, (107059/1000000)⟩, ⟨127, true, (231139/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨14, true, (341003/1000000)⟩, ⟨13, true, (331253/1000000)⟩, ⟨289, true, (706273/1000000)⟩, ⟨249, true, (706273/1000000)⟩, ⟨124, true, (741383/1000000)⟩, ⟨35, true, (706909/1000000)⟩, ⟨127, true, (231139/1000000)⟩, ⟨579, true, (128309/1000000)⟩, ⟨17, true, (155003/1000000)⟩, ⟨456, true, (235623/1000000)⟩, ⟨378, true, (204407/1000000)⟩, ⟨368, true, (124521/1000000)⟩, ⟨268, true, (96769/1000000)⟩, ⟨16, true, (145253/1000000)⟩, ⟨269, true, (29453/200000)⟩, ⟨679, true, (106423/1000000)⟩, ⟨678, true, (19593/125000)⟩, ⟨467, true, (28561/200000)⟩, ⟨134, false, (872201/1000000)⟩, ⟨148, true, (32431/100000)⟩, ⟨127, false, (453457/1000000)⟩, ⟨146, false, (618087/1000000)⟩, ⟨123, true, (175031/500000)⟩, ⟨24, true, (327071/1000000)⟩, ⟨279, true, (82547/500000)⟩, ⟨369, true, (32357/250000)⟩, ⟨149, true, (25567/250000)⟩, ⟨129, true, (58073/500000)⟩, ⟨248, true, (129773/1000000)⟩, ⟨169, true, (18107/125000)⟩, ⟨189, true, (30143/100000)⟩, ⟨179, true, (11543/100000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 27, 28, 29, 30, 34, 35, 37, 38, 42, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 56, [61, 14, 25], ⟨239, true, (369693/1000000)⟩⟩, ⟨.polynomial 1, [60, 59, 10], ⟨245, true, (421623/1000000)⟩⟩, ⟨.polynomial 2, [41, 8, 51], ⟨247, false, (55101/100000)⟩⟩, ⟨.polynomial 57, [62, 59, 20], ⟨247, true, (65761/200000)⟩⟩, ⟨.polynomial 59, [61, 28, 11], ⟨259, true, (386403/1000000)⟩⟩, ⟨.polynomial 60, [61, 17, 21], ⟨278, true, (346513/1000000)⟩⟩, ⟨.polynomial 61, [16, 58, 51], ⟨389, true, (390407/1000000)⟩⟩, ⟨.polynomial 63, [54, 14, 22], ⟨569, true, (81933/250000)⟩⟩]
def state59 : List Endpoint := [⟨569, true, (81933/250000)⟩, ⟨389, true, (390407/1000000)⟩, ⟨278, true, (346513/1000000)⟩, ⟨259, true, (386403/1000000)⟩, ⟨247, true, (65761/200000)⟩, ⟨247, false, (55101/100000)⟩, ⟨245, true, (421623/1000000)⟩, ⟨239, true, (369693/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 89, [31, 35, 75, 11, 47], ⟨29, true, (118461/1000000)⟩⟩, ⟨.polynomial 4, [31, 37, 69, 13, 45], ⟨234, true, (136861/1000000)⟩⟩, ⟨.polynomial 6, [69, 5, 13, 68, 50], ⟨269, true, (147273/1000000)⟩⟩, ⟨.polynomial 65, [15, 67, 70, 17, 8], ⟨126, true, (164143/1000000)⟩⟩, ⟨.polynomial 83, [71, 14, 40, 1, 50], ⟨268, true, (48387/500000)⟩⟩, ⟨.polynomial 8, [18, 66, 78, 67, 56], ⟨356, true, (8611/50000)⟩⟩, ⟨.polynomial 10, [4, 33, 18, 69, 32], ⟨248, true, (6497/50000)⟩⟩, ⟨.polynomial 91, [13, 41, 19, 65, 53], ⟨145, true, (63949/500000)⟩⟩]
def state60 : List Endpoint := [⟨145, true, (63949/500000)⟩, ⟨248, true, (6497/50000)⟩, ⟨356, true, (8611/50000)⟩, ⟨268, true, (48387/500000)⟩, ⟨126, true, (164143/1000000)⟩, ⟨269, true, (147273/1000000)⟩, ⟨234, true, (136861/1000000)⟩, ⟨29, true, (118461/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 14, [12, 62, 10, 65, 36], ⟨478, true, (138501/1000000)⟩⟩, ⟨.polynomial 90, [13, 48, 41, 66, 37], ⟨479, true, (58779/500000)⟩⟩, ⟨.polynomial 15, [9, 48, 81, 20, 60], ⟨129, true, (58083/500000)⟩⟩, ⟨.polynomial 17, [22, 67, 0, 69, 56], ⟨149, true, (51137/500000)⟩⟩, ⟨.polynomial 20, [24, 82, 39, 86, 5, 33, 56], ⟨46, true, (17647/125000)⟩⟩, ⟨.polynomial 26, [51, 82, 23, 74, 2, 32, 57], ⟨369, true, (129447/1000000)⟩⟩, ⟨.polynomial 68, [78, 2, 37, 26, 11, 71, 43], ⟨279, true, (413/2500)⟩⟩, ⟨.polynomial 69, [83, 5, 16, 19, 22, 6, 58], ⟨347, true, (43483/200000)⟩⟩]
def state61 : List Endpoint := [⟨347, true, (43483/200000)⟩, ⟨279, true, (413/2500)⟩, ⟨369, true, (129447/1000000)⟩, ⟨46, true, (17647/125000)⟩, ⟨149, true, (51137/500000)⟩, ⟨129, true, (58083/500000)⟩, ⟨479, true, (58779/500000)⟩, ⟨478, true, (138501/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 73, [22, 55, 74, 30, 19, 73, 62], ⟨157, true, (121087/1000000)⟩⟩, ⟨.polynomial 84, [23, 70, 75, 19, 20, 8, 63], ⟨578, true, (28521/200000)⟩⟩, ⟨.polynomial 33, [92, 5, 85], ⟨24, true, (40897/125000)⟩⟩, ⟨.polynomial 36, [88, 15, 80], ⟨123, true, (350143/1000000)⟩⟩, ⟨.polynomial 85, [67, 87, 16], ⟨146, false, (309003/500000)⟩⟩, ⟨.polynomial 76, [68, 25, 78], ⟨127, false, (14167/31250)⟩⟩, ⟨.polynomial 40, [87, 7, 37], ⟨259, true, (386509/1000000)⟩⟩, ⟨.polynomial 86, [87, 18, 47], ⟨278, true, (173259/500000)⟩⟩]
def state62 : List Endpoint := [⟨278, true, (173259/500000)⟩, ⟨259, true, (386509/1000000)⟩, ⟨127, false, (14167/31250)⟩, ⟨146, false, (309003/500000)⟩, ⟨123, true, (350143/1000000)⟩, ⟨24, true, (40897/125000)⟩, ⟨578, true, (28521/200000)⟩, ⟨157, true, (121087/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 43, [81, 15, 78], ⟨148, true, (324501/1000000)⟩⟩, ⟨.polynomial 78, [50, 15, 48], ⟨469, true, (183393/500000)⟩⟩, ⟨.polynomial 88, [18], ⟨134, false, (436051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 22, 97, 101, 35, 39, 2], ⟨146, true, (401433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 23, 98, 102, 100, 32, 19], ⟨467, true, (142859/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 90, 25, 98, 5, 47, 83], ⟨678, true, (2452/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 91, 26, 99, 15, 90, 69], ⟨679, true, (53219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 92, 27, 100, 41, 32, 69], ⟨689, true, (190613/500000)⟩⟩]
def state63 : List Endpoint := [⟨689, true, (190613/500000)⟩, ⟨679, true, (53219/500000)⟩, ⟨678, true, (2452/15625)⟩, ⟨467, true, (142859/1000000)⟩, ⟨146, true, (401433/1000000)⟩, ⟨134, false, (436051/500000)⟩, ⟨469, true, (183393/500000)⟩, ⟨148, true, (324501/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨689, true, (190613/500000)⟩, ⟨679, true, (53219/500000)⟩, ⟨678, true, (2452/15625)⟩, ⟨467, true, (142859/1000000)⟩, ⟨146, true, (401433/1000000)⟩, ⟨134, false, (436051/500000)⟩, ⟨469, true, (183393/500000)⟩, ⟨148, true, (324501/1000000)⟩, ⟨259, true, (386509/1000000)⟩, ⟨127, false, (14167/31250)⟩, ⟨146, false, (309003/500000)⟩, ⟨123, true, (350143/1000000)⟩, ⟨24, true, (40897/125000)⟩, ⟨578, true, (28521/200000)⟩, ⟨157, true, (121087/1000000)⟩, ⟨347, true, (43483/200000)⟩, ⟨279, true, (413/2500)⟩, ⟨369, true, (129447/1000000)⟩, ⟨129, true, (58083/500000)⟩, ⟨479, true, (58779/500000)⟩, ⟨248, true, (6497/50000)⟩, ⟨356, true, (8611/50000)⟩, ⟨126, true, (164143/1000000)⟩, ⟨569, true, (81933/250000)⟩, ⟨389, true, (390407/1000000)⟩, ⟨247, true, (65761/200000)⟩, ⟨247, false, (55101/100000)⟩, ⟨245, true, (421623/1000000)⟩, ⟨14, true, (341003/1000000)⟩, ⟨13, true, (331253/1000000)⟩, ⟨289, true, (706273/1000000)⟩, ⟨249, true, (706273/1000000)⟩, ⟨124, true, (741383/1000000)⟩, ⟨17, true, (155003/1000000)⟩, ⟨456, true, (235623/1000000)⟩, ⟨169, true, (18107/125000)⟩, ⟨189, true, (30143/100000)⟩, ⟨179, true, (11543/100000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 26, 28, 32, 33, 36, 37, 38, 40, 41, 42, 43, 44, 48, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [46, 34, 64, 65, 31, 8], ⟨269, true, (18411/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [27, 4, 63, 66, 74, 29, 34], ⟨16, true, (145323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [46, 8, 1, 67, 22, 32], ⟨268, true, (24201/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [47, 9, 2, 68, 69, 64, 27], ⟨368, true, (62283/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [48, 23, 20, 29, 70, 65, 28], ⟨378, true, (204603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [46, 5, 4, 2, 32, 62, 61], ⟨456, true, (235977/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [46, 25, 64, 21, 35, 34, 75], ⟨17, true, (155083/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 26, 65, 22, 66, 11, 42], ⟨167, true, (35393/250000)⟩⟩]
def state64 : List Endpoint := [⟨167, true, (35393/250000)⟩, ⟨17, true, (155083/1000000)⟩, ⟨456, true, (235977/1000000)⟩, ⟨378, true, (204603/1000000)⟩, ⟨368, true, (62283/500000)⟩, ⟨268, true, (24201/250000)⟩, ⟨16, true, (145323/1000000)⟩, ⟨269, true, (18411/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 0, 11, 63, 64, 62, 31], ⟨579, true, (128323/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [47, 10, 28, 12, 41, 31, 27], ⟨127, true, (231207/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 62, 23, 24, 31, 69, 6], ⟨367, true, (107071/1000000)⟩⟩, ⟨.polynomial 48, [0, 64], ⟨35, true, (706921/1000000)⟩⟩, ⟨.polynomial 49, [74, 4], ⟨124, true, (370711/500000)⟩⟩, ⟨.polynomial 50, [75, 14], ⟨249, true, (44143/62500)⟩⟩, ⟨.polynomial 51, [76, 15], ⟨289, true, (44143/62500)⟩⟩, ⟨.polynomial 55, [85, 8, 70], ⟨14, true, (341083/1000000)⟩⟩]
def state65 : List Endpoint := [⟨14, true, (341083/1000000)⟩, ⟨289, true, (44143/62500)⟩, ⟨249, true, (44143/62500)⟩, ⟨124, true, (370711/500000)⟩, ⟨35, true, (706921/1000000)⟩, ⟨367, true, (107071/1000000)⟩, ⟨127, true, (231207/1000000)⟩, ⟨579, true, (128323/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [83, 15, 33], ⟨239, true, (73947/200000)⟩⟩, ⟨.polynomial 1, [82, 81, 11], ⟨245, true, (421977/1000000)⟩⟩, ⟨.polynomial 2, [63, 8, 73], ⟨247, false, (275471/500000)⟩⟩, ⟨.polynomial 57, [84, 81, 22], ⟨247, true, (328859/1000000)⟩⟩, ⟨.polynomial 59, [83, 36, 11], ⟨259, true, (386523/1000000)⟩⟩, ⟨.polynomial 60, [83, 18, 23], ⟨278, true, (86683/250000)⟩⟩, ⟨.polynomial 61, [17, 80, 73], ⟨389, true, (390603/1000000)⟩⟩, ⟨.polynomial 63, [76, 14, 24], ⟨569, true, (327761/1000000)⟩⟩]
def state66 : List Endpoint := [⟨569, true, (327761/1000000)⟩, ⟨389, true, (390603/1000000)⟩, ⟨278, true, (86683/250000)⟩, ⟨259, true, (386523/1000000)⟩, ⟨247, true, (328859/1000000)⟩, ⟨247, false, (275471/500000)⟩, ⟨245, true, (421977/1000000)⟩, ⟨239, true, (73947/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 89, [36, 42, 97, 10, 69], ⟨29, true, (29621/250000)⟩⟩, ⟨.polynomial 4, [36, 45, 91, 12, 67], ⟨234, true, (34237/250000)⟩⟩, ⟨.polynomial 6, [91, 5, 12, 90, 72], ⟨269, true, (147291/1000000)⟩⟩, ⟨.polynomial 65, [14, 89, 92, 17, 8], ⟨126, true, (164181/1000000)⟩⟩, ⟨.polynomial 83, [93, 13, 48, 1, 72], ⟨268, true, (48403/500000)⟩⟩, ⟨.polynomial 8, [17, 88, 100, 89, 78], ⟨356, true, (172221/1000000)⟩⟩, ⟨.polynomial 10, [4, 37, 17, 91, 35], ⟨248, true, (130021/1000000)⟩⟩, ⟨.polynomial 14, [11, 83, 9, 86, 40], ⟨478, true, (4331/31250)⟩⟩]
def state67 : List Endpoint := [⟨478, true, (4331/31250)⟩, ⟨248, true, (130021/1000000)⟩, ⟨356, true, (172221/1000000)⟩, ⟨268, true, (48403/500000)⟩, ⟨126, true, (164181/1000000)⟩, ⟨269, true, (147291/1000000)⟩, ⟨234, true, (34237/250000)⟩, ⟨29, true, (29621/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨478, true, (4331/31250)⟩, ⟨248, true, (130021/1000000)⟩, ⟨356, true, (172221/1000000)⟩, ⟨268, true, (48403/500000)⟩, ⟨126, true, (164181/1000000)⟩, ⟨269, true, (147291/1000000)⟩, ⟨29, true, (29621/250000)⟩, ⟨569, true, (327761/1000000)⟩, ⟨389, true, (390603/1000000)⟩, ⟨278, true, (86683/250000)⟩, ⟨259, true, (386523/1000000)⟩, ⟨247, true, (328859/1000000)⟩, ⟨247, false, (275471/500000)⟩, ⟨245, true, (421977/1000000)⟩, ⟨239, true, (73947/200000)⟩, ⟨14, true, (341083/1000000)⟩, ⟨289, true, (44143/62500)⟩, ⟨249, true, (44143/62500)⟩, ⟨124, true, (370711/500000)⟩, ⟨127, true, (231207/1000000)⟩, ⟨579, true, (128323/1000000)⟩, ⟨17, true, (155083/1000000)⟩, ⟨456, true, (235977/1000000)⟩, ⟨378, true, (204603/1000000)⟩, ⟨16, true, (145323/1000000)⟩, ⟨679, true, (53219/500000)⟩, ⟨678, true, (2452/15625)⟩, ⟨467, true, (142859/1000000)⟩, ⟨148, true, (324501/1000000)⟩, ⟨127, false, (14167/31250)⟩, ⟨146, false, (309003/500000)⟩, ⟨279, true, (413/2500)⟩, ⟨169, true, (18107/125000)⟩, ⟨189, true, (30143/100000)⟩, ⟨179, true, (11543/100000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 26, 27, 30, 33, 34, 35, 39, 41, 42, 48, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 90, [11, 34, 31, 51, 29], ⟨479, true, (117623/1000000)⟩⟩, ⟨.polynomial 15, [7, 34, 65, 17, 46], ⟨129, true, (4647/40000)⟩⟩, ⟨.polynomial 17, [19, 52, 0, 54, 42], ⟨149, true, (102277/1000000)⟩⟩, ⟨.polynomial 20, [21, 66, 31, 70, 4, 27, 42], ⟨46, true, (141227/1000000)⟩⟩, ⟨.polynomial 68, [61, 1, 29, 22, 9, 55, 34], ⟨279, true, (165249/1000000)⟩⟩, ⟨.polynomial 69, [66, 4, 13, 16, 19, 5, 43], ⟨347, true, (54391/250000)⟩⟩, ⟨.polynomial 73, [19, 40, 58, 25, 16, 57, 47], ⟨157, true, (60577/500000)⟩⟩, ⟨.polynomial 84, [20, 54, 59, 16, 17, 7, 48], ⟨578, true, (5709/40000)⟩⟩]
def state68 : List Endpoint := [⟨578, true, (5709/40000)⟩, ⟨157, true, (60577/500000)⟩, ⟨347, true, (54391/250000)⟩, ⟨279, true, (165249/1000000)⟩, ⟨46, true, (141227/1000000)⟩, ⟨149, true, (102277/1000000)⟩, ⟨129, true, (4647/40000)⟩, ⟨479, true, (117623/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 33, [75, 4, 68], ⟨24, true, (327227/1000000)⟩⟩, ⟨.polynomial 85, [51, 69, 13], ⟨146, false, (38623/62500)⟩⟩, ⟨.polynomial 76, [52, 21, 61], ⟨127, false, (45329/100000)⟩⟩, ⟨.polynomial 40, [69, 6, 31], ⟨259, true, (96643/250000)⟩⟩, ⟨.polynomial 86, [69, 15, 38], ⟨278, true, (173367/500000)⟩⟩, ⟨.polynomial 43, [64, 13, 61], ⟨148, true, (20287/62500)⟩⟩, ⟨.polynomial 78, [41, 13, 39], ⟨469, true, (9173/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 18, 78, 82, 30, 33, 1], ⟨146, true, (200757/500000)⟩⟩]
def state69 : List Endpoint := [⟨146, true, (200757/500000)⟩, ⟨469, true, (9173/25000)⟩, ⟨148, true, (20287/62500)⟩, ⟨278, true, (173367/500000)⟩, ⟨259, true, (96643/250000)⟩, ⟨127, false, (45329/100000)⟩, ⟨146, false, (38623/62500)⟩, ⟨24, true, (327227/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 19, 79, 83, 81, 27, 16], ⟨467, true, (28577/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [61, 72, 21, 79, 4, 40, 65], ⟨678, true, (78507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 73, 22, 80, 13, 72, 52], ⟨679, true, (21289/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 74, 23, 81, 35, 27, 52], ⟨689, true, (381283/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [63, 42, 79, 80, 37, 8], ⟨269, true, (73649/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [33, 4, 78, 81, 89, 36, 42], ⟨16, true, (36339/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [63, 7, 1, 82, 23, 38], ⟨268, true, (96821/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 8, 2, 83, 84, 79, 31], ⟨368, true, (62293/500000)⟩⟩]
def state70 : List Endpoint := [⟨368, true, (62293/500000)⟩, ⟨268, true, (96821/1000000)⟩, ⟨16, true, (36339/250000)⟩, ⟨269, true, (73649/500000)⟩, ⟨689, true, (381283/1000000)⟩, ⟨679, true, (21289/200000)⟩, ⟨678, true, (78507/500000)⟩, ⟨467, true, (28577/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨368, true, (62293/500000)⟩, ⟨268, true, (96821/1000000)⟩, ⟨16, true, (36339/250000)⟩, ⟨269, true, (73649/500000)⟩, ⟨689, true, (381283/1000000)⟩, ⟨679, true, (21289/200000)⟩, ⟨678, true, (78507/500000)⟩, ⟨467, true, (28577/200000)⟩, ⟨146, true, (200757/500000)⟩, ⟨127, false, (45329/100000)⟩, ⟨146, false, (38623/62500)⟩, ⟨24, true, (327227/1000000)⟩, ⟨578, true, (5709/40000)⟩, ⟨157, true, (60577/500000)⟩, ⟨347, true, (54391/250000)⟩, ⟨279, true, (165249/1000000)⟩, ⟨129, true, (4647/40000)⟩, ⟨479, true, (117623/1000000)⟩, ⟨356, true, (172221/1000000)⟩, ⟨126, true, (164181/1000000)⟩, ⟨569, true, (327761/1000000)⟩, ⟨245, true, (421977/1000000)⟩, ⟨124, true, (370711/500000)⟩, ⟨169, true, (18107/125000)⟩, ⟨189, true, (30143/100000)⟩, ⟨179, true, (11543/100000)⟩, ⟨469, false, (627487/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨259, false, (149571/200000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨89, false, (21820254761/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 28, 31, 37, 42, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 92] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [29, 4, 3, 1, 21, 41, 40], ⟨456, true, (29519/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [29, 18, 43, 15, 44, 9, 24], ⟨167, true, (141591/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [12, 0, 9, 41, 42, 40, 22], ⟨579, true, (128329/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [29, 8, 20, 10, 25, 22, 19], ⟨127, true, (115619/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [31, 40, 16, 17, 22, 47, 4], ⟨367, true, (107077/1000000)⟩⟩, ⟨.polynomial 48, [0, 42], ⟨35, true, (706927/1000000)⟩⟩, ⟨.polynomial 49, [51, 4], ⟨124, true, (741441/1000000)⟩⟩, ⟨.polynomial 50, [52, 12], ⟨249, true, (141259/200000)⟩⟩]
def state71 : List Endpoint := [⟨249, true, (141259/200000)⟩, ⟨124, true, (741441/1000000)⟩, ⟨35, true, (706927/1000000)⟩, ⟨367, true, (107077/1000000)⟩, ⟨127, true, (115619/500000)⟩, ⟨579, true, (128329/1000000)⟩, ⟨167, true, (141591/1000000)⟩, ⟨456, true, (29519/125000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 51, [53, 13], ⟨289, true, (141259/200000)⟩⟩, ⟨.polynomial 53, [61, 11, 52], ⟨13, true, (82839/250000)⟩⟩, ⟨.polynomial 54, [62, 60, 10], ⟨38, true, (155293/500000)⟩⟩, ⟨.polynomial 1, [59, 58, 10], ⟨245, true, (52769/125000)⟩⟩, ⟨.polynomial 2, [44, 8, 51], ⟨247, false, (550911/1000000)⟩⟩, ⟨.polynomial 57, [61, 58, 20], ⟨247, true, (65777/200000)⟩⟩, ⟨.polynomial 59, [60, 29, 11], ⟨259, true, (193289/500000)⟩⟩, ⟨.polynomial 60, [60, 16, 21], ⟨278, true, (69367/200000)⟩⟩]
def state72 : List Endpoint := [⟨278, true, (69367/200000)⟩, ⟨259, true, (193289/500000)⟩, ⟨247, true, (65777/200000)⟩, ⟨247, false, (550911/1000000)⟩, ⟨245, true, (52769/125000)⟩, ⟨38, true, (155293/500000)⟩, ⟨13, true, (82839/250000)⟩, ⟨289, true, (141259/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 89, [27, 32, 69, 8, 48], ⟨29, true, (23699/200000)⟩⟩, ⟨.polynomial 6, [65, 2, 9, 64, 50], ⟨269, true, (1473/10000)⟩⟩, ⟨.polynomial 65, [11, 63, 66, 14, 5], ⟨126, true, (164199/1000000)⟩⟩, ⟨.polynomial 14, [5, 55, 3, 58, 28], ⟨478, true, (27727/200000)⟩⟩, ⟨.polynomial 15, [3, 44, 71, 11, 54], ⟨129, true, (5809/50000)⟩⟩, ⟨.polynomial 17, [13, 59, 0, 61, 51], ⟨149, true, (102279/1000000)⟩⟩, ⟨.polynomial 68, [67, 0, 27, 15, 4, 61, 32], ⟨279, true, (165273/1000000)⟩⟩, ⟨.polynomial 73, [11, 48, 63, 19, 8, 62, 54], ⟨157, true, (60593/500000)⟩⟩]
def state73 : List Endpoint := [⟨157, true, (60593/500000)⟩, ⟨279, true, (165273/1000000)⟩, ⟨149, true, (102279/1000000)⟩, ⟨129, true, (5809/50000)⟩, ⟨478, true, (27727/200000)⟩, ⟨126, true, (164199/1000000)⟩, ⟨269, true, (1473/10000)⟩, ⟨29, true, (23699/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨157, true, (60593/500000)⟩, ⟨279, true, (165273/1000000)⟩, ⟨478, true, (27727/200000)⟩, ⟨126, true, (164199/1000000)⟩, ⟨278, true, (69367/200000)⟩, ⟨259, true, (193289/500000)⟩, ⟨245, true, (52769/125000)⟩, ⟨38, true, (155293/500000)⟩, ⟨13, true, (82839/250000)⟩, ⟨289, true, (141259/200000)⟩, ⟨249, true, (141259/200000)⟩, ⟨124, true, (741441/1000000)⟩, ⟨35, true, (706927/1000000)⟩, ⟨579, true, (128329/1000000)⟩, ⟨456, true, (29519/125000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨245, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 4, 5, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21, 23, 51, 55, 57, 59, 60, 63, 64, 67, 68, 70, 71, 72, 73, 74] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 84, [6, 18, 21, 4, 5, 2, 16], ⟨578, true, (71391/500000)⟩⟩, ⟨.polynomial 36, [28, 4, 23], ⟨123, true, (350199/1000000)⟩⟩, ⟨.polynomial 40, [26, 3, 15], ⟨259, true, (193301/500000)⟩⟩, ⟨.polynomial 43, [23, 5, 22], ⟨148, true, (64927/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [21, 18, 29, 30, 14, 1], ⟨269, true, (147303/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [20, 24, 4, 5, 17, 13, 12], ⟨37, true, (360669/1000000)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (360669/1000000)⟩, ⟨269, true, (147303/1000000)⟩, ⟨148, true, (64927/200000)⟩, ⟨259, true, (193301/500000)⟩, ⟨123, true, (350199/1000000)⟩, ⟨578, true, (71391/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-155293/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-706927/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-82839/250000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-350199/1000000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-141259/200000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-741441/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-193301/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-64927/200000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-147303/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-165273/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-360669/1000000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (155293/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((155293/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (706927/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((706927/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (82839/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((82839/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (350199/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((350199/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (141259/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((141259/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (741441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((741441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (193301/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((193301/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨148, true, (64927/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((64927/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (147303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((147303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (165273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((165273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (360669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((360669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((1559/12500),(19781/40000)), ((123907/1000000),(58749/125000)), ((547017/1000000),(108693/125000)), ((106153/250000),(108693/125000)), ((510479/1000000),(108693/125000)), ((156849/250000),(10941/12500)), ((13559/50000),(319707/500000)), ((1559/12500),(434643/1000000)), ((5783/20000),(68937/100000)), ((27529/62500),(780833/1000000)), ((207543/250000),1), ((15717/100000),(273159/500000)), ((123907/1000000),(483447/1000000)), ((806159/1000000),1)]

def box0 : Box := [((24871/200000),(495491/1000000)), ((6189/50000),(471703/1000000)), ((135849/250000),(174327/200000)), ((13267/31250),(174327/200000)), ((255191/500000),(174327/200000)), ((312597/500000),(175129/200000)), ((269241/1000000),(40103/62500)), ((24871/200000),(440403/1000000)), ((14021/50000),(693853/1000000)), ((435953/1000000),(781569/1000000)), ((33203/40000),1), ((151451/1000000),(553059/1000000)), ((6189/50000),(247391/500000)), ((80607/100000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(151451/1000000)⟩, ⟨1,2,true,(135849/250000)⟩, ⟨2,0,false,(495491/1000000)⟩, ⟨3,1,false,(471703/1000000)⟩, ⟨4,10,true,(33203/40000)⟩, ⟨4,13,true,(80607/100000)⟩, ⟨5,5,true,(312597/500000)⟩, ⟨6,4,true,(255191/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmpppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24871/200000),(495491/1000000)), ((6189/50000),(471703/1000000)), ((135849/250000),(870867/1000000)), ((13267/31250),(174327/200000)), ((255191/500000),(174327/200000)), ((312597/500000),(175129/200000)), ((271083/1000000),(80107/125000)), ((124483/1000000),(440403/1000000)), ((289053/1000000),(693853/1000000)), ((435953/1000000),(390743/500000)), ((33203/40000),1), ((151451/1000000),(273841/500000)), ((6189/50000),(485033/1000000)), ((80607/100000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(485033/1000000)⟩, ⟨7,2,false,(870867/1000000)⟩, ⟨8,11,false,(273841/500000)⟩, ⟨9,7,true,(124483/1000000)⟩, ⟨10,6,false,(80107/125000)⟩, ⟨11,6,true,(271083/1000000)⟩, ⟨12,8,true,(289053/1000000)⟩, ⟨13,9,false,(390743/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124483/1000000),(495491/1000000)), ((123829/1000000),(471703/1000000)), ((135849/250000),(870867/1000000)), ((13267/31250),(174327/200000)), ((255191/500000),(870867/1000000)), ((312597/500000),(875517/1000000)), ((271083/1000000),(80107/125000)), ((124483/1000000),(217969/500000)), ((289053/1000000),(138249/200000)), ((17577/40000),(390743/500000)), ((33203/40000),1), ((151451/1000000),(273841/500000)), ((123829/1000000),(485033/1000000)), ((80607/100000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(217969/500000)⟩, ⟨15,9,true,(17577/40000)⟩, ⟨16,8,false,(138249/200000)⟩, ⟨17,4,false,(870867/1000000)⟩, ⟨18,0,true,(124483/1000000)⟩, ⟨19,5,false,(875517/1000000)⟩, ⟨20,12,true,(123829/1000000)⟩, ⟨21,1,true,(123829/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124483/1000000),(123757/250000)), ((123829/1000000),(117719/250000)), ((545917/1000000),(870867/1000000)), ((212287/500000),(870867/1000000)), ((255191/500000),(870867/1000000)), ((312597/500000),(875517/1000000)), ((271083/1000000),(80107/125000)), ((124483/1000000),(217969/500000)), ((289053/1000000),(138249/200000)), ((17577/40000),(390743/500000)), ((207531/250000),1), ((77607/500000),(273841/500000)), ((123829/1000000),(485033/1000000)), ((161223/200000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(870867/1000000)⟩, ⟨23,3,true,(212287/500000)⟩, ⟨0,11,true,(77607/500000)⟩, ⟨1,2,true,(545917/1000000)⟩, ⟨2,0,false,(123757/250000)⟩, ⟨3,1,false,(117719/250000)⟩, ⟨4,10,true,(207531/250000)⟩, ⟨4,13,true,(161223/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124483/1000000),(123757/250000)), ((123829/1000000),(117719/250000)), ((545917/1000000),(870049/1000000)), ((212287/500000),(870867/1000000)), ((510431/1000000),(870867/1000000)), ((313131/500000),(875517/1000000)), ((67783/250000),(639977/1000000)), ((31157/250000),(217969/500000)), ((289053/1000000),(138249/200000)), ((17577/40000),(390743/500000)), ((207531/250000),1), ((77607/500000),(273511/500000)), ((123829/1000000),(96853/200000)), ((161223/200000),1)]
def cutGroup4 : List Cut := [⟨5,5,true,(313131/500000)⟩, ⟨6,4,true,(510431/1000000)⟩, ⟨6,12,false,(96853/200000)⟩, ⟨7,2,false,(870049/1000000)⟩, ⟨8,11,false,(273511/500000)⟩, ⟨9,7,true,(31157/250000)⟩, ⟨10,6,false,(639977/1000000)⟩, ⟨11,6,true,(67783/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31157/250000),(123757/250000)), ((123829/1000000),(117719/250000)), ((545917/1000000),(870049/1000000)), ((212287/500000),(870867/1000000)), ((510431/1000000),(870049/1000000)), ((313131/500000),(218843/250000)), ((67783/250000),(639977/1000000)), ((31157/250000),(435303/1000000)), ((144551/500000),(690339/1000000)), ((440121/1000000),(781173/1000000)), ((207531/250000),1), ((77607/500000),(273511/500000)), ((123829/1000000),(96853/200000)), ((161223/200000),1)]
def cutGroup5 : List Cut := [⟨12,8,true,(144551/500000)⟩, ⟨13,9,false,(781173/1000000)⟩, ⟨14,7,false,(435303/1000000)⟩, ⟨15,9,true,(440121/1000000)⟩, ⟨16,8,false,(690339/1000000)⟩, ⟨17,4,false,(870049/1000000)⟩, ⟨18,0,true,(31157/250000)⟩, ⟨19,5,false,(218843/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31157/250000),(19781/40000)), ((123877/1000000),(58749/125000)), ((547017/1000000),(870049/1000000)), ((424597/1000000),(870049/1000000)), ((510431/1000000),(870049/1000000)), ((313131/500000),(218843/250000)), ((67783/250000),(639977/1000000)), ((31157/250000),(435303/1000000)), ((144551/500000),(690339/1000000)), ((440121/1000000),(781173/1000000)), ((207531/250000),1), ((15717/100000),(273511/500000)), ((123877/1000000),(96853/200000)), ((161223/200000),1)]
def cutGroup6 : List Cut := [⟨20,12,true,(123877/1000000)⟩, ⟨21,1,true,(123877/1000000)⟩, ⟨22,3,false,(870049/1000000)⟩, ⟨23,3,true,(424597/1000000)⟩, ⟨0,11,true,(15717/100000)⟩, ⟨1,2,true,(547017/1000000)⟩, ⟨2,0,false,(19781/40000)⟩, ⟨3,1,false,(58749/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31157/250000),(19781/40000)), ((123877/1000000),(58749/125000)), ((547017/1000000),(108693/125000)), ((424597/1000000),(870049/1000000)), ((510479/1000000),(870049/1000000)), ((156849/250000),(218843/250000)), ((67783/250000),(639977/1000000)), ((1559/12500),(435303/1000000)), ((144551/500000),(690339/1000000)), ((440121/1000000),(781173/1000000)), ((207543/250000),1), ((15717/100000),(273159/500000)), ((123877/1000000),(483447/1000000)), ((806159/1000000),1)]
def cutGroup7 : List Cut := [⟨4,10,true,(207543/250000)⟩, ⟨4,13,true,(806159/1000000)⟩, ⟨5,5,true,(156849/250000)⟩, ⟨6,4,true,(510479/1000000)⟩, ⟨6,12,false,(483447/1000000)⟩, ⟨7,2,false,(108693/125000)⟩, ⟨8,11,false,(273159/500000)⟩, ⟨9,7,true,(1559/12500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31157/250000),(19781/40000)), ((123877/1000000),(58749/125000)), ((547017/1000000),(108693/125000)), ((424597/1000000),(870049/1000000)), ((510479/1000000),(108693/125000)), ((156849/250000),(218843/250000)), ((13559/50000),(319707/500000)), ((1559/12500),(434643/1000000)), ((5783/20000),(68937/100000)), ((27529/62500),(780833/1000000)), ((207543/250000),1), ((15717/100000),(273159/500000)), ((123877/1000000),(483447/1000000)), ((806159/1000000),1)]
def cutGroup8 : List Cut := [⟨10,6,false,(319707/500000)⟩, ⟨11,6,true,(13559/50000)⟩, ⟨12,8,true,(5783/20000)⟩, ⟨13,9,false,(780833/1000000)⟩, ⟨14,7,false,(434643/1000000)⟩, ⟨15,9,true,(27529/62500)⟩, ⟨16,8,false,(68937/100000)⟩, ⟨17,4,false,(108693/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨18,0,true,(1559/12500)⟩, ⟨19,5,false,(10941/12500)⟩, ⟨20,12,true,(123907/1000000)⟩, ⟨21,1,true,(123907/1000000)⟩, ⟨22,3,false,(108693/125000)⟩, ⟨23,3,true,(106153/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,2) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-47991742783/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-34961283439/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((8976554041/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1522724079/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1080845863/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-492891183/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-128792417659/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-139888629/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((80708545799/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((72169624683/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (299966674511/500000000000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨148, false, (22292129169/31250000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨359, false, (745637/1000000)⟩, ⟨135, false, (108693/125000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨125, false, (320199951/390625000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745637/1000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨235, false, (745637/1000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨18, false, (4691/6250)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨35, false, (108693/125000)⟩, ⟨34, false, (102577565167/125000000000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨25, false, (417237783/625000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (12972006509/125000000000)⟩, ⟨145, true, (15956013443/125000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (440494521/976562500)⟩, ⟨345, true, (16307/125000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (22902545407/62500000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (299966674511/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((299966674511/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (48842887309/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((48842887309/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (22292129169/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((22292129169/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (34206780449/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((34206780449/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (745637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((745637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (108693/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((108693/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10261197023/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10261197023/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (109017788811/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((109017788811/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (417259652733/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((417259652733/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (745637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((745637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (320199951/390625000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((320199951/390625000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (109321158681/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((109321158681/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (745637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((745637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (8158014417/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((8158014417/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (745637/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((745637/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (17425184357/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((17425184357/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (4691/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((4691/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (17174299129/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((17174299129/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (67445161549/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((67445161549/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (509878863/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((509878863/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (108693/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((108693/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (102577565167/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((102577565167/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (64858411957/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((64858411957/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (417237783/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((417237783/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (83847616231/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((83847616231/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (12972006509/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-12972006509/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (15956013443/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-15956013443/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (3218975121/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-3218975121/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (440494521/976562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-440494521/976562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (16307/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-16307/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (22902545407/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-22902545407/62500000000))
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
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,8,9⟩
def clause : Clause := [[(-1,[13, 189]), (1,[18, 139]), (-1,[19, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 3 2 1 8 9
def clause : Clause := [[(1,[128, 39]), (-1,[189, 23]), (-1,[289, 13]), (-1,[129, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (-1,[379, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(1,[128, 369]), (-1,[189, 236]), (-1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 8 2 4 7 9
def clause : Clause := [[(-1,[247, 389]), (-1,[479, 238]), (-1,[279, 348]), (1,[249, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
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
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (9,1,0,3,8) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(1,[124, 478]), (-1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(-1,[24, 178]), (1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(-1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 1 0 3 8 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 8) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    signed_clause hs C91.terms (by
      have h := p.upper_area.1
      norm_num [C91.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 83, 79], ⟨356, false, (62193/125000)⟩⟩, ⟨.polynomial 1, [69, 64, 46], ⟨245, true, (18111/62500)⟩⟩, ⟨.polynomial 2, [15, 69, 44], ⟨127, false, (50257/100000)⟩⟩, ⟨.polynomial 3, [91, 58, 89, 62, 12], ⟨29, true, (6777/62500)⟩⟩, ⟨.polynomial 4, [78, 70, 75, 73, 13], ⟨234, true, (6777/62500)⟩⟩, ⟨.polynomial 5, [74, 68, 73, 69, 19], ⟨126, true, (8933/62500)⟩⟩, ⟨.polynomial 6, [74, 66, 71, 69, 20], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [92, 59, 89, 61, 32], ⟨358, true, (123003/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (123003/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (8933/62500)⟩, ⟨234, true, (6777/62500)⟩, ⟨29, true, (6777/62500)⟩, ⟨127, false, (50257/100000)⟩, ⟨245, true, (18111/62500)⟩, ⟨356, false, (62193/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [93, 58, 91, 59, 31], ⟨356, true, (43071/250000)⟩⟩, ⟨.polynomial 9, [93, 1, 91, 60, 33], ⟨138, true, (204719/1000000)⟩⟩, ⟨.polynomial 10, [5, 51, 79, 62, 17], ⟨248, true, (108691/1000000)⟩⟩, ⟨.polynomial 11, [0, 54, 76, 55, 25], ⟨489, true, (27047/250000)⟩⟩, ⟨.polynomial 12, [79, 52, 77, 54, 25], ⟨479, true, (51733/500000)⟩⟩, ⟨.polynomial 13, [97, 43, 90, 3, 32], ⟨139, true, (32269/250000)⟩⟩, ⟨.polynomial 14, [97, 53, 93, 64, 13], ⟨16, true, (1043/10000)⟩⟩, ⟨.polynomial 15, [82, 47, 71, 57, 12], ⟨478, true, (103257/1000000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (103257/1000000)⟩, ⟨16, true, (1043/10000)⟩, ⟨139, true, (32269/250000)⟩, ⟨479, true, (51733/500000)⟩, ⟨489, true, (27047/250000)⟩, ⟨248, true, (108691/1000000)⟩, ⟨138, true, (204719/1000000)⟩, ⟨356, true, (43071/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 4, 71, 68, 19], ⟨248, true, (109047/1000000)⟩⟩, ⟨.polynomial 17, [13, 47, 94, 72, 35], ⟨129, true, (108801/1000000)⟩⟩, ⟨.polynomial 18, [88, 47, 73, 66, 21], ⟨279, true, (132267/1000000)⟩⟩, ⟨.polynomial 19, [84, 56, 1, 62, 29], ⟨149, true, (100129/1000000)⟩⟩, ⟨.polynomial 20, [89, 102, 61, 110, 3, 104, 45], ⟨128, true, (304643/1000000)⟩⟩, ⟨.polynomial 21, [51, 111, 76, 105, 3, 103, 30], ⟨39, true, (299487/1000000)⟩⟩, ⟨.polynomial 22, [91, 97, 63, 109, 5, 7, 31], ⟨46, true, (122061/1000000)⟩⟩, ⟨.polynomial 23, [54, 18, 71, 92, 9, 90, 35], ⟨137, true, (63143/500000)⟩⟩]
def state2 : List Endpoint := [⟨137, true, (63143/500000)⟩, ⟨46, true, (122061/1000000)⟩, ⟨39, true, (299487/1000000)⟩, ⟨128, true, (304643/1000000)⟩, ⟨149, true, (100129/1000000)⟩, ⟨279, true, (132267/1000000)⟩, ⟨129, true, (108801/1000000)⟩, ⟨248, true, (109047/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [53, 19, 71, 91, 72, 7, 36], ⟨378, true, (1749/15625)⟩⟩, ⟨.polynomial 25, [109, 88, 75, 114, 108, 89, 42], ⟨16, true, (115301/1000000)⟩⟩, ⟨.polynomial 26, [24, 76, 89, 79, 94, 77, 42], ⟨456, true, (2237/12500)⟩⟩, ⟨.polynomial 27, [95, 3, 85, 80, 94, 77, 43], ⟨467, true, (30507/250000)⟩⟩, ⟨.polynomial 28, [58, 101, 83, 78, 10, 77, 37], ⟨369, true, (120557/1000000)⟩⟩, ⟨.polynomial 29, [8, 77, 59, 101, 11, 4, 37], ⟨137, true, (13509/100000)⟩⟩, ⟨.polynomial 30, [97, 77, 17, 101, 11, 82, 42], ⟨378, true, (113873/1000000)⟩⟩, ⟨.polynomial 31, [120, 79, 93, 9, 109, 101, 35], ⟨27, true, (2139/20000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (2139/20000)⟩, ⟨378, true, (113873/1000000)⟩, ⟨137, true, (13509/100000)⟩, ⟨369, true, (120557/1000000)⟩, ⟨467, true, (30507/250000)⟩, ⟨456, true, (2237/12500)⟩, ⟨16, true, (115301/1000000)⟩, ⟨378, true, (1749/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨27, true, (2139/20000)⟩, ⟨378, true, (113873/1000000)⟩, ⟨137, true, (13509/100000)⟩, ⟨369, true, (120557/1000000)⟩, ⟨467, true, (30507/250000)⟩, ⟨456, true, (2237/12500)⟩, ⟨16, true, (115301/1000000)⟩, ⟨46, true, (122061/1000000)⟩, ⟨149, true, (100129/1000000)⟩, ⟨129, true, (108801/1000000)⟩, ⟨248, true, (109047/1000000)⟩, ⟨478, true, (103257/1000000)⟩, ⟨139, true, (32269/250000)⟩, ⟨356, true, (43071/250000)⟩, ⟨358, true, (123003/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (8933/62500)⟩, ⟨189, false, (299966674511/500000000000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨148, false, (22292129169/31250000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨135, false, (108693/125000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨125, false, (320199951/390625000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745637/1000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨235, false, (745637/1000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨25, false, (417237783/625000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (15956013443/125000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (440494521/976562500)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 9, 12, 14, 15, 16, 18, 23, 24, 25, 26, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [72, 57, 52, 73, 70, 12, 22], ⟨127, true, (154101/1000000)⟩⟩, ⟨.polynomial 33, [76, 9, 58, 73, 74, 53, 24], ⟨279, true, (67893/500000)⟩⟩, ⟨.polynomial 34, [69, 53, 65, 57, 68, 54, 31], ⟨578, true, (50029/500000)⟩⟩, ⟨.polynomial 35, [77, 48, 59, 19, 65, 61, 34], ⟨168, true, (151639/1000000)⟩⟩, ⟨.polynomial 36, [91, 11, 75], ⟨24, true, (308061/1000000)⟩⟩, ⟨.polynomial 37, [89, 11, 63], ⟨13, true, (301301/1000000)⟩⟩, ⟨.polynomial 38, [82, 74, 19], ⟨235, true, (89571/250000)⟩⟩, ⟨.polynomial 39, [83, 23, 65], ⟨123, true, (10279/31250)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (10279/31250)⟩, ⟨235, true, (89571/250000)⟩, ⟨13, true, (301301/1000000)⟩, ⟨24, true, (308061/1000000)⟩, ⟨168, true, (151639/1000000)⟩, ⟨578, true, (50029/500000)⟩, ⟨279, true, (67893/500000)⟩, ⟨127, true, (154101/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [84, 23, 11], ⟨239, true, (3447/10000)⟩⟩, ⟨.polynomial 41, [80, 77, 14], ⟨245, true, (2281/6250)⟩⟩, ⟨.polynomial 42, [81, 75, 14], ⟨247, true, (77007/250000)⟩⟩, ⟨.polynomial 43, [78, 9, 57], ⟨259, true, (160893/500000)⟩⟩, ⟨.polynomial 44, [28, 76, 8], ⟨128, true, (387567/1000000)⟩⟩, ⟨.polynomial 45, [11, 37, 55], ⟨278, false, (647307/1000000)⟩⟩, ⟨.polynomial 46, [15, 71, 56], ⟨389, true, (299873/1000000)⟩⟩, ⟨.polynomial 47, [67, 26, 59], ⟨148, true, (289257/1000000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (289257/1000000)⟩, ⟨389, true, (299873/1000000)⟩, ⟨278, false, (647307/1000000)⟩, ⟨128, true, (387567/1000000)⟩, ⟨259, true, (160893/500000)⟩, ⟨247, true, (77007/250000)⟩, ⟨245, true, (2281/6250)⟩, ⟨239, true, (3447/10000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [79, 55], ⟨78, true, (13749/100000)⟩⟩, ⟨.polynomial 49, [10, 47], ⟨234, true, (58313/500000)⟩⟩, ⟨.polynomial 50, [2, 35], ⟨489, true, (119623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [60, 90, 26, 106, 59, 55], ⟨56, false, (36891/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 91, 27, 107, 103, 94, 80], ⟨368, true, (118787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 88, 101, 21, 106, 14], ⟨357, true, (4581/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 86, 99, 109, 104, 94, 6], ⟨146, true, (355221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 87, 100, 110, 104, 12, 34], ⟨467, true, (133379/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (133379/1000000)⟩, ⟨146, true, (355221/1000000)⟩, ⟨357, true, (4581/31250)⟩, ⟨368, true, (118787/1000000)⟩, ⟨56, false, (36891/62500)⟩, ⟨489, true, (119623/1000000)⟩, ⟨234, true, (58313/500000)⟩, ⟨78, true, (13749/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 72, 102, 104, 107, 38, 3], ⟨378, true, (72347/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [60, 22, 8, 105, 104, 74, 68], ⟨179, true, (14143/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [58, 84, 42, 102, 89, 1, 70], ⟨678, true, (5233/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 85, 43, 103, 25, 84, 1], ⟨679, true, (101967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [60, 86, 44, 104, 90, 13, 71], ⟨689, true, (342707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 32, 44, 105, 117, 23, 108], ⟨16, true, (32409/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [60, 35, 98, 101, 99, 18], ⟨269, true, (13691/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [61, 36, 99, 102, 60, 86], ⟨146, false, (155403/250000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (155403/250000)⟩, ⟨269, true, (13691/100000)⟩, ⟨16, true, (32409/250000)⟩, ⟨689, true, (342707/1000000)⟩, ⟨679, true, (101967/1000000)⟩, ⟨678, true, (5233/40000)⟩, ⟨179, true, (14143/125000)⟩, ⟨378, true, (72347/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [62, 37, 100, 103, 60, 85], ⟨469, false, (125479/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [62, 85, 32, 22, 15, 94], ⟨347, true, (171269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 86, 33, 23, 103, 42], ⟨479, true, (13633/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 0, 33, 24, 109, 95, 20], ⟨378, true, (33147/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 1,9, true⟩, [22, 9, 100, 101, 45, 10, 79], ⟨169, true, (133877/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 8, 6, 101, 27, 91, 90], ⟨456, true, (24923/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [62, 80, 36, 101, 28, 92, 91], ⟨457, true, (121869/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 4, 96, 5, 33, 121, 118], ⟨17, true, (70873/500000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (70873/500000)⟩, ⟨457, true, (121869/1000000)⟩, ⟨456, true, (24923/125000)⟩, ⟨169, true, (133877/1000000)⟩, ⟨378, true, (33147/200000)⟩, ⟨479, true, (13633/125000)⟩, ⟨347, true, (171269/1000000)⟩, ⟨469, false, (125479/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (70873/500000)⟩, ⟨457, true, (121869/1000000)⟩, ⟨456, true, (24923/125000)⟩, ⟨169, true, (133877/1000000)⟩, ⟨378, true, (33147/200000)⟩, ⟨479, true, (13633/125000)⟩, ⟨347, true, (171269/1000000)⟩, ⟨469, false, (125479/200000)⟩, ⟨146, false, (155403/250000)⟩, ⟨269, true, (13691/100000)⟩, ⟨16, true, (32409/250000)⟩, ⟨679, true, (101967/1000000)⟩, ⟨678, true, (5233/40000)⟩, ⟨179, true, (14143/125000)⟩, ⟨467, true, (133379/1000000)⟩, ⟨146, true, (355221/1000000)⟩, ⟨357, true, (4581/31250)⟩, ⟨368, true, (118787/1000000)⟩, ⟨489, true, (119623/1000000)⟩, ⟨148, true, (289257/1000000)⟩, ⟨128, true, (387567/1000000)⟩, ⟨239, true, (3447/10000)⟩, ⟨123, true, (10279/31250)⟩, ⟨24, true, (308061/1000000)⟩, ⟨578, true, (50029/500000)⟩, ⟨137, true, (13509/100000)⟩, ⟨369, true, (120557/1000000)⟩, ⟨149, true, (100129/1000000)⟩, ⟨129, true, (108801/1000000)⟩, ⟨248, true, (109047/1000000)⟩, ⟨356, true, (43071/250000)⟩, ⟨126, true, (8933/62500)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨148, false, (22292129169/31250000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨135, false, (108693/125000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨125, false, (320199951/390625000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745637/1000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨235, false, (745637/1000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨25, false, (417237783/625000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 21, 24, 27, 31, 32, 35, 37, 42, 43, 48, 49, 50, 53, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 92, 93, 94, 97, 98, 99, 100, 102, 104, 105, 107, 108, 111, 112, 114, 116, 117, 119, 120, 121, 124, 126, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 5, 65, 6, 66, 15, 3], ⟨167, true, (26247/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 62, 26, 17, 69, 65, 20], ⟨478, true, (25217/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [36, 57, 67, 6, 23, 71], ⟨279, true, (70599/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 2, 17, 65, 66, 63, 61], ⟨579, true, (120827/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [37, 61, 2, 66, 27, 89, 87], ⟨27, true, (72643/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [12, 16, 10, 19, 80, 36, 33], ⟨127, true, (104921/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [38, 63, 30, 67, 36, 72, 23], ⟨367, true, (105503/1000000)⟩⟩, ⟨.polynomial 51, [63, 41], ⟨139, true, (87901/500000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (87901/500000)⟩, ⟨367, true, (105503/1000000)⟩, ⟨127, true, (104921/500000)⟩, ⟨27, true, (72643/500000)⟩, ⟨579, true, (120827/1000000)⟩, ⟨279, true, (70599/500000)⟩, ⟨478, true, (25217/200000)⟩, ⟨167, true, (26247/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [1, 67], ⟨35, true, (705353/1000000)⟩⟩, ⟨.polynomial 53, [80, 8], ⟨124, true, (146217/200000)⟩⟩, ⟨.polynomial 54, [81, 21], ⟨249, true, (701817/1000000)⟩⟩, ⟨.polynomial 55, [82, 22], ⟨289, true, (701817/1000000)⟩⟩, ⟨.polynomial 56, [7, 92, 84], ⟨25, true, (165643/500000)⟩⟩, ⟨.polynomial 57, [95, 23, 79], ⟨13, true, (78909/250000)⟩⟩, ⟨.polynomial 58, [96, 92, 31], ⟨38, true, (304787/1000000)⟩⟩, ⟨.polynomial 59, [96, 15, 77], ⟨14, true, (163873/500000)⟩⟩]
def state10 : List Endpoint := [⟨14, true, (163873/500000)⟩, ⟨38, true, (304787/1000000)⟩, ⟨13, true, (78909/250000)⟩, ⟨25, true, (165643/500000)⟩, ⟨289, true, (701817/1000000)⟩, ⟨249, true, (701817/1000000)⟩, ⟨124, true, (146217/200000)⟩, ⟨35, true, (705353/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [93, 87, 9], ⟨237, true, (291503/1000000)⟩⟩, ⟨.polynomial 61, [94, 26, 43], ⟨239, true, (350467/1000000)⟩⟩, ⟨.polynomial 1, [92, 91, 20], ⟨245, true, (48173/125000)⟩⟩, ⟨.polynomial 2, [62, 13, 81], ⟨247, false, (35733/62500)⟩⟩, ⟨.polynomial 62, [94, 91, 34], ⟨247, true, (319379/1000000)⟩⟩, ⟨.polynomial 63, [93, 15, 82], ⟨125, true, (197921/500000)⟩⟩, ⟨.polynomial 64, [94, 19, 18], ⟨259, true, (14201/40000)⟩⟩, ⟨.polynomial 65, [94, 93, 35], ⟨278, true, (12673/40000)⟩⟩]
def state11 : List Endpoint := [⟨278, true, (12673/40000)⟩, ⟨259, true, (14201/40000)⟩, ⟨125, true, (197921/500000)⟩, ⟨247, true, (319379/1000000)⟩, ⟨247, false, (35733/62500)⟩, ⟨245, true, (48173/125000)⟩, ⟨239, true, (350467/1000000)⟩, ⟨237, true, (291503/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [28, 89, 79], ⟨389, true, (70347/200000)⟩⟩, ⟨.polynomial 67, [87, 23, 82], ⟨148, true, (62417/200000)⟩⟩, ⟨.polynomial 68, [85, 22, 37], ⟨569, true, (157897/500000)⟩⟩, ⟨.polynomial 69, [84, 40, 82], ⟨189, true, (37393/125000)⟩⟩, ⟨.polynomial 3, [113, 16, 111, 56, 67], ⟨29, true, (57293/500000)⟩⟩, ⟨.polynomial 4, [51, 58, 105, 19, 68], ⟨234, true, (62227/500000)⟩⟩, ⟨.polynomial 6, [104, 7, 19, 103, 74], ⟨269, true, (142443/1000000)⟩⟩, ⟨.polynomial 70, [21, 102, 105, 25, 11], ⟨126, true, (30611/200000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (30611/200000)⟩, ⟨269, true, (142443/1000000)⟩, ⟨234, true, (62227/500000)⟩, ⟨29, true, (57293/500000)⟩, ⟨189, true, (37393/125000)⟩, ⟨569, true, (157897/500000)⟩, ⟨148, true, (62417/200000)⟩, ⟨389, true, (70347/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [23, 98, 114, 99, 83], ⟨356, true, (173901/1000000)⟩⟩, ⟨.polynomial 10, [3, 7, 23, 101, 70], ⟨248, true, (30623/250000)⟩⟩, ⟨.polynomial 71, [13, 8, 0, 96, 77], ⟨478, true, (63497/500000)⟩⟩, ⟨.polynomial 12, [14, 62, 24, 97, 78], ⟨479, true, (22239/200000)⟩⟩, ⟨.polynomial 17, [7, 8, 115, 24, 84], ⟨129, true, (7141/62500)⟩⟩, ⟨.polynomial 19, [26, 97, 0, 100, 77], ⟨149, true, (20357/200000)⟩⟩, ⟨.polynomial 22, [28, 116, 12, 122, 4, 48, 77], ⟨46, true, (1691/12500)⟩⟩, ⟨.polynomial 25, [25, 112, 105, 26, 121, 17, 86], ⟨16, true, (130059/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (130059/1000000)⟩, ⟨46, true, (1691/12500)⟩, ⟨149, true, (20357/200000)⟩, ⟨129, true, (7141/62500)⟩, ⟨479, true, (22239/200000)⟩, ⟨478, true, (63497/500000)⟩, ⟨248, true, (30623/250000)⟩, ⟨356, true, (173901/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨16, true, (130059/1000000)⟩, ⟨46, true, (1691/12500)⟩, ⟨149, true, (20357/200000)⟩, ⟨129, true, (7141/62500)⟩, ⟨479, true, (22239/200000)⟩, ⟨478, true, (63497/500000)⟩, ⟨248, true, (30623/250000)⟩, ⟨356, true, (173901/1000000)⟩, ⟨126, true, (30611/200000)⟩, ⟨269, true, (142443/1000000)⟩, ⟨189, true, (37393/125000)⟩, ⟨569, true, (157897/500000)⟩, ⟨148, true, (62417/200000)⟩, ⟨389, true, (70347/200000)⟩, ⟨278, true, (12673/40000)⟩, ⟨259, true, (14201/40000)⟩, ⟨247, true, (319379/1000000)⟩, ⟨247, false, (35733/62500)⟩, ⟨245, true, (48173/125000)⟩, ⟨239, true, (350467/1000000)⟩, ⟨237, true, (291503/1000000)⟩, ⟨14, true, (163873/500000)⟩, ⟨38, true, (304787/1000000)⟩, ⟨289, true, (701817/1000000)⟩, ⟨249, true, (701817/1000000)⟩, ⟨124, true, (146217/200000)⟩, ⟨35, true, (705353/1000000)⟩, ⟨139, true, (87901/500000)⟩, ⟨127, true, (104921/500000)⟩, ⟨27, true, (72643/500000)⟩, ⟨579, true, (120827/1000000)⟩, ⟨17, true, (70873/500000)⟩, ⟨457, true, (121869/1000000)⟩, ⟨456, true, (24923/125000)⟩, ⟨169, true, (133877/1000000)⟩, ⟨378, true, (33147/200000)⟩, ⟨469, false, (125479/200000)⟩, ⟨146, false, (155403/250000)⟩, ⟨679, true, (101967/1000000)⟩, ⟨179, true, (14143/125000)⟩, ⟨467, true, (133379/1000000)⟩, ⟨368, true, (118787/1000000)⟩, ⟨489, true, (119623/1000000)⟩, ⟨128, true, (387567/1000000)⟩, ⟨24, true, (308061/1000000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨135, false, (108693/125000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨125, false, (320199951/390625000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (745637/1000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨25, false, (417237783/625000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 35, 36, 40, 41, 42, 43, 44, 47, 48, 51, 53, 54, 57, 58, 60, 63, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [25, 41, 12, 83, 6, 74, 51], ⟨346, true, (152493/1000000)⟩⟩, ⟨.polynomial 28, [11, 84, 24, 75, 4, 42, 52], ⟨369, true, (127811/1000000)⟩⟩, ⟨.polynomial 29, [45, 75, 12, 22, 5, 37, 52], ⟨137, true, (16229/100000)⟩⟩, ⟨.polynomial 73, [81, 5, 41, 28, 12, 73, 40], ⟨279, true, (156463/1000000)⟩⟩, ⟨.polynomial 74, [86, 8, 17, 20, 23, 9, 54], ⟨347, true, (19083/100000)⟩⟩, ⟨.polynomial 75, [11, 35, 47, 84, 28, 37, 59], ⟨578, true, (63609/500000)⟩⟩, ⟨.polynomial 35, [88, 40, 19, 14, 29, 80, 63], ⟨168, true, (11027/62500)⟩⟩, ⟨.polynomial 76, [25, 46, 78, 35, 22, 77, 61], ⟨157, true, (109733/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (109733/1000000)⟩, ⟨168, true, (11027/62500)⟩, ⟨578, true, (63609/500000)⟩, ⟨347, true, (19083/100000)⟩, ⟨279, true, (156463/1000000)⟩, ⟨137, true, (16229/100000)⟩, ⟨369, true, (127811/1000000)⟩, ⟨346, true, (152493/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [52, 75, 29, 22, 98, 13, 63], ⟨78, true, (164993/1000000)⟩⟩, ⟨.polynomial 36, [98, 10, 90], ⟨24, true, (1004/3125)⟩⟩, ⟨.polynomial 78, [98, 11, 9], ⟨34, true, (380773/1000000)⟩⟩, ⟨.polynomial 37, [99, 11, 85], ⟨13, true, (316059/1000000)⟩⟩, ⟨.polynomial 38, [95, 92, 19], ⟨235, true, (359901/1000000)⟩⟩, ⟨.polynomial 39, [96, 21, 87], ⟨123, true, (67811/200000)⟩⟩, ⟨.polynomial 79, [69, 30, 84], ⟨127, false, (462191/1000000)⟩⟩, ⟨.polynomial 80, [94, 43, 7], ⟨125, true, (16503/40000)⟩⟩]
def state15 : List Endpoint := [⟨125, true, (16503/40000)⟩, ⟨127, false, (462191/1000000)⟩, ⟨123, true, (67811/200000)⟩, ⟨235, true, (359901/1000000)⟩, ⟨13, true, (316059/1000000)⟩, ⟨34, true, (380773/1000000)⟩, ⟨24, true, (1004/3125)⟩, ⟨78, true, (164993/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [95, 12, 46], ⟨259, true, (37029/100000)⟩⟩, ⟨.polynomial 47, [87, 22, 84], ⟨148, true, (156497/500000)⟩⟩, ⟨.polynomial 81, [58, 22, 56], ⟨469, true, (346541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 100, 20, 108, 41, 101, 95], ⟨368, true, (122363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 99, 106, 49, 46, 7], ⟨357, true, (148399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 98, 105, 110, 42, 46, 3], ⟨146, true, (15623/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 99, 106, 111, 109, 38, 27], ⟨467, true, (34917/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [84, 3, 107, 111, 108, 50, 33], ⟨169, true, (142803/1000000)⟩⟩]
def state16 : List Endpoint := [⟨169, true, (142803/1000000)⟩, ⟨467, true, (34917/250000)⟩, ⟨146, true, (15623/40000)⟩, ⟨357, true, (148399/1000000)⟩, ⟨368, true, (122363/1000000)⟩, ⟨469, true, (346541/1000000)⟩, ⟨148, true, (156497/500000)⟩, ⟨259, true, (37029/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [84, 18, 15, 110, 109, 93, 34], ⟨179, true, (4613/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [83, 99, 33, 108, 39, 60, 92], ⟨678, true, (2218/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [84, 100, 34, 109, 22, 99, 1], ⟨679, true, (13153/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [85, 101, 35, 110, 50, 40, 37], ⟨689, true, (368857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [84, 61, 108, 109, 53, 12], ⟨126, true, (30829/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [85, 62, 109, 110, 53, 12], ⟨269, true, (144501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [85, 100, 58, 46, 16, 79], ⟨137, false, (212427/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [86, 101, 59, 47, 55, 33], ⟨479, true, (559/5000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (559/5000)⟩, ⟨137, false, (212427/500000)⟩, ⟨269, true, (144501/1000000)⟩, ⟨126, true, (30829/200000)⟩, ⟨689, true, (368857/1000000)⟩, ⟨679, true, (13153/125000)⟩, ⟨678, true, (2218/15625)⟩, ⟨179, true, (4613/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨479, true, (559/5000)⟩, ⟨137, false, (212427/500000)⟩, ⟨269, true, (144501/1000000)⟩, ⟨126, true, (30829/200000)⟩, ⟨689, true, (368857/1000000)⟩, ⟨679, true, (13153/125000)⟩, ⟨678, true, (2218/15625)⟩, ⟨179, true, (4613/40000)⟩, ⟨169, true, (142803/1000000)⟩, ⟨467, true, (34917/250000)⟩, ⟨146, true, (15623/40000)⟩, ⟨357, true, (148399/1000000)⟩, ⟨368, true, (122363/1000000)⟩, ⟨469, true, (346541/1000000)⟩, ⟨148, true, (156497/500000)⟩, ⟨127, false, (462191/1000000)⟩, ⟨13, true, (316059/1000000)⟩, ⟨34, true, (380773/1000000)⟩, ⟨24, true, (1004/3125)⟩, ⟨157, true, (109733/1000000)⟩, ⟨168, true, (11027/62500)⟩, ⟨578, true, (63609/500000)⟩, ⟨347, true, (19083/100000)⟩, ⟨279, true, (156463/1000000)⟩, ⟨137, true, (16229/100000)⟩, ⟨369, true, (127811/1000000)⟩, ⟨149, true, (20357/200000)⟩, ⟨129, true, (7141/62500)⟩, ⟨248, true, (30623/250000)⟩, ⟨356, true, (173901/1000000)⟩, ⟨189, true, (37393/125000)⟩, ⟨569, true, (157897/500000)⟩, ⟨389, true, (70347/200000)⟩, ⟨247, true, (319379/1000000)⟩, ⟨247, false, (35733/62500)⟩, ⟨245, true, (48173/125000)⟩, ⟨14, true, (163873/500000)⟩, ⟨289, true, (701817/1000000)⟩, ⟨124, true, (146217/200000)⟩, ⟨17, true, (70873/500000)⟩, ⟨469, false, (125479/200000)⟩, ⟨146, false, (155403/250000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨135, false, (108693/125000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨125, false, (320199951/390625000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 34, 35, 38, 39, 42, 43, 45, 48, 49, 50, 53, 55, 57, 63, 68, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [34, 9, 72, 75, 84, 36, 39], ⟨16, true, (69557/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [52, 14, 3, 76, 29, 38], ⟨268, true, (94703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 2, 25, 35, 78, 73, 34], ⟨378, true, (187321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [50, 7, 5, 1, 38, 70, 69], ⟨456, true, (2161/10000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [49, 4, 72, 26, 20, 40, 83], ⟨17, true, (149973/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 5, 73, 27, 74, 15, 13], ⟨167, true, (13829/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 25, 30, 17, 77, 73, 20], ⟨478, true, (8159/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [48, 1, 16, 72, 73, 71, 38], ⟨579, true, (31583/250000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (31583/250000)⟩, ⟨478, true, (8159/62500)⟩, ⟨167, true, (13829/100000)⟩, ⟨17, true, (149973/1000000)⟩, ⟨456, true, (2161/10000)⟩, ⟨378, true, (187321/1000000)⟩, ⟨268, true, (94703/1000000)⟩, ⟨16, true, (69557/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 13, 8, 17, 46, 11, 35], ⟨127, true, (14051/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 71, 30, 28, 38, 78, 21], ⟨367, true, (427/4000)⟩⟩, ⟨.polynomial 51, [40, 53], ⟨139, true, (37699/200000)⟩⟩, ⟨.polynomial 52, [1, 74], ⟨35, true, (3533/5000)⟩⟩, ⟨.polynomial 53, [84, 6], ⟨124, true, (36907/50000)⟩⟩, ⟨.polynomial 54, [85, 18], ⟨249, true, (352537/500000)⟩⟩, ⟨.polynomial 55, [86, 19], ⟨289, true, (352537/500000)⟩⟩, ⟨.polynomial 82, [98, 93, 13], ⟨28, true, (280703/1000000)⟩⟩]
def state19 : List Endpoint := [⟨28, true, (280703/1000000)⟩, ⟨289, true, (352537/500000)⟩, ⟨249, true, (352537/500000)⟩, ⟨124, true, (36907/50000)⟩, ⟨35, true, (3533/5000)⟩, ⟨139, true, (37699/200000)⟩, ⟨367, true, (427/4000)⟩, ⟨127, true, (14051/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [98, 15, 85], ⟨13, true, (162557/500000)⟩⟩, ⟨.polynomial 58, [99, 95, 29], ⟨38, true, (308363/1000000)⟩⟩, ⟨.polynomial 59, [99, 13, 83], ⟨14, true, (335973/1000000)⟩⟩, ⟨.polynomial 83, [96, 22, 88], ⟨123, true, (68029/200000)⟩⟩, ⟨.polynomial 60, [97, 92, 10], ⟨237, true, (1171/4000)⟩⟩, ⟨.polynomial 61, [98, 23, 46], ⟨239, true, (5708/15625)⟩⟩, ⟨.polynomial 1, [97, 96, 18], ⟨245, true, (4021/10000)⟩⟩, ⟨.polynomial 2, [75, 14, 88], ⟨247, false, (278377/500000)⟩⟩]
def state20 : List Endpoint := [⟨247, false, (278377/500000)⟩, ⟨245, true, (4021/10000)⟩, ⟨239, true, (5708/15625)⟩, ⟨237, true, (1171/4000)⟩, ⟨123, true, (68029/200000)⟩, ⟨14, true, (335973/1000000)⟩, ⟨38, true, (308363/1000000)⟩, ⟨13, true, (162557/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [99, 96, 33], ⟨247, true, (81417/250000)⟩⟩, ⟨.polynomial 64, [98, 48, 17], ⟨259, true, (75159/200000)⟩⟩, ⟨.polynomial 84, [29, 24, 46], ⟨128, true, (1329/3125)⟩⟩, ⟨.polynomial 65, [99, 25, 33], ⟨278, true, (65931/200000)⟩⟩, ⟨.polynomial 66, [25, 96, 89], ⟨389, true, (373321/1000000)⟩⟩, ⟨.polynomial 67, [94, 22, 91], ⟨148, true, (4946/15625)⟩⟩, ⟨.polynomial 68, [93, 22, 35], ⟨569, true, (81139/250000)⟩⟩, ⟨.polynomial 69, [93, 38, 92], ⟨189, true, (12053/40000)⟩⟩]
def state21 : List Endpoint := [⟨189, true, (12053/40000)⟩, ⟨569, true, (81139/250000)⟩, ⟨148, true, (4946/15625)⟩, ⟨389, true, (373321/1000000)⟩, ⟨278, true, (65931/200000)⟩, ⟨128, true, (1329/3125)⟩, ⟨259, true, (75159/200000)⟩, ⟨247, true, (81417/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨189, true, (12053/40000)⟩, ⟨569, true, (81139/250000)⟩, ⟨148, true, (4946/15625)⟩, ⟨389, true, (373321/1000000)⟩, ⟨278, true, (65931/200000)⟩, ⟨128, true, (1329/3125)⟩, ⟨259, true, (75159/200000)⟩, ⟨247, true, (81417/250000)⟩, ⟨247, false, (278377/500000)⟩, ⟨245, true, (4021/10000)⟩, ⟨239, true, (5708/15625)⟩, ⟨237, true, (1171/4000)⟩, ⟨123, true, (68029/200000)⟩, ⟨14, true, (335973/1000000)⟩, ⟨38, true, (308363/1000000)⟩, ⟨13, true, (162557/500000)⟩, ⟨28, true, (280703/1000000)⟩, ⟨289, true, (352537/500000)⟩, ⟨249, true, (352537/500000)⟩, ⟨124, true, (36907/50000)⟩, ⟨35, true, (3533/5000)⟩, ⟨139, true, (37699/200000)⟩, ⟨127, true, (14051/62500)⟩, ⟨579, true, (31583/250000)⟩, ⟨17, true, (149973/1000000)⟩, ⟨456, true, (2161/10000)⟩, ⟨378, true, (187321/1000000)⟩, ⟨16, true, (69557/500000)⟩, ⟨137, false, (212427/500000)⟩, ⟨679, true, (13153/125000)⟩, ⟨678, true, (2218/15625)⟩, ⟨179, true, (4613/40000)⟩, ⟨467, true, (34917/250000)⟩, ⟨368, true, (122363/1000000)⟩, ⟨127, false, (462191/1000000)⟩, ⟨34, true, (380773/1000000)⟩, ⟨24, true, (1004/3125)⟩, ⟨149, true, (20357/200000)⟩, ⟨129, true, (7141/62500)⟩, ⟨248, true, (30623/250000)⟩, ⟨469, false, (125479/200000)⟩, ⟨146, false, (155403/250000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨125, false, (320199951/390625000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 29, 31, 33, 37, 38, 39, 41, 44, 47, 49, 50, 58, 59, 60, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 3, [83, 17, 16, 38, 47], ⟨29, true, (58503/500000)⟩⟩, ⟨.polynomial 4, [13, 40, 76, 20, 48], ⟨234, true, (66093/500000)⟩⟩, ⟨.polynomial 6, [76, 8, 20, 75, 54], ⟨269, true, (72841/500000)⟩⟩, ⟨.polynomial 70, [22, 74, 77, 25, 11], ⟨126, true, (160851/1000000)⟩⟩, ⟨.polynomial 85, [78, 21, 43, 1, 54], ⟨268, true, (47607/500000)⟩⟩, ⟨.polynomial 8, [25, 73, 86, 74, 62], ⟨356, true, (174079/1000000)⟩⟩, ⟨.polynomial 10, [4, 8, 25, 76, 51], ⟨248, true, (126687/1000000)⟩⟩, ⟨.polynomial 12, [14, 44, 25, 71, 58], ⟨479, true, (56439/500000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (56439/500000)⟩, ⟨248, true, (126687/1000000)⟩, ⟨356, true, (174079/1000000)⟩, ⟨268, true, (47607/500000)⟩, ⟨126, true, (160851/1000000)⟩, ⟨269, true, (72841/500000)⟩, ⟨234, true, (66093/500000)⟩, ⟨29, true, (58503/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 15, [15, 69, 12, 72, 42], ⟨478, true, (131861/1000000)⟩⟩, ⟨.polynomial 17, [8, 9, 87, 26, 63], ⟨129, true, (115727/1000000)⟩⟩, ⟨.polynomial 19, [28, 73, 0, 75, 58], ⟨149, true, (51187/500000)⟩⟩, ⟨.polynomial 22, [30, 88, 13, 93, 4, 38, 58], ⟨46, true, (69327/500000)⟩⟩, ⟨.polynomial 28, [12, 88, 29, 80, 2, 45, 59], ⟨369, true, (129123/1000000)⟩⟩, ⟨.polynomial 29, [18, 80, 13, 24, 3, 39, 59], ⟨137, true, (170577/1000000)⟩⟩, ⟨.polynomial 73, [85, 3, 43, 33, 11, 78, 55], ⟨279, true, (162061/1000000)⟩⟩, ⟨.polynomial 74, [90, 7, 18, 22, 25, 6, 61], ⟨347, true, (205739/1000000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (205739/1000000)⟩, ⟨279, true, (162061/1000000)⟩, ⟨137, true, (170577/1000000)⟩, ⟨369, true, (129123/1000000)⟩, ⟨46, true, (69327/500000)⟩, ⟨149, true, (51187/500000)⟩, ⟨129, true, (115727/1000000)⟩, ⟨478, true, (131861/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 86, [51, 77, 86, 40, 30, 80, 44], ⟨48, true, (183679/1000000)⟩⟩, ⟨.polynomial 76, [26, 48, 82, 39, 23, 81, 67], ⟨157, true, (116687/1000000)⟩⟩, ⟨.polynomial 77, [54, 79, 31, 22, 101, 9, 69], ⟨78, true, (6993/40000)⟩⟩, ⟨.polynomial 87, [28, 79, 84, 23, 25, 10, 69], ⟨578, true, (134239/1000000)⟩⟩, ⟨.polynomial 36, [102, 8, 94], ⟨24, true, (162327/500000)⟩⟩, ⟨.polynomial 39, [97, 17, 89], ⟨123, true, (346851/1000000)⟩⟩, ⟨.polynomial 88, [73, 96, 18], ⟨146, false, (620719/1000000)⟩⟩, ⟨.polynomial 79, [74, 30, 87], ⟨127, false, (227951/500000)⟩⟩]
def state24 : List Endpoint := [⟨127, false, (227951/500000)⟩, ⟨146, false, (620719/1000000)⟩, ⟨123, true, (346851/1000000)⟩, ⟨24, true, (162327/500000)⟩, ⟨578, true, (134239/1000000)⟩, ⟨78, true, (6993/40000)⟩, ⟨157, true, (116687/1000000)⟩, ⟨48, true, (183679/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [96, 9, 47], ⟨259, true, (381393/1000000)⟩⟩, ⟨.polynomial 89, [96, 20, 55], ⟨278, true, (165083/500000)⟩⟩, ⟨.polynomial 90, [10, 12, 90], ⟨134, true, (117329/250000)⟩⟩, ⟨.polynomial 47, [91, 18, 88], ⟨148, true, (317861/1000000)⟩⟩, ⟨.polynomial 81, [60, 20, 57], ⟨469, true, (35777/100000)⟩⟩, ⟨.polynomial 91, [2], ⟨145, false, (132671/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 104, 18, 112, 44, 105, 100], ⟨368, true, (61429/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 26, 108, 113, 44, 50, 3], ⟨146, true, (396513/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (396513/1000000)⟩, ⟨368, true, (61429/500000)⟩, ⟨145, false, (132671/250000)⟩, ⟨469, true, (35777/100000)⟩, ⟨148, true, (317861/1000000)⟩, ⟨134, true, (117329/250000)⟩, ⟨278, true, (165083/500000)⟩, ⟨259, true, (381393/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 27, 109, 114, 112, 39, 23], ⟨467, true, (141667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [90, 101, 60, 114, 16, 103, 5], ⟨468, true, (137963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [90, 3, 111, 115, 112, 55, 34], ⟨169, true, (145367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [90, 15, 16, 114, 113, 98, 35], ⟨179, true, (115561/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [89, 104, 32, 112, 10, 62, 97], ⟨678, true, (75021/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [90, 105, 33, 113, 22, 104, 1], ⟨679, true, (21211/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [91, 106, 34, 114, 55, 41, 38], ⟨689, true, (188301/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [91, 64, 112, 113, 57, 14], ⟨269, true, (36609/250000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (36609/250000)⟩, ⟨689, true, (188301/500000)⟩, ⟨679, true, (21211/200000)⟩, ⟨678, true, (75021/500000)⟩, ⟨179, true, (115561/1000000)⟩, ⟨169, true, (145367/1000000)⟩, ⟨468, true, (137963/1000000)⟩, ⟨467, true, (141667/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨269, true, (36609/250000)⟩, ⟨689, true, (188301/500000)⟩, ⟨679, true, (21211/200000)⟩, ⟨678, true, (75021/500000)⟩, ⟨179, true, (115561/1000000)⟩, ⟨169, true, (145367/1000000)⟩, ⟨468, true, (137963/1000000)⟩, ⟨467, true, (141667/1000000)⟩, ⟨146, true, (396513/1000000)⟩, ⟨368, true, (61429/500000)⟩, ⟨145, false, (132671/250000)⟩, ⟨469, true, (35777/100000)⟩, ⟨148, true, (317861/1000000)⟩, ⟨127, false, (227951/500000)⟩, ⟨146, false, (620719/1000000)⟩, ⟨123, true, (346851/1000000)⟩, ⟨24, true, (162327/500000)⟩, ⟨578, true, (134239/1000000)⟩, ⟨157, true, (116687/1000000)⟩, ⟨347, true, (205739/1000000)⟩, ⟨279, true, (162061/1000000)⟩, ⟨369, true, (129123/1000000)⟩, ⟨149, true, (51187/500000)⟩, ⟨129, true, (115727/1000000)⟩, ⟨248, true, (126687/1000000)⟩, ⟨356, true, (174079/1000000)⟩, ⟨126, true, (160851/1000000)⟩, ⟨189, true, (12053/40000)⟩, ⟨569, true, (81139/250000)⟩, ⟨389, true, (373321/1000000)⟩, ⟨247, true, (81417/250000)⟩, ⟨247, false, (278377/500000)⟩, ⟨245, true, (4021/10000)⟩, ⟨14, true, (335973/1000000)⟩, ⟨13, true, (162557/500000)⟩, ⟨289, true, (352537/500000)⟩, ⟨249, true, (352537/500000)⟩, ⟨124, true, (36907/50000)⟩, ⟨127, true, (14051/62500)⟩, ⟨17, true, (149973/1000000)⟩, ⟨456, true, (2161/10000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨125, false, (320199951/390625000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 24, 25, 27, 29, 30, 33, 34, 36, 40, 41, 43, 47, 48, 49, 53, 55, 57, 58, 59, 62, 64, 65, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [52, 40, 73, 74, 49, 10], ⟨156, false, (335137/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 65, 39, 31, 37, 23], ⟨479, true, (113097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [33, 9, 73, 76, 85, 35, 41], ⟨16, true, (71551/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [53, 14, 3, 77, 27, 38], ⟨268, true, (96021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 2, 24, 34, 79, 74, 33], ⟨378, true, (197203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [51, 6, 5, 1, 37, 71, 70], ⟨456, true, (225871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [50, 4, 73, 25, 40, 39, 84], ⟨17, true, (30501/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 5, 74, 26, 75, 15, 12], ⟨167, true, (140509/1000000)⟩⟩]
def state27 : List Endpoint := [⟨167, true, (140509/1000000)⟩, ⟨17, true, (30501/200000)⟩, ⟨456, true, (225871/1000000)⟩, ⟨378, true, (197203/1000000)⟩, ⟨268, true, (96021/1000000)⟩, ⟨16, true, (71551/500000)⟩, ⟨479, true, (113097/1000000)⟩, ⟨156, false, (335137/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 0, 15, 72, 73, 71, 36], ⟨579, true, (127693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [50, 11, 7, 16, 46, 35, 32], ⟨127, true, (114537/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 2, 72, 28, 76, 22, 16], ⟨478, true, (66013/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 72, 28, 29, 36, 79, 20], ⟨367, true, (53553/500000)⟩⟩, ⟨.polynomial 51, [39, 55], ⟨139, true, (18987/100000)⟩⟩, ⟨.polynomial 52, [1, 75], ⟨35, true, (176739/250000)⟩⟩, ⟨.polynomial 53, [85, 6], ⟨124, true, (740359/1000000)⟩⟩, ⟨.polynomial 54, [86, 17], ⟨249, true, (141181/200000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (141181/200000)⟩, ⟨124, true, (740359/1000000)⟩, ⟨35, true, (176739/250000)⟩, ⟨139, true, (18987/100000)⟩, ⟨367, true, (53553/500000)⟩, ⟨478, true, (66013/500000)⟩, ⟨127, true, (114537/500000)⟩, ⟨579, true, (127693/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨249, true, (141181/200000)⟩, ⟨124, true, (740359/1000000)⟩, ⟨35, true, (176739/250000)⟩, ⟨139, true, (18987/100000)⟩, ⟨478, true, (66013/500000)⟩, ⟨127, true, (114537/500000)⟩, ⟨579, true, (127693/1000000)⟩, ⟨17, true, (30501/200000)⟩, ⟨456, true, (225871/1000000)⟩, ⟨378, true, (197203/1000000)⟩, ⟨268, true, (96021/1000000)⟩, ⟨16, true, (71551/500000)⟩, ⟨269, true, (36609/250000)⟩, ⟨679, true, (21211/200000)⟩, ⟨678, true, (75021/500000)⟩, ⟨179, true, (115561/1000000)⟩, ⟨467, true, (141667/1000000)⟩, ⟨368, true, (61429/500000)⟩, ⟨127, false, (227951/500000)⟩, ⟨146, false, (620719/1000000)⟩, ⟨123, true, (346851/1000000)⟩, ⟨24, true, (162327/500000)⟩, ⟨279, true, (162061/1000000)⟩, ⟨369, true, (129123/1000000)⟩, ⟨129, true, (115727/1000000)⟩, ⟨248, true, (126687/1000000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨24, false, (83847616231/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 16, 18, 19, 20, 23, 25, 29, 30, 31, 32, 36, 37, 39, 40, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [55, 13], ⟨289, true, (141181/200000)⟩⟩, ⟨.polynomial 57, [66, 12, 53], ⟨13, true, (164551/500000)⟩⟩, ⟨.polynomial 58, [67, 63, 19], ⟨38, true, (154429/500000)⟩⟩, ⟨.polynomial 59, [67, 10, 51], ⟨14, true, (67701/200000)⟩⟩, ⟨.polynomial 61, [64, 16, 27], ⟨239, true, (368559/1000000)⟩⟩, ⟨.polynomial 1, [63, 62, 13], ⟨245, true, (411871/1000000)⟩⟩, ⟨.polynomial 2, [41, 11, 54], ⟨247, false, (34531/62500)⟩⟩, ⟨.polynomial 62, [65, 62, 23], ⟨247, true, (327667/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (327667/1000000)⟩, ⟨247, false, (34531/62500)⟩, ⟨245, true, (411871/1000000)⟩, ⟨239, true, (368559/1000000)⟩, ⟨14, true, (67701/200000)⟩, ⟨38, true, (154429/500000)⟩, ⟨13, true, (164551/500000)⟩, ⟨289, true, (141181/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 64, [64, 30, 14], ⟨259, true, (191377/500000)⟩⟩, ⟨.polynomial 65, [64, 19, 23], ⟨278, true, (339063/1000000)⟩⟩, ⟨.polynomial 66, [19, 61, 54], ⟨389, true, (383203/1000000)⟩⟩, ⟨.polynomial 67, [59, 15, 56], ⟨148, true, (159013/500000)⟩⟩, ⟨.polynomial 68, [58, 18, 25], ⟨569, true, (81687/250000)⟩⟩, ⟨.polynomial 69, [58, 28, 57], ⟨189, true, (301561/1000000)⟩⟩, ⟨.polynomial 92, [35, 38, 81, 14, 49], ⟨29, true, (14753/125000)⟩⟩, ⟨.polynomial 4, [35, 40, 74, 16, 47], ⟨234, true, (135161/1000000)⟩⟩]
def state30 : List Endpoint := [⟨234, true, (135161/1000000)⟩, ⟨29, true, (14753/125000)⟩, ⟨189, true, (301561/1000000)⟩, ⟨569, true, (81687/250000)⟩, ⟨148, true, (159013/500000)⟩, ⟨389, true, (383203/1000000)⟩, ⟨278, true, (339063/1000000)⟩, ⟨259, true, (191377/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 6, [74, 7, 16, 73, 52], ⟨269, true, (36683/250000)⟩⟩, ⟨.polynomial 70, [18, 72, 75, 22, 10], ⟨126, true, (163181/1000000)⟩⟩, ⟨.polynomial 85, [76, 17, 43, 1, 52], ⟨268, true, (12019/125000)⟩⟩, ⟨.polynomial 8, [21, 71, 84, 72, 60], ⟨356, true, (17413/100000)⟩⟩, ⟨.polynomial 10, [4, 8, 21, 74, 50], ⟨248, true, (128233/1000000)⟩⟩, ⟨.polynomial 15, [13, 66, 11, 69, 39], ⟨478, true, (136007/1000000)⟩⟩, ⟨.polynomial 93, [14, 37, 44, 70, 40], ⟨479, true, (23223/200000)⟩⟩, ⟨.polynomial 17, [8, 9, 85, 22, 61], ⟨129, true, (581/5000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (581/5000)⟩, ⟨479, true, (23223/200000)⟩, ⟨478, true, (136007/1000000)⟩, ⟨248, true, (128233/1000000)⟩, ⟨356, true, (17413/100000)⟩, ⟨268, true, (12019/125000)⟩, ⟨126, true, (163181/1000000)⟩, ⟨269, true, (36683/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 19, [24, 71, 0, 73, 57], ⟨149, true, (102537/1000000)⟩⟩, ⟨.polynomial 22, [26, 86, 13, 91, 4, 36, 57], ⟨46, true, (139937/1000000)⟩⟩, ⟨.polynomial 28, [12, 86, 25, 78, 2, 43, 58], ⟨369, true, (6469/50000)⟩⟩, ⟨.polynomial 73, [82, 2, 40, 28, 10, 75, 46], ⟨279, true, (163843/1000000)⟩⟩, ⟨.polynomial 74, [87, 5, 17, 20, 23, 6, 59], ⟨347, true, (212863/1000000)⟩⟩, ⟨.polynomial 76, [23, 44, 78, 34, 20, 77, 63], ⟨157, true, (4771/40000)⟩⟩, ⟨.polynomial 77, [51, 75, 26, 20, 97, 8, 65], ⟨78, true, (180221/1000000)⟩⟩, ⟨.polynomial 87, [25, 75, 80, 21, 22, 9, 65], ⟨578, true, (139133/1000000)⟩⟩]
def state32 : List Endpoint := [⟨578, true, (139133/1000000)⟩, ⟨78, true, (180221/1000000)⟩, ⟨157, true, (4771/40000)⟩, ⟨347, true, (212863/1000000)⟩, ⟨279, true, (163843/1000000)⟩, ⟨369, true, (6469/50000)⟩, ⟨46, true, (139937/1000000)⟩, ⟨149, true, (102537/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 36, [98, 6, 90], ⟨24, true, (325937/1000000)⟩⟩, ⟨.polynomial 39, [93, 15, 85], ⟨123, true, (349181/1000000)⟩⟩, ⟨.polynomial 88, [69, 92, 16], ⟨146, false, (618389/1000000)⟩⟩, ⟨.polynomial 79, [70, 27, 83], ⟨127, false, (453903/1000000)⟩⟩, ⟨.polynomial 43, [92, 8, 42], ⟨259, true, (48067/125000)⟩⟩, ⟨.polynomial 89, [92, 18, 51], ⟨278, true, (169597/500000)⟩⟩, ⟨.polynomial 47, [86, 16, 83], ⟨148, true, (322007/1000000)⟩⟩, ⟨.polynomial 81, [55, 16, 52], ⟨469, true, (363837/1000000)⟩⟩]
def state33 : List Endpoint := [⟨469, true, (363837/1000000)⟩, ⟨148, true, (322007/1000000)⟩, ⟨278, true, (169597/500000)⟩, ⟨259, true, (48067/125000)⟩, ⟨127, false, (453903/1000000)⟩, ⟨146, false, (618389/1000000)⟩, ⟨123, true, (349181/1000000)⟩, ⟨24, true, (325937/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 98, 14, 106, 37, 99, 94], ⟨368, true, (122927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 22, 102, 107, 37, 42, 2], ⟨146, true, (25003/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 23, 103, 108, 106, 34, 20], ⟨467, true, (142769/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [83, 2, 104, 108, 105, 46, 29], ⟨169, true, (36411/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [83, 12, 13, 107, 106, 91, 30], ⟨179, true, (115587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [82, 97, 27, 105, 7, 54, 90], ⟨678, true, (19267/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [83, 98, 28, 106, 18, 97, 1], ⟨679, true, (106313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [84, 99, 29, 107, 46, 36, 33], ⟨689, true, (47449/125000)⟩⟩]
def state34 : List Endpoint := [⟨689, true, (47449/125000)⟩, ⟨679, true, (106313/1000000)⟩, ⟨678, true, (19267/125000)⟩, ⟨179, true, (115587/1000000)⟩, ⟨169, true, (36411/250000)⟩, ⟨467, true, (142769/1000000)⟩, ⟨146, true, (25003/62500)⟩, ⟨368, true, (122927/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨689, true, (47449/125000)⟩, ⟨679, true, (106313/1000000)⟩, ⟨678, true, (19267/125000)⟩, ⟨179, true, (115587/1000000)⟩, ⟨169, true, (36411/250000)⟩, ⟨467, true, (142769/1000000)⟩, ⟨146, true, (25003/62500)⟩, ⟨469, true, (363837/1000000)⟩, ⟨148, true, (322007/1000000)⟩, ⟨259, true, (48067/125000)⟩, ⟨127, false, (453903/1000000)⟩, ⟨146, false, (618389/1000000)⟩, ⟨123, true, (349181/1000000)⟩, ⟨24, true, (325937/1000000)⟩, ⟨578, true, (139133/1000000)⟩, ⟨157, true, (4771/40000)⟩, ⟨347, true, (212863/1000000)⟩, ⟨279, true, (163843/1000000)⟩, ⟨369, true, (6469/50000)⟩, ⟨129, true, (581/5000)⟩, ⟨479, true, (23223/200000)⟩, ⟨248, true, (128233/1000000)⟩, ⟨356, true, (17413/100000)⟩, ⟨126, true, (163181/1000000)⟩, ⟨189, true, (301561/1000000)⟩, ⟨569, true, (81687/250000)⟩, ⟨389, true, (383203/1000000)⟩, ⟨247, true, (327667/1000000)⟩, ⟨247, false, (34531/62500)⟩, ⟨245, true, (411871/1000000)⟩, ⟨14, true, (67701/200000)⟩, ⟨13, true, (164551/500000)⟩, ⟨289, true, (141181/200000)⟩, ⟨249, true, (141181/200000)⟩, ⟨124, true, (740359/1000000)⟩, ⟨17, true, (30501/200000)⟩, ⟨456, true, (225871/1000000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 27, 28, 30, 34, 35, 37, 40, 41, 42, 44, 46, 47, 48, 49, 55, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [47, 36, 67, 68, 33, 9], ⟨269, true, (36743/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [29, 6, 66, 69, 78, 31, 36], ⟨16, true, (144341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [47, 9, 1, 70, 23, 34], ⟨268, true, (48223/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [48, 10, 2, 71, 72, 67, 29], ⟨368, true, (24761/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 24, 21, 31, 73, 68, 30], ⟨378, true, (100769/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [47, 5, 4, 2, 34, 65, 64], ⟨456, true, (231159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [46, 26, 67, 22, 37, 36, 78], ⟨17, true, (154209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 27, 68, 23, 69, 13, 11], ⟨167, true, (35359/250000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (35359/250000)⟩, ⟨17, true, (154209/1000000)⟩, ⟨456, true, (231159/1000000)⟩, ⟨378, true, (100769/500000)⟩, ⟨368, true, (24761/200000)⟩, ⟨268, true, (48223/500000)⟩, ⟨16, true, (144341/1000000)⟩, ⟨269, true, (36743/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 0, 13, 66, 67, 65, 33], ⟨579, true, (128153/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [46, 10, 29, 14, 43, 32, 28], ⟨127, true, (230659/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 65, 24, 25, 32, 72, 6], ⟨367, true, (26839/250000)⟩⟩, ⟨.polynomial 51, [35, 50], ⟨139, true, (95009/500000)⟩⟩, ⟨.polynomial 52, [1, 68], ⟨35, true, (353603/500000)⟩⟩, ⟨.polynomial 53, [78, 5], ⟨124, true, (370643/500000)⟩⟩, ⟨.polynomial 54, [79, 15], ⟨249, true, (706163/1000000)⟩⟩, ⟨.polynomial 55, [80, 16], ⟨289, true, (706163/1000000)⟩⟩]
def state36 : List Endpoint := [⟨289, true, (706163/1000000)⟩, ⟨249, true, (706163/1000000)⟩, ⟨124, true, (370643/500000)⟩, ⟨35, true, (353603/500000)⟩, ⟨139, true, (95009/500000)⟩, ⟨367, true, (26839/250000)⟩, ⟨127, true, (230659/1000000)⟩, ⟨579, true, (128153/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [91, 14, 78], ⟨13, true, (330341/1000000)⟩⟩, ⟨.polynomial 59, [91, 10, 75], ⟨14, true, (340209/1000000)⟩⟩, ⟨.polynomial 61, [88, 17, 36], ⟨239, true, (46169/125000)⟩⟩, ⟨.polynomial 1, [87, 86, 13], ⟨245, true, (417159/1000000)⟩⟩, ⟨.polynomial 2, [66, 10, 78], ⟨247, false, (550911/1000000)⟩⟩, ⟨.polynomial 62, [89, 86, 26], ⟨247, true, (328769/1000000)⟩⟩, ⟨.polynomial 64, [88, 39, 13], ⟨259, true, (96249/250000)⟩⟩, ⟨.polynomial 65, [88, 20, 25], ⟨278, true, (171791/500000)⟩⟩]
def state37 : List Endpoint := [⟨278, true, (171791/500000)⟩, ⟨259, true, (96249/250000)⟩, ⟨247, true, (328769/1000000)⟩, ⟨247, false, (550911/1000000)⟩, ⟨245, true, (417159/1000000)⟩, ⟨239, true, (46169/125000)⟩, ⟨14, true, (340209/1000000)⟩, ⟨13, true, (330341/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 66, [19, 85, 78], ⟨389, true, (193769/500000)⟩⟩, ⟨.polynomial 68, [81, 16, 26], ⟨569, true, (163733/500000)⟩⟩, ⟨.polynomial 69, [81, 29, 80], ⟨189, true, (301587/1000000)⟩⟩, ⟨.polynomial 92, [40, 46, 104, 12, 73], ⟨29, true, (118397/1000000)⟩⟩, ⟨.polynomial 4, [40, 49, 97, 14, 71], ⟨234, true, (27253/200000)⟩⟩, ⟨.polynomial 6, [97, 6, 14, 96, 76], ⟨269, true, (147069/1000000)⟩⟩, ⟨.polynomial 70, [16, 95, 98, 20, 9], ⟨126, true, (6563/40000)⟩⟩, ⟨.polynomial 85, [99, 15, 52, 1, 76], ⟨268, true, (96487/1000000)⟩⟩]
def state38 : List Endpoint := [⟨268, true, (96487/1000000)⟩, ⟨126, true, (6563/40000)⟩, ⟨269, true, (147069/1000000)⟩, ⟨234, true, (27253/200000)⟩, ⟨29, true, (118397/1000000)⟩, ⟨189, true, (301587/1000000)⟩, ⟨569, true, (163733/500000)⟩, ⟨389, true, (193769/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨268, true, (96487/1000000)⟩, ⟨126, true, (6563/40000)⟩, ⟨269, true, (147069/1000000)⟩, ⟨234, true, (27253/200000)⟩, ⟨29, true, (118397/1000000)⟩, ⟨189, true, (301587/1000000)⟩, ⟨569, true, (163733/500000)⟩, ⟨389, true, (193769/500000)⟩, ⟨278, true, (171791/500000)⟩, ⟨259, true, (96249/250000)⟩, ⟨247, true, (328769/1000000)⟩, ⟨247, false, (550911/1000000)⟩, ⟨245, true, (417159/1000000)⟩, ⟨239, true, (46169/125000)⟩, ⟨14, true, (340209/1000000)⟩, ⟨13, true, (330341/1000000)⟩, ⟨289, true, (706163/1000000)⟩, ⟨249, true, (706163/1000000)⟩, ⟨124, true, (370643/500000)⟩, ⟨35, true, (353603/500000)⟩, ⟨139, true, (95009/500000)⟩, ⟨127, true, (230659/1000000)⟩, ⟨579, true, (128153/1000000)⟩, ⟨17, true, (154209/1000000)⟩, ⟨456, true, (231159/1000000)⟩, ⟨378, true, (100769/500000)⟩, ⟨368, true, (24761/200000)⟩, ⟨16, true, (144341/1000000)⟩, ⟨679, true, (106313/1000000)⟩, ⟨678, true, (19267/125000)⟩, ⟨179, true, (115587/1000000)⟩, ⟨467, true, (142769/1000000)⟩, ⟨148, true, (322007/1000000)⟩, ⟨127, false, (453903/1000000)⟩, ⟨146, false, (618389/1000000)⟩, ⟨24, true, (325937/1000000)⟩, ⟨279, true, (163843/1000000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨58, false, (17174299129/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 30, 33, 34, 35, 37, 40, 42, 43, 45, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 8, [19, 62, 75, 63, 52], ⟨356, true, (34833/200000)⟩⟩, ⟨.polynomial 10, [4, 33, 19, 65, 42], ⟨248, true, (129357/1000000)⟩⟩, ⟨.polynomial 15, [12, 57, 10, 60, 35], ⟨478, true, (137757/1000000)⟩⟩, ⟨.polynomial 93, [13, 33, 39, 61, 36], ⟨479, true, (117291/1000000)⟩⟩, ⟨.polynomial 17, [8, 9, 76, 20, 53], ⟨129, true, (2909/25000)⟩⟩, ⟨.polynomial 19, [22, 62, 0, 64, 49], ⟨149, true, (102589/1000000)⟩⟩, ⟨.polynomial 22, [24, 77, 38, 82, 4, 33, 49], ⟨46, true, (35217/250000)⟩⟩, ⟨.polynomial 28, [12, 77, 23, 69, 2, 33, 50], ⟨369, true, (129567/1000000)⟩⟩]
def state39 : List Endpoint := [⟨369, true, (129567/1000000)⟩, ⟨46, true, (35217/250000)⟩, ⟨149, true, (102589/1000000)⟩, ⟨129, true, (2909/25000)⟩, ⟨479, true, (117291/1000000)⟩, ⟨478, true, (137757/1000000)⟩, ⟨248, true, (129357/1000000)⟩, ⟨356, true, (34833/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 73, [73, 2, 36, 26, 10, 66, 42], ⟨279, true, (164987/1000000)⟩⟩, ⟨.polynomial 74, [78, 5, 16, 19, 22, 6, 51], ⟨347, true, (107979/500000)⟩⟩, ⟨.polynomial 76, [22, 40, 69, 31, 19, 68, 55], ⟨157, true, (120391/1000000)⟩⟩, ⟨.polynomial 77, [46, 66, 25, 19, 88, 8, 57], ⟨78, true, (91481/500000)⟩⟩, ⟨.polynomial 87, [24, 66, 71, 20, 21, 9, 57], ⟨578, true, (141291/1000000)⟩⟩, ⟨.polynomial 36, [89, 6, 81], ⟨24, true, (81717/250000)⟩⟩, ⟨.polynomial 39, [84, 15, 76], ⟨123, true, (14003/40000)⟩⟩, ⟨.polynomial 88, [61, 83, 16], ⟨146, false, (123499/200000)⟩⟩]
def state40 : List Endpoint := [⟨146, false, (123499/200000)⟩, ⟨123, true, (14003/40000)⟩, ⟨24, true, (81717/250000)⟩, ⟨578, true, (141291/1000000)⟩, ⟨78, true, (91481/500000)⟩, ⟨157, true, (120391/1000000)⟩, ⟨347, true, (107979/500000)⟩, ⟨279, true, (164987/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 79, [62, 26, 74], ⟨127, false, (452801/1000000)⟩⟩, ⟨.polynomial 43, [83, 8, 39], ⟨259, true, (19307/50000)⟩⟩, ⟨.polynomial 89, [83, 18, 47], ⟨278, true, (343623/1000000)⟩⟩, ⟨.polynomial 47, [77, 16, 74], ⟨148, true, (323757/1000000)⟩⟩, ⟨.polynomial 81, [51, 16, 48], ⟨469, true, (366373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 21, 92, 97, 35, 39, 1], ⟨146, true, (100413/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 22, 93, 98, 96, 32, 19], ⟨467, true, (1791/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [74, 49, 94, 98, 95, 43, 28], ⟨169, true, (72837/500000)⟩⟩]
def state41 : List Endpoint := [⟨169, true, (72837/500000)⟩, ⟨467, true, (1791/12500)⟩, ⟨146, true, (100413/250000)⟩, ⟨469, true, (366373/1000000)⟩, ⟨148, true, (323757/1000000)⟩, ⟨278, true, (343623/1000000)⟩, ⟨259, true, (19307/50000)⟩, ⟨127, false, (452801/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 11, 12, 97, 96, 81, 29], ⟨179, true, (11559/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [73, 87, 26, 95, 6, 50, 80], ⟨678, true, (155999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 88, 27, 96, 17, 87, 1], ⟨679, true, (106477/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [75, 89, 28, 97, 43, 34, 32], ⟨689, true, (190423/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [75, 52, 95, 96, 45, 10], ⟨269, true, (147223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [40, 6, 94, 97, 106, 43, 52], ⟨16, true, (18133/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [75, 9, 1, 98, 28, 46], ⟨268, true, (96699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [76, 10, 2, 99, 100, 95, 38], ⟨368, true, (62133/500000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (62133/500000)⟩, ⟨268, true, (96699/1000000)⟩, ⟨16, true, (18133/125000)⟩, ⟨269, true, (147223/1000000)⟩, ⟨689, true, (190423/500000)⟩, ⟨679, true, (106477/1000000)⟩, ⟨678, true, (155999/1000000)⟩, ⟨179, true, (11559/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨368, true, (62133/500000)⟩, ⟨268, true, (96699/1000000)⟩, ⟨16, true, (18133/125000)⟩, ⟨269, true, (147223/1000000)⟩, ⟨689, true, (190423/500000)⟩, ⟨679, true, (106477/1000000)⟩, ⟨678, true, (155999/1000000)⟩, ⟨179, true, (11559/100000)⟩, ⟨169, true, (72837/500000)⟩, ⟨467, true, (1791/12500)⟩, ⟨146, true, (100413/250000)⟩, ⟨148, true, (323757/1000000)⟩, ⟨127, false, (452801/1000000)⟩, ⟨146, false, (123499/200000)⟩, ⟨123, true, (14003/40000)⟩, ⟨24, true, (81717/250000)⟩, ⟨578, true, (141291/1000000)⟩, ⟨157, true, (120391/1000000)⟩, ⟨347, true, (107979/500000)⟩, ⟨279, true, (164987/1000000)⟩, ⟨369, true, (129567/1000000)⟩, ⟨149, true, (102589/1000000)⟩, ⟨129, true, (2909/25000)⟩, ⟨479, true, (117291/1000000)⟩, ⟨248, true, (129357/1000000)⟩, ⟨356, true, (34833/200000)⟩, ⟨126, true, (6563/40000)⟩, ⟨189, true, (301587/1000000)⟩, ⟨569, true, (163733/500000)⟩, ⟨389, true, (193769/500000)⟩, ⟨247, true, (328769/1000000)⟩, ⟨245, true, (417159/1000000)⟩, ⟨14, true, (340209/1000000)⟩, ⟨13, true, (330341/1000000)⟩, ⟨124, true, (370643/500000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨389, false, (34206780449/50000000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨134, false, (109017788811/125000000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 33, 37, 38, 39, 42, 44, 46, 47, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [43, 23, 19, 30, 65, 60, 29], ⟨378, true, (20353/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [41, 5, 4, 2, 32, 57, 56], ⟨456, true, (46783/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 25, 59, 20, 35, 34, 70], ⟨17, true, (77459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 26, 60, 21, 61, 13, 11], ⟨167, true, (2216/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [17, 0, 13, 58, 59, 57, 32], ⟨579, true, (16039/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [40, 10, 28, 14, 39, 31, 27], ⟨127, true, (115669/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 57, 22, 23, 31, 64, 6], ⟨367, true, (4299/40000)⟩⟩, ⟨.polynomial 51, [34, 44], ⟨139, true, (38007/200000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (38007/200000)⟩, ⟨367, true, (4299/40000)⟩, ⟨127, true, (115669/500000)⟩, ⟨579, true, (16039/125000)⟩, ⟨167, true, (2216/15625)⟩, ⟨17, true, (77459/500000)⟩, ⟨456, true, (46783/200000)⟩, ⟨378, true, (20353/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 52, [1, 60], ⟨35, true, (28293/40000)⟩⟩, ⟨.polynomial 53, [70, 5], ⟨124, true, (370837/500000)⟩⟩, ⟨.polynomial 54, [71, 15], ⟨249, true, (706327/1000000)⟩⟩, ⟨.polynomial 55, [72, 16], ⟨289, true, (706327/1000000)⟩⟩, ⟨.polynomial 57, [82, 14, 70], ⟨13, true, (41383/125000)⟩⟩, ⟨.polynomial 59, [82, 10, 67], ⟨14, true, (170459/500000)⟩⟩, ⟨.polynomial 61, [80, 17, 34], ⟨239, true, (36979/100000)⟩⟩, ⟨.polynomial 1, [79, 78, 13], ⟨245, true, (83983/200000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (83983/200000)⟩, ⟨239, true, (36979/100000)⟩, ⟨14, true, (170459/500000)⟩, ⟨13, true, (41383/125000)⟩, ⟨289, true, (706327/1000000)⟩, ⟨249, true, (706327/1000000)⟩, ⟨124, true, (370837/500000)⟩, ⟨35, true, (28293/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 2, [60, 10, 70], ⟨247, false, (68779/125000)⟩⟩, ⟨.polynomial 62, [81, 78, 26], ⟨247, true, (1029/3125)⟩⟩, ⟨.polynomial 64, [80, 37, 13], ⟨259, true, (386299/1000000)⟩⟩, ⟨.polynomial 65, [80, 20, 25], ⟨278, true, (172849/500000)⟩⟩, ⟨.polynomial 66, [19, 77, 70], ⟨389, true, (38953/100000)⟩⟩, ⟨.polynomial 68, [73, 16, 26], ⟨569, true, (327789/1000000)⟩⟩, ⟨.polynomial 69, [73, 29, 72], ⟨189, true, (30159/100000)⟩⟩, ⟨.polynomial 92, [38, 45, 95, 12, 67], ⟨29, true, (59299/500000)⟩⟩]
def state45 : List Endpoint := [⟨29, true, (59299/500000)⟩, ⟨189, true, (30159/100000)⟩, ⟨569, true, (327789/1000000)⟩, ⟨389, true, (38953/100000)⟩, ⟨278, true, (172849/500000)⟩, ⟨259, true, (386299/1000000)⟩, ⟨247, true, (1029/3125)⟩, ⟨247, false, (68779/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 4, [38, 48, 89, 14, 65], ⟨234, true, (136917/1000000)⟩⟩, ⟨.polynomial 70, [15, 86, 89, 19, 8], ⟨126, true, (82229/500000)⟩⟩, ⟨.polynomial 94, [90, 45, 15, 87, 9], ⟨269, true, (147269/1000000)⟩⟩, ⟨.polynomial 85, [91, 15, 51, 0, 70], ⟨268, true, (96723/1000000)⟩⟩, ⟨.polynomial 8, [19, 86, 98, 87, 76], ⟨356, true, (87091/500000)⟩⟩, ⟨.polynomial 10, [4, 40, 19, 89, 68], ⟨248, true, (64957/500000)⟩⟩, ⟨.polynomial 95, [14, 51, 20, 85, 73], ⟨145, true, (63951/500000)⟩⟩, ⟨.polynomial 15, [13, 82, 11, 85, 43], ⟨478, true, (17329/125000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (17329/125000)⟩, ⟨145, true, (63951/500000)⟩, ⟨248, true, (64957/500000)⟩, ⟨356, true, (87091/500000)⟩, ⟨268, true, (96723/1000000)⟩, ⟨269, true, (147269/1000000)⟩, ⟨126, true, (82229/500000)⟩, ⟨234, true, (136917/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨478, true, (17329/125000)⟩, ⟨145, true, (63951/500000)⟩, ⟨248, true, (64957/500000)⟩, ⟨356, true, (87091/500000)⟩, ⟨268, true, (96723/1000000)⟩, ⟨269, true, (147269/1000000)⟩, ⟨126, true, (82229/500000)⟩, ⟨29, true, (59299/500000)⟩, ⟨189, true, (30159/100000)⟩, ⟨569, true, (327789/1000000)⟩, ⟨389, true, (38953/100000)⟩, ⟨278, true, (172849/500000)⟩, ⟨259, true, (386299/1000000)⟩, ⟨247, true, (1029/3125)⟩, ⟨247, false, (68779/125000)⟩, ⟨245, true, (83983/200000)⟩, ⟨239, true, (36979/100000)⟩, ⟨14, true, (170459/500000)⟩, ⟨13, true, (41383/125000)⟩, ⟨289, true, (706327/1000000)⟩, ⟨249, true, (706327/1000000)⟩, ⟨124, true, (370837/500000)⟩, ⟨139, true, (38007/200000)⟩, ⟨127, true, (115669/500000)⟩, ⟨17, true, (77459/500000)⟩, ⟨378, true, (20353/100000)⟩, ⟨368, true, (62133/500000)⟩, ⟨16, true, (18133/125000)⟩, ⟨679, true, (106477/1000000)⟩, ⟨678, true, (155999/1000000)⟩, ⟨179, true, (11559/100000)⟩, ⟨467, true, (1791/12500)⟩, ⟨148, true, (323757/1000000)⟩, ⟨127, false, (452801/1000000)⟩, ⟨146, false, (123499/200000)⟩, ⟨279, true, (164987/1000000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨38, false, (67445161549/125000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 31, 32, 34, 37, 38, 39, 41, 43, 44, 45, 51, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 93, [13, 30, 35, 53, 33], ⟨479, true, (14743/125000)⟩⟩, ⟨.polynomial 17, [8, 9, 68, 20, 46], ⟨129, true, (116447/1000000)⟩⟩, ⟨.polynomial 19, [22, 54, 0, 56, 43], ⟨149, true, (5131/50000)⟩⟩, ⟨.polynomial 22, [24, 69, 35, 73, 5, 30, 43], ⟨46, true, (28263/200000)⟩⟩, ⟨.polynomial 28, [12, 69, 23, 61, 2, 30, 44], ⟨369, true, (129663/1000000)⟩⟩, ⟨.polynomial 73, [65, 2, 33, 26, 10, 58, 39], ⟨279, true, (6621/40000)⟩⟩, ⟨.polynomial 74, [70, 5, 16, 19, 22, 6, 45], ⟨347, true, (1359/6250)⟩⟩, ⟨.polynomial 76, [22, 37, 61, 30, 19, 60, 49], ⟨157, true, (60483/500000)⟩⟩]
def state47 : List Endpoint := [⟨157, true, (60483/500000)⟩, ⟨347, true, (1359/6250)⟩, ⟨279, true, (6621/40000)⟩, ⟨369, true, (129663/1000000)⟩, ⟨46, true, (28263/200000)⟩, ⟨149, true, (5131/50000)⟩, ⟨129, true, (116447/1000000)⟩, ⟨479, true, (14743/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 87, [23, 57, 62, 19, 20, 8, 50], ⟨578, true, (142399/1000000)⟩⟩, ⟨.polynomial 36, [79, 5, 72], ⟨24, true, (65463/200000)⟩⟩, ⟨.polynomial 39, [75, 16, 67], ⟨123, true, (175229/500000)⟩⟩, ⟨.polynomial 88, [54, 74, 17], ⟨146, false, (77139/125000)⟩⟩, ⟨.polynomial 79, [55, 25, 65], ⟨127, false, (45229/100000)⟩⟩, ⟨.polynomial 89, [73, 17, 42], ⟨278, true, (172861/500000)⟩⟩, ⟨.polynomial 47, [67, 14, 64], ⟨148, true, (40579/125000)⟩⟩, ⟨.polynomial 81, [46, 14, 43], ⟨469, true, (367701/1000000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (367701/1000000)⟩, ⟨148, true, (40579/125000)⟩, ⟨278, true, (172861/500000)⟩, ⟨127, false, (45229/100000)⟩, ⟨146, false, (77139/125000)⟩, ⟨123, true, (175229/500000)⟩, ⟨24, true, (65463/200000)⟩, ⟨578, true, (142399/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 91, [17], ⟨134, false, (436049/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 21, 83, 87, 34, 38, 2], ⟨146, true, (402417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 22, 84, 88, 86, 31, 18], ⟨467, true, (17941/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [65, 45, 85, 88, 86, 41, 27], ⟨169, true, (72839/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [64, 77, 26, 85, 6, 45, 70], ⟨678, true, (2451/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 78, 27, 86, 15, 77, 51], ⟨679, true, (106553/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [66, 79, 28, 87, 41, 32, 30], ⟨689, true, (23839/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [37, 4, 83, 86, 94, 40, 47], ⟨16, true, (18171/125000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (18171/125000)⟩, ⟨689, true, (23839/62500)⟩, ⟨679, true, (106553/1000000)⟩, ⟨678, true, (2451/15625)⟩, ⟨169, true, (72839/500000)⟩, ⟨467, true, (17941/125000)⟩, ⟨146, true, (402417/1000000)⟩, ⟨134, false, (436049/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [38, 5, 84, 87, 44, 18], ⟨269, true, (921/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [67, 9, 0, 88, 27, 44], ⟨268, true, (9683/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 10, 1, 89, 90, 85, 36], ⟨368, true, (124477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 26, 21, 40, 91, 86, 37], ⟨378, true, (4089/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 5, 3, 2, 43, 83, 82], ⟨456, true, (3677/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 28, 85, 22, 47, 46, 96], ⟨17, true, (155291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 29, 86, 23, 87, 12, 10], ⟨167, true, (142007/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 0, 12, 84, 85, 83, 40], ⟨579, true, (128383/1000000)⟩⟩]
def state50 : List Endpoint := [⟨579, true, (128383/1000000)⟩, ⟨167, true, (142007/1000000)⟩, ⟨17, true, (155291/1000000)⟩, ⟨456, true, (3677/15625)⟩, ⟨378, true, (4089/20000)⟩, ⟨368, true, (124477/1000000)⟩, ⟨268, true, (9683/100000)⟩, ⟨269, true, (921/6250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨579, true, (128383/1000000)⟩, ⟨167, true, (142007/1000000)⟩, ⟨17, true, (155291/1000000)⟩, ⟨456, true, (3677/15625)⟩, ⟨378, true, (4089/20000)⟩, ⟨368, true, (124477/1000000)⟩, ⟨268, true, (9683/100000)⟩, ⟨269, true, (921/6250)⟩, ⟨16, true, (18171/125000)⟩, ⟨679, true, (106553/1000000)⟩, ⟨678, true, (2451/15625)⟩, ⟨169, true, (72839/500000)⟩, ⟨467, true, (17941/125000)⟩, ⟨134, false, (436049/500000)⟩, ⟨148, true, (40579/125000)⟩, ⟨127, false, (45229/100000)⟩, ⟨146, false, (77139/125000)⟩, ⟨123, true, (175229/500000)⟩, ⟨24, true, (65463/200000)⟩, ⟨578, true, (142399/1000000)⟩, ⟨157, true, (60483/500000)⟩, ⟨279, true, (6621/40000)⟩, ⟨369, true, (129663/1000000)⟩, ⟨149, true, (5131/50000)⟩, ⟨129, true, (116447/1000000)⟩, ⟨479, true, (14743/125000)⟩, ⟨248, true, (64957/500000)⟩, ⟨356, true, (87091/500000)⟩, ⟨126, true, (82229/500000)⟩, ⟨189, true, (30159/100000)⟩, ⟨124, true, (370837/500000)⟩, ⟨179, true, (11559/100000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 34, 35, 38, 40, 53, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [32, 9, 25, 12, 30, 28, 24], ⟨127, true, (231657/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [34, 46, 20, 21, 28, 53, 6], ⟨367, true, (107533/1000000)⟩⟩, ⟨.polynomial 52, [0, 48], ⟨35, true, (707383/1000000)⟩⟩, ⟨.polynomial 53, [58, 4], ⟨124, true, (741857/1000000)⟩⟩, ⟨.polynomial 54, [59, 13], ⟨249, true, (706403/1000000)⟩⟩, ⟨.polynomial 55, [60, 14], ⟨289, true, (706403/1000000)⟩⟩, ⟨.polynomial 57, [70, 14, 58], ⟨13, true, (41421/125000)⟩⟩, ⟨.polynomial 59, [70, 9, 55], ⟨14, true, (341291/1000000)⟩⟩]
def state51 : List Endpoint := [⟨14, true, (341291/1000000)⟩, ⟨13, true, (41421/125000)⟩, ⟨289, true, (706403/1000000)⟩, ⟨249, true, (706403/1000000)⟩, ⟨124, true, (741857/1000000)⟩, ⟨35, true, (707383/1000000)⟩, ⟨367, true, (107533/1000000)⟩, ⟨127, true, (231657/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [68, 15, 30], ⟨239, true, (370023/1000000)⟩⟩, ⟨.polynomial 1, [67, 66, 12], ⟨245, true, (26333/62500)⟩⟩, ⟨.polynomial 2, [49, 9, 58], ⟨247, false, (549913/1000000)⟩⟩, ⟨.polynomial 62, [69, 66, 23], ⟨247, true, (41191/125000)⟩⟩, ⟨.polynomial 64, [68, 33, 12], ⟨259, true, (96727/250000)⟩⟩, ⟨.polynomial 65, [68, 19, 23], ⟨278, true, (173347/500000)⟩⟩, ⟨.polynomial 66, [18, 65, 58], ⟨389, true, (7809/20000)⟩⟩, ⟨.polynomial 68, [61, 15, 24], ⟨569, true, (5124/15625)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (5124/15625)⟩, ⟨389, true, (7809/20000)⟩, ⟨278, true, (173347/500000)⟩, ⟨259, true, (96727/250000)⟩, ⟨247, true, (41191/125000)⟩, ⟨247, false, (549913/1000000)⟩, ⟨245, true, (26333/62500)⟩, ⟨239, true, (370023/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 92, [34, 40, 82, 11, 55], ⟨29, true, (59349/500000)⟩⟩, ⟨.polynomial 4, [34, 43, 76, 13, 53], ⟨234, true, (137231/1000000)⟩⟩, ⟨.polynomial 70, [14, 73, 76, 17, 7], ⟨126, true, (82319/500000)⟩⟩, ⟨.polynomial 94, [77, 40, 14, 74, 8], ⟨269, true, (73729/500000)⟩⟩, ⟨.polynomial 85, [78, 14, 46, 0, 58], ⟨268, true, (96853/1000000)⟩⟩, ⟨.polynomial 8, [18, 73, 85, 74, 63], ⟨356, true, (174191/1000000)⟩⟩, ⟨.polynomial 10, [4, 36, 18, 76, 35], ⟨248, true, (65097/500000)⟩⟩, ⟨.polynomial 95, [13, 46, 19, 72, 61], ⟨145, true, (64051/500000)⟩⟩]
def state53 : List Endpoint := [⟨145, true, (64051/500000)⟩, ⟨248, true, (65097/500000)⟩, ⟨356, true, (174191/1000000)⟩, ⟨268, true, (96853/1000000)⟩, ⟨269, true, (73729/500000)⟩, ⟨126, true, (82319/500000)⟩, ⟨234, true, (137231/1000000)⟩, ⟨29, true, (59349/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 15, [12, 69, 10, 72, 39], ⟨478, true, (34761/250000)⟩⟩, ⟨.polynomial 93, [13, 56, 46, 73, 40], ⟨479, true, (118251/1000000)⟩⟩, ⟨.polynomial 17, [9, 55, 88, 20, 67], ⟨129, true, (11649/100000)⟩⟩, ⟨.polynomial 19, [22, 74, 0, 76, 64], ⟨149, true, (20527/200000)⟩⟩, ⟨.polynomial 22, [24, 89, 42, 93, 5, 36, 64], ⟨46, true, (14153/100000)⟩⟩, ⟨.polynomial 28, [58, 89, 23, 81, 2, 34, 65], ⟨369, true, (129707/1000000)⟩⟩, ⟨.polynomial 73, [85, 2, 39, 26, 10, 78, 46], ⟨279, true, (165781/1000000)⟩⟩, ⟨.polynomial 74, [90, 5, 16, 19, 22, 6, 66], ⟨347, true, (10907/50000)⟩⟩]
def state54 : List Endpoint := [⟨347, true, (10907/50000)⟩, ⟨279, true, (165781/1000000)⟩, ⟨369, true, (129707/1000000)⟩, ⟨46, true, (14153/100000)⟩, ⟨149, true, (20527/200000)⟩, ⟨129, true, (11649/100000)⟩, ⟨479, true, (118251/1000000)⟩, ⟨478, true, (34761/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 76, [22, 63, 81, 31, 19, 80, 70], ⟨157, true, (121251/1000000)⟩⟩, ⟨.polynomial 87, [23, 77, 82, 19, 20, 8, 71], ⟨578, true, (142933/1000000)⟩⟩, ⟨.polynomial 36, [99, 5, 92], ⟨24, true, (32753/100000)⟩⟩, ⟨.polynomial 39, [95, 16, 87], ⟨123, true, (175319/500000)⟩⟩, ⟨.polynomial 88, [75, 94, 17], ⟨146, false, (154233/250000)⟩⟩, ⟨.polynomial 79, [76, 25, 85], ⟨127, false, (226021/500000)⟩⟩, ⟨.polynomial 89, [93, 17, 48], ⟨278, true, (346717/1000000)⟩⟩, ⟨.polynomial 47, [87, 14, 84], ⟨148, true, (81261/250000)⟩⟩]
def state55 : List Endpoint := [⟨148, true, (81261/250000)⟩, ⟨278, true, (346717/1000000)⟩, ⟨127, false, (226021/500000)⟩, ⟨146, false, (154233/250000)⟩, ⟨123, true, (175319/500000)⟩, ⟨24, true, (32753/100000)⟩, ⟨578, true, (142933/1000000)⟩, ⟨157, true, (121251/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨148, true, (81261/250000)⟩, ⟨278, true, (346717/1000000)⟩, ⟨127, false, (226021/500000)⟩, ⟨146, false, (154233/250000)⟩, ⟨123, true, (175319/500000)⟩, ⟨24, true, (32753/100000)⟩, ⟨578, true, (142933/1000000)⟩, ⟨157, true, (121251/1000000)⟩, ⟨347, true, (10907/50000)⟩, ⟨279, true, (165781/1000000)⟩, ⟨369, true, (129707/1000000)⟩, ⟨149, true, (20527/200000)⟩, ⟨129, true, (11649/100000)⟩, ⟨479, true, (118251/1000000)⟩, ⟨478, true, (34761/250000)⟩, ⟨145, true, (64051/500000)⟩, ⟨248, true, (65097/500000)⟩, ⟨356, true, (174191/1000000)⟩, ⟨268, true, (96853/1000000)⟩, ⟨126, true, (82319/500000)⟩, ⟨569, true, (5124/15625)⟩, ⟨389, true, (7809/20000)⟩, ⟨247, true, (41191/125000)⟩, ⟨247, false, (549913/1000000)⟩, ⟨245, true, (26333/62500)⟩, ⟨14, true, (341291/1000000)⟩, ⟨13, true, (41421/125000)⟩, ⟨289, true, (706403/1000000)⟩, ⟨249, true, (706403/1000000)⟩, ⟨124, true, (741857/1000000)⟩, ⟨17, true, (155291/1000000)⟩, ⟨378, true, (4089/20000)⟩, ⟨679, true, (106553/1000000)⟩, ⟨169, true, (72839/500000)⟩, ⟨467, true, (17941/125000)⟩, ⟨189, true, (30159/100000)⟩, ⟨179, true, (11559/100000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 28, 29, 30, 32, 33, 34, 35, 36, 42, 44, 49, 51, 52, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [34, 13, 32], ⟨469, true, (92083/250000)⟩⟩, ⟨.polynomial 91, [16], ⟨134, false, (435949/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [50, 20, 68, 72, 27, 31, 2], ⟨146, true, (12587/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 21, 69, 73, 71, 25, 17], ⟨467, true, (143647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 61, 23, 69, 5, 35, 54], ⟨678, true, (39317/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 62, 24, 70, 14, 61, 41], ⟨679, true, (10659/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [51, 63, 25, 71, 33, 27, 41], ⟨689, true, (381691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [30, 3, 67, 70, 78, 32, 37], ⟨16, true, (36381/250000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (36381/250000)⟩, ⟨689, true, (381691/1000000)⟩, ⟨679, true, (10659/100000)⟩, ⟨678, true, (39317/250000)⟩, ⟨467, true, (143647/1000000)⟩, ⟨146, true, (12587/31250)⟩, ⟨134, false, (435949/500000)⟩, ⟨469, true, (92083/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [31, 4, 68, 71, 36, 17], ⟨269, true, (147501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [52, 8, 0, 72, 25, 36], ⟨268, true, (48453/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [53, 9, 1, 73, 74, 69, 31], ⟨368, true, (4983/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 24, 20, 33, 75, 70, 32], ⟨378, true, (2561/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 5, 3, 2, 36, 67, 66], ⟨456, true, (236043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [52, 26, 69, 21, 39, 38, 80], ⟨17, true, (77733/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 27, 70, 22, 71, 11, 47], ⟨167, true, (71047/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 0, 11, 68, 69, 67, 35], ⟨579, true, (25683/200000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (25683/200000)⟩, ⟨167, true, (71047/500000)⟩, ⟨17, true, (77733/500000)⟩, ⟨456, true, (236043/1000000)⟩, ⟨378, true, (2561/12500)⟩, ⟨368, true, (4983/40000)⟩, ⟨268, true, (48453/500000)⟩, ⟨269, true, (147501/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [53, 10, 29, 12, 45, 35, 28], ⟨127, true, (23181/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [55, 67, 23, 24, 34, 74, 6], ⟨367, true, (107561/1000000)⟩⟩, ⟨.polynomial 52, [0, 69], ⟨35, true, (707411/1000000)⟩⟩, ⟨.polynomial 53, [79, 4], ⟨124, true, (92743/125000)⟩⟩, ⟨.polynomial 54, [80, 14], ⟨249, true, (17661/25000)⟩⟩, ⟨.polynomial 55, [81, 15], ⟨289, true, (17661/25000)⟩⟩, ⟨.polynomial 57, [91, 14, 79], ⟨13, true, (82881/250000)⟩⟩, ⟨.polynomial 59, [91, 9, 76], ⟨14, true, (170733/500000)⟩⟩]
def state58 : List Endpoint := [⟨14, true, (170733/500000)⟩, ⟨13, true, (82881/250000)⟩, ⟨289, true, (17661/25000)⟩, ⟨249, true, (17661/25000)⟩, ⟨124, true, (92743/125000)⟩, ⟨35, true, (707411/1000000)⟩, ⟨367, true, (107561/1000000)⟩, ⟨127, true, (23181/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 61, [89, 15, 34], ⟨239, true, (11569/31250)⟩⟩, ⟨.polynomial 1, [88, 87, 12], ⟨245, true, (422043/1000000)⟩⟩, ⟨.polynomial 2, [70, 9, 79], ⟨247, false, (1718/3125)⟩⟩, ⟨.polynomial 62, [90, 87, 23], ⟨247, true, (329647/1000000)⟩⟩, ⟨.polynomial 64, [89, 37, 12], ⟨259, true, (96799/250000)⟩⟩, ⟨.polynomial 65, [89, 19, 24], ⟨278, true, (173587/500000)⟩⟩, ⟨.polynomial 66, [18, 86, 79], ⟨389, true, (2443/6250)⟩⟩, ⟨.polynomial 68, [82, 15, 25], ⟨569, true, (65601/200000)⟩⟩]
def state59 : List Endpoint := [⟨569, true, (65601/200000)⟩, ⟨389, true, (2443/6250)⟩, ⟨278, true, (173587/500000)⟩, ⟨259, true, (96799/250000)⟩, ⟨247, true, (329647/1000000)⟩, ⟨247, false, (1718/3125)⟩, ⟨245, true, (422043/1000000)⟩, ⟨239, true, (11569/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨569, true, (65601/200000)⟩, ⟨389, true, (2443/6250)⟩, ⟨278, true, (173587/500000)⟩, ⟨259, true, (96799/250000)⟩, ⟨247, true, (329647/1000000)⟩, ⟨247, false, (1718/3125)⟩, ⟨245, true, (422043/1000000)⟩, ⟨239, true, (11569/31250)⟩, ⟨14, true, (170733/500000)⟩, ⟨13, true, (82881/250000)⟩, ⟨289, true, (17661/25000)⟩, ⟨249, true, (17661/25000)⟩, ⟨124, true, (92743/125000)⟩, ⟨35, true, (707411/1000000)⟩, ⟨127, true, (23181/100000)⟩, ⟨17, true, (77733/500000)⟩, ⟨378, true, (2561/12500)⟩, ⟨368, true, (4983/40000)⟩, ⟨16, true, (36381/250000)⟩, ⟨679, true, (10659/100000)⟩, ⟨678, true, (39317/250000)⟩, ⟨467, true, (143647/1000000)⟩, ⟨134, false, (435949/500000)⟩, ⟨148, true, (81261/250000)⟩, ⟨127, false, (226021/500000)⟩, ⟨146, false, (154233/250000)⟩, ⟨123, true, (175319/500000)⟩, ⟨24, true, (32753/100000)⟩, ⟨279, true, (165781/1000000)⟩, ⟨149, true, (20527/200000)⟩, ⟨129, true, (11649/100000)⟩, ⟨248, true, (65097/500000)⟩, ⟨169, true, (72839/500000)⟩, ⟨189, true, (30159/100000)⟩, ⟨179, true, (11559/100000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 21, 24, 26, 27, 28, 30, 32, 34, 35, 36, 37, 41, 43, 44, 48, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 92, [27, 30, 69, 11, 42], ⟨29, true, (118747/1000000)⟩⟩, ⟨.polynomial 4, [27, 32, 63, 13, 40], ⟨234, true, (68693/500000)⟩⟩, ⟨.polynomial 70, [14, 60, 63, 16, 7], ⟨126, true, (41181/250000)⟩⟩, ⟨.polynomial 94, [64, 31, 14, 61, 8], ⟨269, true, (147549/1000000)⟩⟩, ⟨.polynomial 85, [65, 14, 35, 0, 45], ⟨268, true, (96917/1000000)⟩⟩, ⟨.polynomial 8, [18, 60, 72, 61, 50], ⟨356, true, (34839/200000)⟩⟩, ⟨.polynomial 10, [4, 29, 18, 63, 28], ⟨248, true, (32589/250000)⟩⟩, ⟨.polynomial 95, [13, 36, 19, 59, 48], ⟨145, true, (64101/500000)⟩⟩]
def state60 : List Endpoint := [⟨145, true, (64101/500000)⟩, ⟨248, true, (32589/250000)⟩, ⟨356, true, (34839/200000)⟩, ⟨268, true, (96917/1000000)⟩, ⟨269, true, (147549/1000000)⟩, ⟨126, true, (41181/250000)⟩, ⟨234, true, (68693/500000)⟩, ⟨29, true, (118747/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 15, [12, 56, 10, 59, 32], ⟨478, true, (34811/250000)⟩⟩, ⟨.polynomial 93, [13, 43, 37, 60, 33], ⟨479, true, (118399/1000000)⟩⟩, ⟨.polynomial 17, [9, 43, 75, 20, 54], ⟨129, true, (116511/1000000)⟩⟩, ⟨.polynomial 19, [22, 61, 0, 63, 51], ⟨149, true, (102643/1000000)⟩⟩, ⟨.polynomial 22, [24, 76, 35, 80, 5, 30, 51], ⟨46, true, (70819/500000)⟩⟩, ⟨.polynomial 28, [46, 76, 23, 68, 2, 30, 52], ⟨369, true, (2027/15625)⟩⟩, ⟨.polynomial 73, [72, 2, 33, 26, 10, 65, 39], ⟨279, true, (10369/62500)⟩⟩, ⟨.polynomial 74, [77, 5, 16, 19, 22, 6, 53], ⟨347, true, (54621/250000)⟩⟩]
def state61 : List Endpoint := [⟨347, true, (54621/250000)⟩, ⟨279, true, (10369/62500)⟩, ⟨369, true, (2027/15625)⟩, ⟨46, true, (70819/500000)⟩, ⟨149, true, (102643/1000000)⟩, ⟨129, true, (116511/1000000)⟩, ⟨479, true, (118399/1000000)⟩, ⟨478, true, (34811/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 76, [22, 50, 68, 30, 19, 67, 57], ⟨157, true, (7587/62500)⟩⟩, ⟨.polynomial 87, [23, 64, 69, 19, 20, 8, 58], ⟨578, true, (71597/500000)⟩⟩, ⟨.polynomial 36, [86, 5, 79], ⟨24, true, (163819/500000)⟩⟩, ⟨.polynomial 39, [82, 16, 74], ⟨123, true, (87681/250000)⟩⟩, ⟨.polynomial 88, [62, 81, 17], ⟨146, false, (308423/500000)⟩⟩, ⟨.polynomial 79, [63, 25, 72], ⟨127, false, (451923/1000000)⟩⟩, ⟨.polynomial 89, [80, 17, 42], ⟨278, true, (69437/200000)⟩⟩, ⟨.polynomial 47, [74, 14, 71], ⟨148, true, (81311/250000)⟩⟩]
def state62 : List Endpoint := [⟨148, true, (81311/250000)⟩, ⟨278, true, (69437/200000)⟩, ⟨127, false, (451923/1000000)⟩, ⟨146, false, (308423/500000)⟩, ⟨123, true, (87681/250000)⟩, ⟨24, true, (163819/500000)⟩, ⟨578, true, (71597/500000)⟩, ⟨157, true, (7587/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 81, [45, 14, 43], ⟨469, true, (92159/250000)⟩⟩, ⟨.polynomial 91, [17], ⟨134, false, (435899/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 21, 90, 94, 34, 38, 2], ⟨146, true, (402961/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 22, 91, 95, 93, 31, 18], ⟨467, true, (17963/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [71, 83, 25, 91, 5, 44, 76], ⟨678, true, (78729/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 84, 26, 92, 14, 83, 63], ⟨679, true, (106607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [73, 85, 27, 93, 40, 31, 63], ⟨689, true, (47727/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 3, 89, 92, 100, 39, 46], ⟨16, true, (72799/500000)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (72799/500000)⟩, ⟨689, true, (47727/125000)⟩, ⟨679, true, (106607/1000000)⟩, ⟨678, true, (78729/500000)⟩, ⟨467, true, (17963/125000)⟩, ⟨146, true, (402961/1000000)⟩, ⟨134, false, (435899/500000)⟩, ⟨469, true, (92159/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [37, 4, 90, 93, 43, 17], ⟨269, true, (147569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [74, 8, 0, 94, 26, 43], ⟨268, true, (96947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 9, 1, 95, 96, 91, 35], ⟨368, true, (6231/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 25, 20, 39, 97, 92, 36], ⟨378, true, (205083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 5, 3, 2, 42, 89, 88], ⟨456, true, (118201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [74, 27, 91, 21, 46, 45, 102], ⟨17, true, (155551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [75, 28, 92, 22, 93, 11, 70], ⟨167, true, (17767/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [18, 0, 11, 90, 91, 89, 39], ⟨579, true, (12843/100000)⟩⟩]
def state64 : List Endpoint := [⟨579, true, (12843/100000)⟩, ⟨167, true, (17767/125000)⟩, ⟨17, true, (155551/1000000)⟩, ⟨456, true, (118201/500000)⟩, ⟨378, true, (205083/1000000)⟩, ⟨368, true, (6231/50000)⟩, ⟨268, true, (96947/1000000)⟩, ⟨269, true, (147569/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨579, true, (12843/100000)⟩, ⟨167, true, (17767/125000)⟩, ⟨17, true, (155551/1000000)⟩, ⟨456, true, (118201/500000)⟩, ⟨378, true, (205083/1000000)⟩, ⟨368, true, (6231/50000)⟩, ⟨268, true, (96947/1000000)⟩, ⟨269, true, (147569/1000000)⟩, ⟨16, true, (72799/500000)⟩, ⟨679, true, (106607/1000000)⟩, ⟨678, true, (78729/500000)⟩, ⟨467, true, (17963/125000)⟩, ⟨134, false, (435899/500000)⟩, ⟨148, true, (81311/250000)⟩, ⟨127, false, (451923/1000000)⟩, ⟨146, false, (308423/500000)⟩, ⟨123, true, (87681/250000)⟩, ⟨24, true, (163819/500000)⟩, ⟨578, true, (71597/500000)⟩, ⟨157, true, (7587/62500)⟩, ⟨279, true, (10369/62500)⟩, ⟨369, true, (2027/15625)⟩, ⟨129, true, (116511/1000000)⟩, ⟨479, true, (118399/1000000)⟩, ⟨248, true, (32589/250000)⟩, ⟨356, true, (34839/200000)⟩, ⟨126, true, (41181/250000)⟩, ⟨124, true, (92743/125000)⟩, ⟨169, true, (72839/500000)⟩, ⟨189, true, (30159/100000)⟩, ⟨179, true, (11559/100000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨128, false, (417259652733/500000000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨13, false, (509878863/781250000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3218975121/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 19, 20, 21, 22, 23, 25, 26, 29, 30, 33, 34, 37, 52, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [31, 9, 23, 11, 27, 26, 22], ⟨127, true, (231883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [33, 45, 19, 20, 26, 52, 6], ⟨367, true, (53787/500000)⟩⟩, ⟨.polynomial 52, [0, 47], ⟨35, true, (22107/31250)⟩⟩, ⟨.polynomial 53, [57, 4], ⟨124, true, (370993/500000)⟩⟩, ⟨.polynomial 54, [58, 13], ⟨249, true, (706457/1000000)⟩⟩, ⟨.polynomial 55, [59, 14], ⟨289, true, (706457/1000000)⟩⟩, ⟨.polynomial 59, [68, 8, 53], ⟨14, true, (341551/1000000)⟩⟩, ⟨.polynomial 61, [66, 14, 28], ⟨239, true, (370297/1000000)⟩⟩]
def state65 : List Endpoint := [⟨239, true, (370297/1000000)⟩, ⟨14, true, (341551/1000000)⟩, ⟨289, true, (706457/1000000)⟩, ⟨249, true, (706457/1000000)⟩, ⟨124, true, (370993/500000)⟩, ⟨35, true, (22107/31250)⟩, ⟨367, true, (53787/500000)⟩, ⟨127, true, (231883/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 1, [65, 64, 11], ⟨245, true, (211201/500000)⟩⟩, ⟨.polynomial 2, [47, 8, 56], ⟨247, false, (549687/1000000)⟩⟩, ⟨.polynomial 62, [67, 64, 21], ⟨247, true, (41213/125000)⟩⟩, ⟨.polynomial 64, [66, 31, 11], ⟨259, true, (193667/500000)⟩⟩, ⟨.polynomial 65, [66, 18, 22], ⟨278, true, (69481/200000)⟩⟩, ⟨.polynomial 66, [17, 63, 56], ⟨389, true, (391083/1000000)⟩⟩, ⟨.polynomial 68, [59, 14, 23], ⟨569, true, (328037/1000000)⟩⟩, ⟨.polynomial 92, [32, 37, 80, 10, 53], ⟨29, true, (118771/1000000)⟩⟩]
def state66 : List Endpoint := [⟨29, true, (118771/1000000)⟩, ⟨569, true, (328037/1000000)⟩, ⟨389, true, (391083/1000000)⟩, ⟨278, true, (69481/200000)⟩, ⟨259, true, (193667/500000)⟩, ⟨247, true, (41213/125000)⟩, ⟨247, false, (549687/1000000)⟩, ⟨245, true, (211201/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 4, [32, 40, 74, 12, 51], ⟨234, true, (2148/15625)⟩⟩, ⟨.polynomial 70, [13, 71, 74, 16, 7], ⟨126, true, (82383/500000)⟩⟩, ⟨.polynomial 94, [75, 38, 13, 72, 8], ⟨269, true, (18449/125000)⟩⟩, ⟨.polynomial 85, [76, 13, 43, 0, 56], ⟨268, true, (96953/1000000)⟩⟩, ⟨.polynomial 8, [17, 71, 83, 72, 61], ⟨356, true, (43549/250000)⟩⟩, ⟨.polynomial 10, [4, 34, 17, 74, 33], ⟨248, true, (130439/1000000)⟩⟩, ⟨.polynomial 15, [11, 66, 9, 69, 36], ⟨478, true, (6967/50000)⟩⟩, ⟨.polynomial 93, [12, 53, 43, 70, 37], ⟨479, true, (11847/100000)⟩⟩]
def state67 : List Endpoint := [⟨479, true, (11847/100000)⟩, ⟨478, true, (6967/50000)⟩, ⟨248, true, (130439/1000000)⟩, ⟨356, true, (43549/250000)⟩, ⟨268, true, (96953/1000000)⟩, ⟨269, true, (18449/125000)⟩, ⟨126, true, (82383/500000)⟩, ⟨234, true, (2148/15625)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 17, [8, 53, 85, 18, 64], ⟨129, true, (116521/1000000)⟩⟩, ⟨.polynomial 19, [20, 71, 0, 73, 61], ⟨149, true, (51323/500000)⟩⟩, ⟨.polynomial 22, [22, 86, 39, 90, 4, 34, 61], ⟨46, true, (141691/1000000)⟩⟩, ⟨.polynomial 73, [81, 1, 36, 23, 8, 74, 42], ⟨279, true, (82981/500000)⟩⟩, ⟨.polynomial 74, [86, 4, 14, 17, 20, 5, 62], ⟨347, true, (27331/125000)⟩⟩, ⟨.polynomial 76, [20, 59, 77, 28, 17, 76, 66], ⟨157, true, (60731/500000)⟩⟩, ⟨.polynomial 87, [21, 73, 78, 17, 18, 7, 67], ⟨578, true, (143321/1000000)⟩⟩, ⟨.polynomial 36, [95, 4, 88], ⟨24, true, (327691/1000000)⟩⟩]
def state68 : List Endpoint := [⟨24, true, (327691/1000000)⟩, ⟨578, true, (143321/1000000)⟩, ⟨157, true, (60731/500000)⟩, ⟨347, true, (27331/125000)⟩, ⟨279, true, (82981/500000)⟩, ⟨46, true, (141691/1000000)⟩, ⟨149, true, (51323/500000)⟩, ⟨129, true, (116521/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨24, true, (327691/1000000)⟩, ⟨578, true, (143321/1000000)⟩, ⟨157, true, (60731/500000)⟩, ⟨347, true, (27331/125000)⟩, ⟨279, true, (82981/500000)⟩, ⟨129, true, (116521/1000000)⟩, ⟨479, true, (11847/100000)⟩, ⟨478, true, (6967/50000)⟩, ⟨248, true, (130439/1000000)⟩, ⟨356, true, (43549/250000)⟩, ⟨268, true, (96953/1000000)⟩, ⟨126, true, (82383/500000)⟩, ⟨569, true, (328037/1000000)⟩, ⟨389, true, (391083/1000000)⟩, ⟨247, true, (41213/125000)⟩, ⟨247, false, (549687/1000000)⟩, ⟨245, true, (211201/500000)⟩, ⟨14, true, (341551/1000000)⟩, ⟨289, true, (706457/1000000)⟩, ⟨249, true, (706457/1000000)⟩, ⟨124, true, (370993/500000)⟩, ⟨17, true, (155551/1000000)⟩, ⟨378, true, (205083/1000000)⟩, ⟨679, true, (106607/1000000)⟩, ⟨678, true, (78729/500000)⟩, ⟨467, true, (17963/125000)⟩, ⟨169, true, (72839/500000)⟩, ⟨189, true, (30159/100000)⟩, ⟨179, true, (11559/100000)⟩, ⟨469, false, (125479/200000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨349, false, (10261197023/12500000000)⟩, ⟨289, false, (876093/1000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨123, false, (8158014417/12500000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 17, 18, 21, 22, 23, 25, 26, 27, 28, 34, 36, 41, 42, 43, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 88, [35, 52, 11], ⟨146, false, (154201/250000)⟩⟩, ⟨.polynomial 79, [36, 15, 44], ⟨127, false, (225933/500000)⟩⟩, ⟨.polynomial 89, [51, 12, 26], ⟨278, true, (347411/1000000)⟩⟩, ⟨.polynomial 47, [46, 10, 43], ⟨148, true, (16267/50000)⟩⟩, ⟨.polynomial 81, [29, 10, 27], ⟨469, true, (368781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [43, 15, 60, 64, 22, 25, 1], ⟨146, true, (403047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [44, 16, 61, 65, 63, 20, 13], ⟨467, true, (143731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [43, 54, 18, 61, 4, 29, 47], ⟨678, true, (157549/1000000)⟩⟩]
def state69 : List Endpoint := [⟨678, true, (157549/1000000)⟩, ⟨467, true, (143731/1000000)⟩, ⟨146, true, (403047/1000000)⟩, ⟨469, true, (368781/1000000)⟩, ⟨148, true, (16267/50000)⟩, ⟨278, true, (347411/1000000)⟩, ⟨127, false, (225933/500000)⟩, ⟨146, false, (154201/250000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 55, 19, 62, 12, 54, 36], ⟨679, true, (21323/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [45, 56, 20, 63, 27, 22, 36], ⟨689, true, (95469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [25, 3, 59, 62, 70, 27, 31], ⟨16, true, (72817/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [26, 4, 60, 63, 30, 15], ⟨269, true, (73801/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [46, 7, 0, 64, 20, 30], ⟨268, true, (12121/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [47, 8, 1, 65, 66, 61, 26], ⟨368, true, (62321/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [46, 4, 2, 1, 30, 59, 58], ⟨456, true, (236581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 21, 61, 18, 62, 9, 41], ⟨167, true, (35539/250000)⟩⟩]
def state70 : List Endpoint := [⟨167, true, (35539/250000)⟩, ⟨456, true, (236581/1000000)⟩, ⟨368, true, (62321/500000)⟩, ⟨268, true, (12121/125000)⟩, ⟨269, true, (73801/500000)⟩, ⟨16, true, (72817/500000)⟩, ⟨689, true, (95469/250000)⟩, ⟨679, true, (21323/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [15, 0, 9, 59, 60, 58, 28], ⟨579, true, (64219/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [46, 8, 23, 10, 37, 28, 22], ⟨127, true, (115959/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 58, 19, 20, 27, 65, 4], ⟨367, true, (5379/50000)⟩⟩, ⟨.polynomial 52, [0, 60], ⟨35, true, (70743/100000)⟩⟩, ⟨.polynomial 53, [69, 4], ⟨124, true, (371003/500000)⟩⟩, ⟨.polynomial 54, [70, 12], ⟨249, true, (141293/200000)⟩⟩, ⟨.polynomial 55, [71, 13], ⟨289, true, (141293/200000)⟩⟩, ⟨.polynomial 57, [81, 12, 70], ⟨13, true, (165817/500000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (165817/500000)⟩, ⟨289, true, (141293/200000)⟩, ⟨249, true, (141293/200000)⟩, ⟨124, true, (371003/500000)⟩, ⟨35, true, (70743/100000)⟩, ⟨367, true, (5379/50000)⟩, ⟨127, true, (115959/500000)⟩, ⟨579, true, (64219/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨13, true, (165817/500000)⟩, ⟨289, true, (141293/200000)⟩, ⟨249, true, (141293/200000)⟩, ⟨124, true, (371003/500000)⟩, ⟨35, true, (70743/100000)⟩, ⟨127, true, (115959/500000)⟩, ⟨579, true, (64219/500000)⟩, ⟨456, true, (236581/1000000)⟩, ⟨368, true, (62321/500000)⟩, ⟨268, true, (12121/125000)⟩, ⟨679, true, (21323/200000)⟩, ⟨678, true, (157549/1000000)⟩, ⟨467, true, (143731/1000000)⟩, ⟨127, false, (225933/500000)⟩, ⟨146, false, (154201/250000)⟩, ⟨24, true, (327691/1000000)⟩, ⟨279, true, (82981/500000)⟩, ⟨129, true, (116521/1000000)⟩, ⟨248, true, (130439/1000000)⟩, ⟨189, true, (30159/100000)⟩, ⟨179, true, (11559/100000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨259, false, (745637/1000000)⟩, ⟨249, false, (876093/1000000)⟩, ⟨124, false, (109321158681/125000000000)⟩, ⟨89, false, (17425184357/20000000000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 15, 16, 17, 22, 23, 24, 28, 29, 32, 51, 52, 54, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 58, [42, 39, 8], ⟨38, true, (155321/500000)⟩⟩, ⟨.polynomial 1, [38, 37, 8], ⟨245, true, (422581/1000000)⟩⟩, ⟨.polynomial 2, [26, 7, 32], ⟨247, false, (137413/250000)⟩⟩, ⟨.polynomial 62, [40, 37, 15], ⟨247, true, (329731/1000000)⟩⟩, ⟨.polynomial 64, [39, 20, 10], ⟨259, true, (1937/5000)⟩⟩, ⟨.polynomial 65, [39, 14, 16], ⟨278, true, (347517/1000000)⟩⟩, ⟨.polynomial 92, [21, 23, 50, 8, 30], ⟨29, true, (118783/1000000)⟩⟩, ⟨.polynomial 70, [10, 41, 44, 12, 4], ⟨126, true, (32957/200000)⟩⟩]
def state72 : List Endpoint := [⟨126, true, (32957/200000)⟩, ⟨29, true, (118783/1000000)⟩, ⟨278, true, (347517/1000000)⟩, ⟨259, true, (1937/5000)⟩, ⟨247, true, (329731/1000000)⟩, ⟨247, false, (137413/250000)⟩, ⟨245, true, (422581/1000000)⟩, ⟨38, true, (155321/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 94, [45, 24, 10, 42, 5], ⟨269, true, (36903/250000)⟩⟩, ⟨.polynomial 85, [46, 10, 27, 0, 32], ⟨268, true, (9697/100000)⟩⟩, ⟨.polynomial 15, [6, 38, 4, 40, 23], ⟨478, true, (69693/500000)⟩⟩, ⟨.polynomial 17, [4, 30, 51, 12, 36], ⟨129, true, (58263/500000)⟩⟩, ⟨.polynomial 19, [14, 41, 0, 43, 34], ⟨149, true, (12831/125000)⟩⟩, ⟨.polynomial 73, [47, 0, 23, 16, 4, 43, 27], ⟨279, true, (165989/1000000)⟩⟩, ⟨.polynomial 76, [12, 34, 45, 19, 9, 44, 37], ⟨157, true, (121497/1000000)⟩⟩, ⟨.polynomial 87, [13, 42, 46, 9, 10, 4, 38], ⟨578, true, (143383/1000000)⟩⟩]
def state73 : List Endpoint := [⟨578, true, (143383/1000000)⟩, ⟨157, true, (121497/1000000)⟩, ⟨279, true, (165989/1000000)⟩, ⟨149, true, (12831/125000)⟩, ⟨129, true, (58263/500000)⟩, ⟨478, true, (69693/500000)⟩, ⟨268, true, (9697/100000)⟩, ⟨269, true, (36903/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨578, true, (143383/1000000)⟩, ⟨157, true, (121497/1000000)⟩, ⟨279, true, (165989/1000000)⟩, ⟨478, true, (69693/500000)⟩, ⟨268, true, (9697/100000)⟩, ⟨126, true, (32957/200000)⟩, ⟨247, true, (329731/1000000)⟩, ⟨247, false, (137413/250000)⟩, ⟨38, true, (155321/500000)⟩, ⟨13, true, (165817/500000)⟩, ⟨289, true, (141293/200000)⟩, ⟨249, true, (141293/200000)⟩, ⟨124, true, (371003/500000)⟩, ⟨35, true, (70743/100000)⟩, ⟨579, true, (64219/500000)⟩, ⟨158, false, (48842887309/62500000000)⟩, ⟨28, false, (64858411957/125000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 5, 6, 8, 12, 13, 15, 16, 17, 18, 19, 20, 22, 37, 42, 44, 46, 48, 49, 50, 51, 53, 54, 55, 57, 59] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 39, [24, 5, 19], ⟨123, true, (70157/200000)⟩⟩, ⟨.polynomial 43, [23, 3, 15], ⟨259, true, (387427/1000000)⟩⟩, ⟨.polynomial 47, [20, 5, 19], ⟨148, true, (162693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [19, 7, 28, 30, 29, 9, 6], ⟨467, true, (2246/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [11, 0, 25, 27, 15, 6], ⟨269, true, (147617/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [20, 22, 5, 6, 18, 14, 13], ⟨37, true, (22607/62500)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (22607/62500)⟩, ⟨269, true, (147617/1000000)⟩, ⟨467, true, (2246/15625)⟩, ⟨148, true, (162693/500000)⟩, ⟨259, true, (387427/1000000)⟩, ⟨123, true, (70157/200000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-155321/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-70743/100000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-165817/500000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-70157/200000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-141293/200000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-371003/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-387427/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-162693/500000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-147617/1000000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-165989/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-22607/62500),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (155321/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((155321/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (70743/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((70743/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (165817/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((165817/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (70157/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((70157/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (141293/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((141293/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (371003/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((371003/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (387427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((387427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨148, true, (162693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((162693/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (147617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((147617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (165989/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((165989/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (22607/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((22607/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((124873/1000000),(493477/1000000)), ((61979/500000),(468049/1000000)), ((110001/200000),(434349/500000)), ((424631/1000000),(434349/500000)), ((255687/500000),(434349/500000)), ((630379/1000000),(875127/1000000)), ((67891/250000),(638481/1000000)), ((124873/1000000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((207603/250000),1), ((80293/500000),(272277/500000)), ((61979/500000),(240723/500000)), ((403209/500000),1)]

def box0 : Box := [((1559/12500),(123473/250000)), ((123907/1000000),(58597/125000)), ((548827/1000000),(108693/125000)), ((106153/250000),(108693/125000)), ((255667/500000),(108693/125000)), ((31473/50000),(10941/12500)), ((13559/50000),(319707/500000)), ((1559/12500),(434643/1000000)), ((5783/20000),(68937/100000)), ((27529/62500),(780833/1000000)), ((207593/250000),1), ((158369/1000000),(273159/500000)), ((123907/1000000),(483447/1000000)), ((806381/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(158369/1000000)⟩, ⟨1,2,true,(548827/1000000)⟩, ⟨2,0,false,(123473/250000)⟩, ⟨3,1,false,(58597/125000)⟩, ⟨4,10,true,(207593/250000)⟩, ⟨4,13,true,(806381/1000000)⟩, ⟨5,5,true,(31473/50000)⟩, ⟨6,4,true,(255667/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((1559/12500),(123473/250000)), ((123907/1000000),(58597/125000)), ((548827/1000000),(869231/1000000)), ((106153/250000),(108693/125000)), ((255667/500000),(108693/125000)), ((31473/50000),(10941/12500)), ((67881/250000),(127813/200000)), ((124777/1000000),(434643/1000000)), ((36237/125000),(68937/100000)), ((27529/62500),(390309/500000)), ((207593/250000),1), ((158369/1000000),(545131/1000000)), ((123907/1000000),(482117/1000000)), ((806381/1000000),1)]
def cutGroup1 : List Cut := [⟨6,12,false,(482117/1000000)⟩, ⟨7,2,false,(869231/1000000)⟩, ⟨8,11,false,(545131/1000000)⟩, ⟨9,7,true,(124777/1000000)⟩, ⟨10,6,false,(127813/200000)⟩, ⟨11,6,true,(67881/250000)⟩, ⟨12,8,true,(36237/125000)⟩, ⟨13,9,false,(390309/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((124777/1000000),(123473/250000)), ((61963/500000),(58597/125000)), ((548827/1000000),(869231/1000000)), ((106153/250000),(108693/125000)), ((255667/500000),(869231/1000000)), ((31473/50000),(875223/1000000)), ((67881/250000),(127813/200000)), ((124777/1000000),(216819/500000)), ((36237/125000),(688623/1000000)), ((88387/200000),(390309/500000)), ((207593/250000),1), ((158369/1000000),(545131/1000000)), ((61963/500000),(482117/1000000)), ((806381/1000000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(216819/500000)⟩, ⟨15,9,true,(88387/200000)⟩, ⟨16,8,false,(688623/1000000)⟩, ⟨17,4,false,(869231/1000000)⟩, ⟨18,0,true,(124777/1000000)⟩, ⟨19,5,false,(875223/1000000)⟩, ⟨20,12,true,(61963/500000)⟩, ⟨21,1,true,(61963/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124777/1000000),(246849/500000)), ((61963/500000),(468437/1000000)), ((274767/500000),(869231/1000000)), ((106153/250000),(869231/1000000)), ((255667/500000),(869231/1000000)), ((629889/1000000),(875223/1000000)), ((67881/250000),(127813/200000)), ((124777/1000000),(216819/500000)), ((36237/125000),(688623/1000000)), ((88387/200000),(390309/500000)), ((830391/1000000),1), ((79999/500000),(545131/1000000)), ((61963/500000),(482117/1000000)), ((403199/500000),1)]
def cutGroup3 : List Cut := [⟨22,3,false,(869231/1000000)⟩, ⟨0,11,true,(79999/500000)⟩, ⟨1,2,true,(274767/500000)⟩, ⟨2,0,false,(246849/500000)⟩, ⟨3,1,false,(468437/1000000)⟩, ⟨4,10,true,(830391/1000000)⟩, ⟨4,13,true,(403199/500000)⟩, ⟨5,5,true,(629889/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124777/1000000),(246849/500000)), ((61963/500000),(468437/1000000)), ((274767/500000),(868873/1000000)), ((106153/250000),(869231/1000000)), ((511353/1000000),(869231/1000000)), ((629889/1000000),(875223/1000000)), ((271543/1000000),(15967/25000)), ((124841/1000000),(216819/500000)), ((57983/200000),(688623/1000000)), ((88387/200000),(390309/500000)), ((830391/1000000),1), ((79999/500000),(272431/500000)), ((61963/500000),(120451/250000)), ((403199/500000),1)]
def cutGroup4 : List Cut := [⟨6,4,true,(511353/1000000)⟩, ⟨6,12,false,(120451/250000)⟩, ⟨7,2,false,(868873/1000000)⟩, ⟨8,11,false,(272431/500000)⟩, ⟨9,7,true,(124841/1000000)⟩, ⟨10,6,false,(15967/25000)⟩, ⟨11,6,true,(271543/1000000)⟩, ⟨12,8,true,(57983/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124841/1000000),(246849/500000)), ((61963/500000),(468437/1000000)), ((274767/500000),(868873/1000000)), ((106153/250000),(869231/1000000)), ((511353/1000000),(868873/1000000)), ((629889/1000000),(875159/1000000)), ((271543/1000000),(15967/25000)), ((124841/1000000),(13543/31250)), ((57983/200000),(172063/250000)), ((88437/200000),(390243/500000)), ((830391/1000000),1), ((79999/500000),(272431/500000)), ((123947/1000000),(120451/250000)), ((403199/500000),1)]
def cutGroup5 : List Cut := [⟨13,9,false,(390243/500000)⟩, ⟨14,7,false,(13543/31250)⟩, ⟨15,9,true,(88437/200000)⟩, ⟨16,8,false,(172063/250000)⟩, ⟨17,4,false,(868873/1000000)⟩, ⟨18,0,true,(124841/1000000)⟩, ⟨19,5,false,(875159/1000000)⟩, ⟨20,12,true,(123947/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124841/1000000),(493477/1000000)), ((123947/1000000),(468049/1000000)), ((110001/200000),(868873/1000000)), ((424631/1000000),(868873/1000000)), ((511353/1000000),(868873/1000000)), ((629889/1000000),(875159/1000000)), ((271543/1000000),(15967/25000)), ((124841/1000000),(13543/31250)), ((57983/200000),(172063/250000)), ((88437/200000),(390243/500000)), ((207603/250000),1), ((80293/500000),(272431/500000)), ((123947/1000000),(120451/250000)), ((403199/500000),1)]
def cutGroup6 : List Cut := [⟨21,1,true,(123947/1000000)⟩, ⟨22,3,false,(868873/1000000)⟩, ⟨23,3,true,(424631/1000000)⟩, ⟨0,11,true,(80293/500000)⟩, ⟨1,2,true,(110001/200000)⟩, ⟨2,0,false,(493477/1000000)⟩, ⟨3,1,false,(468049/1000000)⟩, ⟨4,10,true,(207603/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((124841/1000000),(493477/1000000)), ((123947/1000000),(468049/1000000)), ((110001/200000),(434349/500000)), ((424631/1000000),(868873/1000000)), ((255687/500000),(868873/1000000)), ((630379/1000000),(875159/1000000)), ((271543/1000000),(638481/1000000)), ((124873/1000000),(13543/31250)), ((57983/200000),(172063/250000)), ((88437/200000),(390243/500000)), ((207603/250000),1), ((80293/500000),(272277/500000)), ((123947/1000000),(240723/500000)), ((403209/500000),1)]
def cutGroup7 : List Cut := [⟨4,13,true,(403209/500000)⟩, ⟨5,5,true,(630379/1000000)⟩, ⟨6,4,true,(255687/500000)⟩, ⟨6,12,false,(240723/500000)⟩, ⟨7,2,false,(434349/500000)⟩, ⟨8,11,false,(272277/500000)⟩, ⟨9,7,true,(124873/1000000)⟩, ⟨10,6,false,(638481/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124873/1000000),(493477/1000000)), ((123947/1000000),(468049/1000000)), ((110001/200000),(434349/500000)), ((424631/1000000),(868873/1000000)), ((255687/500000),(434349/500000)), ((630379/1000000),(875159/1000000)), ((67891/250000),(638481/1000000)), ((124873/1000000),(433089/1000000)), ((18121/62500),(687827/1000000)), ((110579/250000),(780337/1000000)), ((207603/250000),1), ((80293/500000),(272277/500000)), ((123947/1000000),(240723/500000)), ((403209/500000),1)]
def cutGroup8 : List Cut := [⟨11,6,true,(67891/250000)⟩, ⟨12,8,true,(18121/62500)⟩, ⟨13,9,false,(780337/1000000)⟩, ⟨14,7,false,(433089/1000000)⟩, ⟨15,9,true,(110579/250000)⟩, ⟨16,8,false,(687827/1000000)⟩, ⟨17,4,false,(434349/500000)⟩, ⟨18,0,true,(124873/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨19,5,false,(875127/1000000)⟩, ⟨20,12,true,(61979/500000)⟩, ⟨21,1,true,(61979/500000)⟩, ⟨22,3,false,(434349/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact coordinate_bounds p hbox hs hstate74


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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpmpppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmmpmpppmpmp
