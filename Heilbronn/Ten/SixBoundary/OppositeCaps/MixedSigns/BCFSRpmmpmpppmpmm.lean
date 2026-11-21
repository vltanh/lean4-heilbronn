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

/-! The scalar contradiction of the BC/FS route Rpmmpmpppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,8) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht7 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨139, false, (647162887403/1000000000000)⟩, ⟨359, false, (149571/200000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149571/200000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨235, false, (149571/200000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨15, false, (13097013183/20000000000)⟩, ⟨48, false, (362189/500000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (1266936877/12500000000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17860315733/40000000000)⟩, ⟨345, true, (25673/200000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (348321207881/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (81273625011/500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpmpppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (133713715541/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((133713715541/200000000000))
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
    cap_seed hs (4,8,9) false (66997918069/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((66997918069/100000000000))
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
    cap_seed hs (3,1,9) false (647162887403/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((647162887403/1000000000000))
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
    cap_seed hs (2,4,8) false (15867862279/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((15867862279/25000000000))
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
    cap_seed hs (0,5,8) false (432088423201/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((432088423201/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (13097013183/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((13097013183/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (362189/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((362189/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (75129/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((75129/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (164954289037/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((164954289037/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (81273625011/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmpppmpm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-81273625011/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 8 9
def clause : Clause := [[(-1,[248, 39]), (-1,[489, 23]), (1,[289, 34]), (-1,[249, 38])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 4 1 8
def clause : Clause := [[(-1,[124, 368]), (-1,[148, 236]), (1,[128, 346]), (-1,[248, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(-1,[24, 178]), (1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨9,2,1,7,8⟩
def clause : Clause := [[(-1,[129, 789]), (1,[279, 189]), (-1,[289, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(1,[34, 168]), (-1,[348, 16]), (-1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 1 7 0 3 4 8
def clause : Clause := [[(-1,[34, 178]), (-1,[348, 17]), (1,[48, 137]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 6 9 0 3 4 8
def clause : Clause := [[(1,[34, 689]), (-1,[348, 69]), (-1,[48, 369]), (-1,[38, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (4,8,3,6,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨1,2,3,7,9⟩
def clause : Clause := [[(-1,[123, 179]), (1,[127, 139]), (-1,[129, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C115

namespace C116
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (-1,[278, 579]), (1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨9,2,3,1,7⟩
def clause : Clause := [[(-1,[239, 179]), (-1,[129, 379]), (1,[279, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨2,0,4,6,7⟩
def clause : Clause := [[(-1,[24, 267]), (1,[26, 247]), (-1,[27, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C131

namespace C132
def rel : Relation := Relation.supportPent (6,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,2,1,8,9⟩
def clause : Clause := [[(-1,[127, 789]), (-1,[278, 179]), (1,[279, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [[(-1,[456, 179]), (-1,[569, 147]), (1,[469, 157]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(1,[26, 467]), (-1,[46, 267]), (-1,[67, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,1,6,8,9⟩
def clause : Clause := [[(-1,[167, 789]), (1,[178, 679]), (-1,[179, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,6,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    signed_clause hs C115.terms (by
      have h := p.upper_area.1
      norm_num [C115.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [28, 90, 83], ⟨356, false, (99927/200000)⟩⟩, ⟨.polynomial 1, [72, 67, 50], ⟨245, true, (143677/500000)⟩⟩, ⟨.polynomial 2, [94, 82, 93, 83, 27], ⟨15, true, (54857/500000)⟩⟩, ⟨.polynomial 3, [100, 65, 98, 71, 18], ⟨29, true, (51699/500000)⟩⟩, ⟨.polynomial 4, [80, 73, 78, 76, 14], ⟨234, true, (108277/1000000)⟩⟩, ⟨.polynomial 5, [77, 71, 76, 72, 21], ⟨126, true, (70243/500000)⟩⟩, ⟨.polynomial 6, [77, 69, 74, 72, 22], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [99, 63, 95, 65, 36], ⟨358, true, (24367/200000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (24367/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (70243/500000)⟩, ⟨234, true, (108277/1000000)⟩, ⟨29, true, (51699/500000)⟩, ⟨15, true, (54857/500000)⟩, ⟨245, true, (143677/500000)⟩, ⟨356, false, (99927/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [100, 61, 98, 63, 35], ⟨356, true, (85193/500000)⟩⟩, ⟨.polynomial 9, [100, 1, 97, 64, 37], ⟨138, true, (100443/500000)⟩⟩, ⟨.polynomial 10, [5, 52, 78, 66, 17], ⟨248, true, (115177/1000000)⟩⟩, ⟨.polynomial 11, [81, 55, 79, 57, 26], ⟨479, true, (51699/500000)⟩⟩, ⟨.polynomial 12, [104, 51, 9, 66, 18], ⟨59, true, (21833/200000)⟩⟩, ⟨.polynomial 13, [108, 57, 93, 85, 36], ⟨129, true, (4871/50000)⟩⟩, ⟨.polynomial 14, [105, 53, 94, 69, 18], ⟨15, true, (112773/1000000)⟩⟩, ⟨.polynomial 14, [106, 54, 95, 70, 36], ⟨139, true, (111449/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (111449/1000000)⟩, ⟨15, true, (112773/1000000)⟩, ⟨129, true, (4871/50000)⟩, ⟨59, true, (21833/200000)⟩, ⟨479, true, (51699/500000)⟩, ⟨248, true, (115177/1000000)⟩, ⟨138, true, (100443/500000)⟩, ⟨356, true, (85193/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [106, 57, 99, 69, 15], ⟨16, true, (103863/1000000)⟩⟩, ⟨.polynomial 16, [105, 59, 94, 73, 39], ⟨389, true, (128327/1000000)⟩⟩, ⟨.polynomial 17, [86, 57, 4, 65, 29], ⟨149, true, (98417/1000000)⟩⟩, ⟨.polynomial 18, [8, 106, 61, 117, 87, 107, 48], ⟨289, true, (305581/1000000)⟩⟩, ⟨.polynomial 19, [71, 7, 53, 112, 2, 102, 40], ⟨379, true, (25061/250000)⟩⟩, ⟨.polynomial 20, [93, 99, 66, 115, 10, 4, 31], ⟨46, true, (122591/1000000)⟩⟩, ⟨.polynomial 21, [57, 17, 1, 94, 6, 92, 35], ⟨137, true, (15797/125000)⟩⟩, ⟨.polynomial 22, [56, 95, 57, 93, 58, 12, 36], ⟨178, true, (14437/125000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (14437/125000)⟩, ⟨137, true, (15797/125000)⟩, ⟨46, true, (122591/1000000)⟩, ⟨379, true, (25061/250000)⟩, ⟨289, true, (305581/1000000)⟩, ⟨149, true, (98417/1000000)⟩, ⟨389, true, (128327/1000000)⟩, ⟨16, true, (103863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [115, 90, 77, 120, 114, 91, 43], ⟨16, true, (56353/500000)⟩⟩, ⟨.polynomial 24, [58, 23, 67, 90, 13, 89, 36], ⟨478, true, (109003/1000000)⟩⟩, ⟨.polynomial 25, [24, 79, 92, 83, 97, 81, 44], ⟨456, true, (88023/500000)⟩⟩, ⟨.polynomial 26, [98, 4, 88, 84, 97, 80, 45], ⟨467, true, (120981/1000000)⟩⟩, ⟨.polynomial 27, [100, 80, 73, 103, 17, 81, 38], ⟨346, true, (60547/500000)⟩⟩, ⟨.polynomial 28, [10, 104, 15, 0, 97, 82, 44], ⟨369, true, (12211/125000)⟩⟩, ⟨.polynomial 29, [126, 9, 95, 117, 112, 103, 35], ⟨27, true, (26697/250000)⟩⟩, ⟨.polynomial 30, [96, 76, 90, 81, 95, 77, 46], ⟨578, true, (49791/500000)⟩⟩]
def state3 : List Endpoint := [⟨578, true, (49791/500000)⟩, ⟨27, true, (26697/250000)⟩, ⟨369, true, (12211/125000)⟩, ⟨346, true, (60547/500000)⟩, ⟨467, true, (120981/1000000)⟩, ⟨456, true, (88023/500000)⟩, ⟨478, true, (109003/1000000)⟩, ⟨16, true, (56353/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [91, 13, 65, 104, 12, 78, 35], ⟨279, true, (33197/200000)⟩⟩, ⟨.polynomial 32, [105, 111, 119, 93, 128, 76, 65], ⟨168, true, (146091/1000000)⟩⟩, ⟨.polynomial 33, [102, 112, 118, 94, 30, 77, 66], ⟨689, true, (36879/250000)⟩⟩, ⟨.polynomial 34, [132, 11, 121, 94, 130, 9, 50], ⟨78, true, (137349/1000000)⟩⟩, ⟨.polynomial 35, [108, 69, 17, 95, 22, 10, 49], ⟨178, true, (29279/250000)⟩⟩, ⟨.polynomial 36, [129, 72, 22, 16, 128, 73, 43], ⟨79, true, (7299/62500)⟩⟩, ⟨.polynomial 37, [130, 71, 30, 0, 126, 74, 58], ⟨379, true, (4847/40000)⟩⟩, ⟨.polynomial 38, [111, 72, 85, 19, 109, 73, 41], ⟨127, true, (4437/25000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (4437/25000)⟩, ⟨379, true, (4847/40000)⟩, ⟨79, true, (7299/62500)⟩, ⟨178, true, (29279/250000)⟩, ⟨78, true, (137349/1000000)⟩, ⟨689, true, (36879/250000)⟩, ⟨168, true, (146091/1000000)⟩, ⟨279, true, (33197/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨127, true, (4437/25000)⟩, ⟨379, true, (4847/40000)⟩, ⟨79, true, (7299/62500)⟩, ⟨178, true, (29279/250000)⟩, ⟨78, true, (137349/1000000)⟩, ⟨689, true, (36879/250000)⟩, ⟨168, true, (146091/1000000)⟩, ⟨279, true, (33197/200000)⟩, ⟨578, true, (49791/500000)⟩, ⟨27, true, (26697/250000)⟩, ⟨369, true, (12211/125000)⟩, ⟨467, true, (120981/1000000)⟩, ⟨456, true, (88023/500000)⟩, ⟨478, true, (109003/1000000)⟩, ⟨16, true, (56353/500000)⟩, ⟨46, true, (122591/1000000)⟩, ⟨149, true, (98417/1000000)⟩, ⟨139, true, (111449/1000000)⟩, ⟨129, true, (4871/50000)⟩, ⟨479, true, (51699/500000)⟩, ⟨248, true, (115177/1000000)⟩, ⟨138, true, (100443/500000)⟩, ⟨356, true, (85193/500000)⟩, ⟨358, true, (24367/200000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨126, true, (70243/500000)⟩, ⟨29, true, (51699/500000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨359, false, (149571/200000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (149571/200000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨235, false, (149571/200000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨15, false, (13097013183/20000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17860315733/40000000000)⟩, ⟨345, true, (25673/200000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 21, 24, 26, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 86, 87, 88, 90, 93, 95, 96, 97, 98, 99, 100, 101, 105, 106, 108, 111, 112, 114, 115, 118, 119, 120, 122, 123, 125, 126, 128, 129, 130, 132, 133, 134, 135, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [95, 15, 79], ⟨24, true, (308591/1000000)⟩⟩, ⟨.polynomial 40, [10, 87, 77], ⟨25, true, (73197/250000)⟩⟩, ⟨.polynomial 41, [94, 16, 70], ⟨13, true, (149353/500000)⟩⟩, ⟨.polynomial 42, [91, 5, 22], ⟨49, true, (156591/500000)⟩⟩, ⟨.polynomial 43, [90, 8, 12], ⟨58, true, (329931/1000000)⟩⟩, ⟨.polynomial 44, [87, 82, 27], ⟨235, true, (178193/500000)⟩⟩, ⟨.polynomial 45, [88, 31, 74], ⟨123, true, (163243/500000)⟩⟩, ⟨.polynomial 46, [89, 31, 17], ⟨239, true, (321831/1000000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (321831/1000000)⟩, ⟨123, true, (163243/500000)⟩, ⟨235, true, (178193/500000)⟩, ⟨58, true, (329931/1000000)⟩, ⟨49, true, (156591/500000)⟩, ⟨13, true, (149353/500000)⟩, ⟨25, true, (73197/250000)⟩, ⟨24, true, (308591/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [87, 85, 20], ⟨245, true, (181023/500000)⟩⟩, ⟨.polynomial 48, [88, 84, 20], ⟨247, true, (306981/1000000)⟩⟩, ⟨.polynomial 49, [86, 10, 73], ⟨125, true, (9087/25000)⟩⟩, ⟨.polynomial 50, [87, 18, 70], ⟨259, true, (70397/200000)⟩⟩, ⟨.polynomial 51, [37, 86, 18], ⟨128, true, (379577/1000000)⟩⟩, ⟨.polynomial 52, [77, 26, 16], ⟨148, true, (319119/1000000)⟩⟩, ⟨.polynomial 53, [27, 33, 72], ⟨489, true, (305401/1000000)⟩⟩, ⟨.polynomial 54, [78, 23, 18], ⟨158, true, (154849/500000)⟩⟩]
def state6 : List Endpoint := [⟨158, true, (154849/500000)⟩, ⟨489, true, (305401/1000000)⟩, ⟨148, true, (319119/1000000)⟩, ⟨128, true, (379577/1000000)⟩, ⟨259, true, (70397/200000)⟩, ⟨125, true, (9087/25000)⟩, ⟨247, true, (306981/1000000)⟩, ⟨245, true, (181023/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [4, 72], ⟨59, true, (23833/200000)⟩⟩, ⟨.polynomial 56, [11, 59], ⟨234, true, (14501/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [75, 97, 33, 113, 74, 67], ⟨56, false, (148257/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 98, 34, 114, 109, 100, 89], ⟨368, true, (11849/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [76, 96, 106, 29, 77, 62], ⟨247, false, (371/625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 97, 107, 30, 114, 15], ⟨357, true, (36091/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 96, 105, 117, 111, 102, 8], ⟨146, true, (179833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 97, 106, 118, 111, 13, 36], ⟨467, true, (66881/500000)⟩⟩]
def state7 : List Endpoint := [⟨467, true, (66881/500000)⟩, ⟨146, true, (179833/500000)⟩, ⟨357, true, (36091/250000)⟩, ⟨247, false, (371/625)⟩, ⟨368, true, (11849/100000)⟩, ⟨56, false, (148257/250000)⟩, ⟨234, true, (14501/125000)⟩, ⟨59, true, (23833/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 46, 111, 116, 109, 41, 86], ⟨169, true, (19781/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 3, 111, 116, 110, 42, 87], ⟨179, true, (11871/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [78, 94, 40, 118, 21, 49, 10], ⟨568, true, (178067/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [8, 88, 111, 113, 117, 50, 7], ⟨378, true, (72093/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [72, 96, 53, 110, 101, 0, 31], ⟨678, true, (145913/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 97, 54, 111, 36, 30, 3], ⟨679, true, (4427/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [73, 40, 54, 112, 126, 27, 115], ⟨16, true, (8067/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [73, 43, 108, 110, 111, 20], ⟨126, true, (142529/1000000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (142529/1000000)⟩, ⟨16, true, (8067/62500)⟩, ⟨679, true, (4427/40000)⟩, ⟨678, true, (145913/1000000)⟩, ⟨378, true, (72093/500000)⟩, ⟨568, true, (178067/1000000)⟩, ⟨179, true, (11871/125000)⟩, ⟨169, true, (19781/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [74, 44, 109, 111, 110, 20], ⟨269, true, (7049/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [75, 45, 110, 112, 74, 100], ⟨146, false, (9722/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [75, 98, 34, 24, 75], ⟨127, false, (14849/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [76, 99, 35, 25, 74, 53], ⟨279, false, (441577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [77, 100, 36, 26, 18, 107], ⟨347, true, (21119/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [78, 101, 37, 27, 30, 71], ⟨137, false, (87913/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [79, 102, 38, 28, 30, 71, 55], ⟨379, false, (93343/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [80, 103, 39, 29, 117, 55], ⟨479, true, (6767/62500)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (6767/62500)⟩, ⟨379, false, (93343/250000)⟩, ⟨137, false, (87913/200000)⟩, ⟨347, true, (21119/125000)⟩, ⟨279, false, (441577/1000000)⟩, ⟨127, false, (14849/31250)⟩, ⟨146, false, (9722/15625)⟩, ⟨269, true, (7049/50000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [81, 104, 40, 30, 28, 105, 102], ⟨579, true, (120521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [20, 17, 116, 120, 67, 37, 43], ⟨69, true, (69181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [75, 2, 43, 5, 39, 131, 127], ⟨17, true, (14747/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [76, 3, 44, 6, 111, 20, 18], ⟨167, true, (33373/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [75, 3, 45, 22, 114, 110, 29], ⟨478, true, (134001/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [11, 1, 21, 109, 110, 107, 105], ⟨579, true, (151/1250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [75, 104, 6, 1, 126, 33, 64], ⟨127, true, (225829/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [76, 105, 7, 2, 24, 53, 22], ⟨167, true, (71363/500000)⟩⟩]
def state10 : List Endpoint := [⟨167, true, (71363/500000)⟩, ⟨127, true, (225829/1000000)⟩, ⟨579, true, (151/1250)⟩, ⟨478, true, (134001/1000000)⟩, ⟨167, true, (33373/250000)⟩, ⟨17, true, (14747/100000)⟩, ⟨69, true, (69181/500000)⟩, ⟨579, true, (120521/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨167, true, (71363/500000)⟩, ⟨127, true, (225829/1000000)⟩, ⟨579, true, (151/1250)⟩, ⟨478, true, (134001/1000000)⟩, ⟨17, true, (14747/100000)⟩, ⟨69, true, (69181/500000)⟩, ⟨479, true, (6767/62500)⟩, ⟨379, false, (93343/250000)⟩, ⟨137, false, (87913/200000)⟩, ⟨279, false, (441577/1000000)⟩, ⟨127, false, (14849/31250)⟩, ⟨269, true, (7049/50000)⟩, ⟨126, true, (142529/1000000)⟩, ⟨16, true, (8067/62500)⟩, ⟨679, true, (4427/40000)⟩, ⟨678, true, (145913/1000000)⟩, ⟨568, true, (178067/1000000)⟩, ⟨179, true, (11871/125000)⟩, ⟨467, true, (66881/500000)⟩, ⟨368, true, (11849/100000)⟩, ⟨59, true, (23833/200000)⟩, ⟨245, true, (181023/500000)⟩, ⟨235, true, (178193/500000)⟩, ⟨13, true, (149353/500000)⟩, ⟨25, true, (73197/250000)⟩, ⟨24, true, (308591/1000000)⟩, ⟨379, true, (4847/40000)⟩, ⟨178, true, (29279/250000)⟩, ⟨689, true, (36879/250000)⟩, ⟨279, true, (33197/200000)⟩, ⟨578, true, (49791/500000)⟩, ⟨369, true, (12211/125000)⟩, ⟨149, true, (98417/1000000)⟩, ⟨139, true, (111449/1000000)⟩, ⟨129, true, (4871/50000)⟩, ⟨248, true, (115177/1000000)⟩, ⟨138, true, (100443/500000)⟩, ⟨356, true, (85193/500000)⟩, ⟨29, true, (51699/500000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨235, false, (149571/200000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨15, false, (13097013183/20000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17860315733/40000000000)⟩, ⟨345, true, (25673/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 24, 28, 31, 39, 42, 45, 46, 47, 49, 51, 53, 55, 56, 58, 64, 65, 66, 68, 69, 70, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 127, 129, 130, 131, 133, 134, 135, 136, 138, 140, 141, 142, 143, 144, 145] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [40, 27, 30, 71, 94, 23, 92], ⟨37, true, (342589/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [40, 69, 3, 31, 25, 96, 39], ⟨27, true, (161471/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,6, false⟩, [41, 70, 4, 32, 92, 89, 7], ⟨67, true, (125629/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 71, 5, 33, 79, 39, 36], ⟨137, true, (182459/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 72, 6, 34, 41, 23, 35], ⟨367, true, (111559/1000000)⟩⟩, ⟨.polynomial 57, [99, 66], ⟨58, true, (400363/1000000)⟩⟩, ⟨.polynomial 58, [1, 75], ⟨35, true, (711409/1000000)⟩⟩, ⟨.polynomial 59, [88, 7], ⟨124, true, (46411/62500)⟩⟩]
def state11 : List Endpoint := [⟨124, true, (46411/62500)⟩, ⟨35, true, (711409/1000000)⟩, ⟨58, true, (400363/1000000)⟩, ⟨367, true, (111559/1000000)⟩, ⟨137, true, (182459/1000000)⟩, ⟨67, true, (125629/1000000)⟩, ⟨27, true, (161471/1000000)⟩, ⟨37, true, (342589/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [89, 22], ⟨249, true, (28421/40000)⟩⟩, ⟨.polynomial 61, [7, 98, 91], ⟨25, true, (347471/1000000)⟩⟩, ⟨.polynomial 62, [103, 23, 85], ⟨13, true, (4923/15625)⟩⟩, ⟨.polynomial 63, [104, 98, 30], ⟨38, true, (30449/100000)⟩⟩, ⟨.polynomial 64, [103, 16, 84], ⟨14, true, (33347/100000)⟩⟩, ⟨.polynomial 65, [102, 10, 82], ⟨56, true, (311629/1000000)⟩⟩, ⟨.polynomial 66, [100, 26, 89], ⟨123, true, (328529/1000000)⟩⟩, ⟨.polynomial 67, [101, 96, 10], ⟨237, true, (297559/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (297559/1000000)⟩, ⟨123, true, (328529/1000000)⟩, ⟨56, true, (311629/1000000)⟩, ⟨14, true, (33347/100000)⟩, ⟨38, true, (30449/100000)⟩, ⟨13, true, (4923/15625)⟩, ⟨25, true, (347471/1000000)⟩, ⟨249, true, (28421/40000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [68, 17, 88], ⟨247, false, (3477/6250)⟩⟩, ⟨.polynomial 69, [101, 98, 35], ⟨247, true, (159881/500000)⟩⟩, ⟨.polynomial 70, [100, 19, 89], ⟨125, true, (411829/1000000)⟩⟩, ⟨.polynomial 71, [102, 99, 35], ⟨258, true, (364067/1000000)⟩⟩, ⟨.polynomial 72, [102, 49, 22], ⟨259, true, (75957/200000)⟩⟩, ⟨.polynomial 73, [102, 101, 36], ⟨278, true, (331913/1000000)⟩⟩, ⟨.polynomial 74, [102, 33, 50], ⟨289, true, (47687/125000)⟩⟩, ⟨.polynomial 75, [95, 26, 50], ⟨148, true, (344117/1000000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (344117/1000000)⟩, ⟨289, true, (47687/125000)⟩, ⟨278, true, (331913/1000000)⟩, ⟨259, true, (75957/200000)⟩, ⟨258, true, (364067/1000000)⟩, ⟨125, true, (411829/1000000)⟩, ⟨247, true, (159881/500000)⟩, ⟨247, false, (3477/6250)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 76, [27, 30, 92], ⟨489, true, (335273/1000000)⟩⟩, ⟨.polynomial 77, [96, 94, 25], ⟨156, true, (164363/500000)⟩⟩, ⟨.polynomial 78, [95, 28, 40], ⟨569, true, (12979/40000)⟩⟩, ⟨.polynomial 2, [20, 115, 16, 47, 87], ⟨15, true, (125739/1000000)⟩⟩, ⟨.polynomial 3, [53, 62, 125, 19, 80], ⟨29, true, (109857/1000000)⟩⟩, ⟨.polynomial 4, [14, 64, 114, 21, 76], ⟨234, true, (15989/125000)⟩⟩, ⟨.polynomial 6, [114, 9, 21, 113, 83], ⟨269, true, (73477/500000)⟩⟩, ⟨.polynomial 79, [23, 112, 115, 32, 14], ⟨126, true, (5059/31250)⟩⟩]
def state14 : List Endpoint := [⟨126, true, (5059/31250)⟩, ⟨269, true, (73477/500000)⟩, ⟨234, true, (15989/125000)⟩, ⟨29, true, (109857/1000000)⟩, ⟨15, true, (125739/1000000)⟩, ⟨569, true, (12979/40000)⟩, ⟨156, true, (164363/500000)⟩, ⟨489, true, (335273/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [25, 109, 20, 111, 96], ⟨358, true, (127773/1000000)⟩⟩, ⟨.polynomial 8, [26, 108, 126, 109, 95], ⟨356, true, (172859/1000000)⟩⟩, ⟨.polynomial 9, [23, 1, 22, 110, 97], ⟨138, true, (44573/200000)⟩⟩, ⟨.polynomial 10, [5, 10, 26, 112, 79], ⟨248, true, (66227/500000)⟩⟩, ⟨.polynomial 11, [18, 68, 27, 108, 88], ⟨479, true, (22293/200000)⟩⟩, ⟨.polynomial 80, [30, 119, 126, 59, 103], ⟨357, true, (146757/1000000)⟩⟩, ⟨.polynomial 13, [135, 70, 126, 30, 96], ⟨129, true, (13013/125000)⟩⟩, ⟨.polynomial 14, [28, 109, 127, 115, 96], ⟨139, true, (29143/250000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (29143/250000)⟩, ⟨129, true, (13013/125000)⟩, ⟨357, true, (146757/1000000)⟩, ⟨479, true, (22293/200000)⟩, ⟨248, true, (66227/500000)⟩, ⟨138, true, (44573/200000)⟩, ⟨356, true, (172859/1000000)⟩, ⟨358, true, (127773/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨139, true, (29143/250000)⟩, ⟨129, true, (13013/125000)⟩, ⟨357, true, (146757/1000000)⟩, ⟨479, true, (22293/200000)⟩, ⟨248, true, (66227/500000)⟩, ⟨138, true, (44573/200000)⟩, ⟨356, true, (172859/1000000)⟩, ⟨358, true, (127773/1000000)⟩, ⟨126, true, (5059/31250)⟩, ⟨269, true, (73477/500000)⟩, ⟨29, true, (109857/1000000)⟩, ⟨15, true, (125739/1000000)⟩, ⟨569, true, (12979/40000)⟩, ⟨156, true, (164363/500000)⟩, ⟨148, true, (344117/1000000)⟩, ⟨289, true, (47687/125000)⟩, ⟨278, true, (331913/1000000)⟩, ⟨259, true, (75957/200000)⟩, ⟨258, true, (364067/1000000)⟩, ⟨125, true, (411829/1000000)⟩, ⟨247, true, (159881/500000)⟩, ⟨247, false, (3477/6250)⟩, ⟨237, true, (297559/1000000)⟩, ⟨56, true, (311629/1000000)⟩, ⟨14, true, (33347/100000)⟩, ⟨38, true, (30449/100000)⟩, ⟨13, true, (4923/15625)⟩, ⟨25, true, (347471/1000000)⟩, ⟨249, true, (28421/40000)⟩, ⟨124, true, (46411/62500)⟩, ⟨35, true, (711409/1000000)⟩, ⟨58, true, (400363/1000000)⟩, ⟨137, true, (182459/1000000)⟩, ⟨67, true, (125629/1000000)⟩, ⟨27, true, (161471/1000000)⟩, ⟨37, true, (342589/1000000)⟩, ⟨127, true, (225829/1000000)⟩, ⟨579, true, (151/1250)⟩, ⟨17, true, (14747/100000)⟩, ⟨69, true, (69181/500000)⟩, ⟨379, false, (93343/250000)⟩, ⟨137, false, (87913/200000)⟩, ⟨279, false, (441577/1000000)⟩, ⟨127, false, (14849/31250)⟩, ⟨16, true, (8067/62500)⟩, ⟨179, true, (11871/125000)⟩, ⟨368, true, (11849/100000)⟩, ⟨245, true, (181023/500000)⟩, ⟨24, true, (308591/1000000)⟩, ⟨379, true, (4847/40000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨235, false, (149571/200000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨15, false, (13097013183/20000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (17860315733/40000000000)⟩, ⟨345, true, (25673/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 41, 42, 44, 45, 47, 48, 49, 50, 53, 57, 59, 61, 65, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 133, 135, 136, 137, 138] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [22, 82, 20, 32, 43], ⟨347, true, (181023/1000000)⟩⟩, ⟨.polynomial 82, [21, 80, 17, 4, 43], ⟨478, true, (151127/1000000)⟩⟩, ⟨.polynomial 17, [30, 83, 3, 85, 61], ⟨149, true, (101303/1000000)⟩⟩, ⟨.polynomial 83, [4, 82, 18, 48, 45], ⟨189, true, (103971/1000000)⟩⟩, ⟨.polynomial 84, [33, 29, 18, 109, 8, 30, 62], ⟨34, true, (71757/200000)⟩⟩, ⟨.polynomial 20, [34, 102, 19, 108, 9, 49, 63], ⟨46, true, (70693/500000)⟩⟩, ⟨.polynomial 22, [85, 35, 2, 26, 51, 10, 67], ⟨178, true, (131113/1000000)⟩⟩, ⟨.polynomial 23, [33, 100, 92, 34, 108, 26, 73], ⟨16, true, (33401/250000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (33401/250000)⟩, ⟨178, true, (131113/1000000)⟩, ⟨46, true, (70693/500000)⟩, ⟨34, true, (71757/200000)⟩, ⟨189, true, (103971/1000000)⟩, ⟨149, true, (101303/1000000)⟩, ⟨478, true, (151127/1000000)⟩, ⟨347, true, (181023/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 25, [55, 93, 101, 96, 102, 94, 73], ⟨456, true, (93327/500000)⟩⟩, ⟨.polynomial 26, [103, 41, 100, 97, 29, 94, 74], ⟨467, true, (67367/500000)⟩⟩, ⟨.polynomial 27, [39, 56, 24, 106, 14, 95, 68], ⟨346, true, (79159/500000)⟩⟩, ⟨.polynomial 28, [8, 107, 12, 0, 39, 96, 74], ⟨369, true, (105103/1000000)⟩⟩, ⟨.polynomial 85, [23, 61, 93, 47, 110, 14, 53], ⟨59, true, (69097/500000)⟩⟩, ⟨.polynomial 30, [105, 27, 29, 97, 31, 95, 76], ⟨578, true, (61591/500000)⟩⟩, ⟨.polynomial 31, [30, 11, 93, 43, 29, 96, 67], ⟨279, true, (95221/500000)⟩⟩, ⟨.polynomial 86, [22, 7, 46, 100, 40, 28, 89], ⟨168, true, (11071/62500)⟩⟩]
def state17 : List Endpoint := [⟨168, true, (11071/62500)⟩, ⟨279, true, (95221/500000)⟩, ⟨578, true, (61591/500000)⟩, ⟨59, true, (69097/500000)⟩, ⟨369, true, (105103/1000000)⟩, ⟨346, true, (79159/500000)⟩, ⟨467, true, (67367/500000)⟩, ⟨456, true, (93327/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 87, [63, 61, 99, 52, 33, 98, 77], ⟨157, true, (51759/500000)⟩⟩, ⟨.polynomial 88, [24, 56, 48, 5, 42, 29, 91], ⟨689, true, (45477/250000)⟩⟩, ⟨.polynomial 34, [66, 11, 42, 34, 122, 16, 81], ⟨78, true, (37753/200000)⟩⟩, ⟨.polynomial 35, [48, 98, 16, 35, 20, 17, 80], ⟨178, true, (16893/125000)⟩⟩, ⟨.polynomial 89, [15, 65, 44, 69, 46, 23, 76], ⟨79, true, (31369/250000)⟩⟩, ⟨.polynomial 90, [16, 100, 108, 0, 46, 24, 61], ⟨48, true, (211521/1000000)⟩⟩, ⟨.polynomial 36, [52, 67, 33, 71, 48, 59, 76], ⟨79, true, (4333/31250)⟩⟩, ⟨.polynomial 37, [53, 102, 30, 0, 48, 60, 90], ⟨379, true, (17453/125000)⟩⟩]
def state18 : List Endpoint := [⟨379, true, (17453/125000)⟩, ⟨79, true, (4333/31250)⟩, ⟨48, true, (211521/1000000)⟩, ⟨79, true, (31369/250000)⟩, ⟨178, true, (16893/125000)⟩, ⟨78, true, (37753/200000)⟩, ⟨689, true, (45477/250000)⟩, ⟨157, true, (51759/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [127, 18, 118], ⟨24, true, (163693/500000)⟩⟩, ⟨.polynomial 91, [126, 19, 14], ⟨34, true, (6136/15625)⟩⟩, ⟨.polynomial 41, [127, 18, 111], ⟨13, true, (79901/250000)⟩⟩, ⟨.polynomial 42, [127, 4, 30], ⟨49, true, (343121/1000000)⟩⟩, ⟨.polynomial 43, [127, 9, 14], ⟨58, true, (404947/1000000)⟩⟩, ⟨.polynomial 44, [125, 122, 35], ⟨235, true, (358859/1000000)⟩⟩, ⟨.polynomial 45, [126, 38, 115], ⟨123, true, (21743/62500)⟩⟩, ⟨.polynomial 46, [127, 40, 19], ⟨239, true, (345057/1000000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (345057/1000000)⟩, ⟨123, true, (21743/62500)⟩, ⟨235, true, (358859/1000000)⟩, ⟨58, true, (404947/1000000)⟩, ⟨49, true, (343121/1000000)⟩, ⟨13, true, (79901/250000)⟩, ⟨34, true, (6136/15625)⟩, ⟨24, true, (163693/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨239, true, (345057/1000000)⟩, ⟨123, true, (21743/62500)⟩, ⟨235, true, (358859/1000000)⟩, ⟨58, true, (404947/1000000)⟩, ⟨49, true, (343121/1000000)⟩, ⟨13, true, (79901/250000)⟩, ⟨34, true, (6136/15625)⟩, ⟨24, true, (163693/500000)⟩, ⟨379, true, (17453/125000)⟩, ⟨79, true, (4333/31250)⟩, ⟨48, true, (211521/1000000)⟩, ⟨178, true, (16893/125000)⟩, ⟨689, true, (45477/250000)⟩, ⟨157, true, (51759/500000)⟩, ⟨168, true, (11071/62500)⟩, ⟨279, true, (95221/500000)⟩, ⟨578, true, (61591/500000)⟩, ⟨59, true, (69097/500000)⟩, ⟨369, true, (105103/1000000)⟩, ⟨467, true, (67367/500000)⟩, ⟨456, true, (93327/500000)⟩, ⟨16, true, (33401/250000)⟩, ⟨46, true, (70693/500000)⟩, ⟨149, true, (101303/1000000)⟩, ⟨478, true, (151127/1000000)⟩, ⟨347, true, (181023/1000000)⟩, ⟨139, true, (29143/250000)⟩, ⟨129, true, (13013/125000)⟩, ⟨479, true, (22293/200000)⟩, ⟨248, true, (66227/500000)⟩, ⟨138, true, (44573/200000)⟩, ⟨356, true, (172859/1000000)⟩, ⟨358, true, (127773/1000000)⟩, ⟨126, true, (5059/31250)⟩, ⟨29, true, (109857/1000000)⟩, ⟨569, true, (12979/40000)⟩, ⟨278, true, (331913/1000000)⟩, ⟨247, false, (3477/6250)⟩, ⟨237, true, (297559/1000000)⟩, ⟨56, true, (311629/1000000)⟩, ⟨14, true, (33347/100000)⟩, ⟨38, true, (30449/100000)⟩, ⟨25, true, (347471/1000000)⟩, ⟨249, true, (28421/40000)⟩, ⟨124, true, (46411/62500)⟩, ⟨35, true, (711409/1000000)⟩, ⟨137, true, (182459/1000000)⟩, ⟨67, true, (125629/1000000)⟩, ⟨27, true, (161471/1000000)⟩, ⟨37, true, (342589/1000000)⟩, ⟨127, true, (225829/1000000)⟩, ⟨17, true, (14747/100000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨15, false, (13097013183/20000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 44, 48, 53, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [94, 93, 20], ⟨245, true, (186327/500000)⟩⟩, ⟨.polynomial 92, [66, 95, 34], ⟨146, false, (620261/1000000)⟩⟩, ⟨.polynomial 48, [96, 93, 21], ⟨247, true, (160367/500000)⟩⟩, ⟨.polynomial 51, [36, 93, 17], ⟨128, true, (54003/125000)⟩⟩, ⟨.polynomial 93, [29, 50, 87], ⟨134, true, (228241/500000)⟩⟩, ⟨.polynomial 52, [88, 29, 16], ⟨148, true, (379271/1000000)⟩⟩, ⟨.polynomial 53, [30, 34, 86], ⟨489, true, (44449/125000)⟩⟩, ⟨.polynomial 54, [20, 23, 18], ⟨158, true, (90461/250000)⟩⟩]
def state20 : List Endpoint := [⟨158, true, (90461/250000)⟩, ⟨489, true, (44449/125000)⟩, ⟨148, true, (379271/1000000)⟩, ⟨134, true, (228241/500000)⟩, ⟨128, true, (54003/125000)⟩, ⟨247, true, (160367/500000)⟩, ⟨146, false, (620261/1000000)⟩, ⟨245, true, (186327/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 94, [46, 45], ⟨234, true, (67871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [88, 103, 31, 112, 87, 80], ⟨56, false, (592659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 104, 32, 113, 51, 105, 98], ⟨368, true, (121983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [89, 103, 110, 59, 56, 13], ⟨357, true, (147097/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 102, 109, 115, 52, 56, 6], ⟨146, true, (207049/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 103, 110, 116, 113, 10, 37], ⟨467, true, (71833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [91, 104, 111, 117, 18, 57, 7], ⟨469, true, (410451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [92, 105, 112, 118, 66, 65, 26], ⟨167, true, (153401/1000000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (153401/1000000)⟩, ⟨469, true, (410451/1000000)⟩, ⟨467, true, (71833/500000)⟩, ⟨146, true, (207049/500000)⟩, ⟨357, true, (147097/1000000)⟩, ⟨368, true, (121983/1000000)⟩, ⟨56, false, (592659/1000000)⟩, ⟨234, true, (67871/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 47, 55, 117, 114, 42, 98], ⟨169, true, (101427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [92, 5, 116, 66, 115, 43, 99], ⟨179, true, (19103/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [92, 104, 39, 119, 21, 50, 10], ⟨568, true, (100189/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [9, 100, 66, 118, 60, 51, 8], ⟨378, true, (151849/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [87, 106, 53, 116, 56, 0, 31], ⟨678, true, (83609/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [88, 107, 54, 117, 36, 29, 3], ⟨679, true, (1199/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [87, 9, 55, 116, 87], ⟨126, false, (368051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [88, 10, 56, 117, 86, 50], ⟨269, false, (357439/1000000)⟩⟩]
def state22 : List Endpoint := [⟨269, false, (357439/1000000)⟩, ⟨126, false, (368051/1000000)⟩, ⟨679, true, (1199/10000)⟩, ⟨678, true, (83609/500000)⟩, ⟨378, true, (151849/1000000)⟩, ⟨568, true, (100189/500000)⟩, ⟨179, true, (19103/200000)⟩, ⟨169, true, (101427/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [89, 11, 57, 118, 23, 109], ⟨456, true, (94879/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [90, 108, 75, 22, 90], ⟨127, false, (92283/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [91, 109, 76, 23, 89, 53], ⟨279, false, (423827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [92, 110, 77, 24, 18, 22], ⟨347, true, (181721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [93, 111, 78, 25, 29, 86], ⟨137, false, (105891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [94, 112, 79, 26, 29, 86, 55], ⟨379, false, (354347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [95, 113, 80, 27, 59, 24], ⟨478, true, (76537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [96, 114, 81, 28, 74, 54], ⟨479, true, (14079/125000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (14079/125000)⟩, ⟨478, true, (76537/500000)⟩, ⟨379, false, (354347/1000000)⟩, ⟨137, false, (105891/250000)⟩, ⟨347, true, (181721/1000000)⟩, ⟨279, false, (423827/1000000)⟩, ⟨127, false, (92283/200000)⟩, ⟨456, true, (94879/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [69, 18, 123, 126, 136, 72, 83], ⟨16, true, (28461/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [70, 19, 124, 127, 67, 37, 42], ⟨69, true, (76833/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [71, 20, 125, 128, 77, 49], ⟨269, true, (75307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [92, 3, 43, 7, 40, 75, 133], ⟨17, true, (82419/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 20, 22, 119, 120, 118, 71], ⟨579, true, (63853/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [91, 117, 5, 6, 81, 33, 64], ⟨127, true, (247857/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [92, 118, 6, 7, 25, 52, 21], ⟨167, true, (39389/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [92, 50, 55, 52, 84, 44, 80], ⟨37, true, (93997/250000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (93997/250000)⟩, ⟨167, true, (39389/250000)⟩, ⟨127, true, (247857/1000000)⟩, ⟨579, true, (63853/500000)⟩, ⟨17, true, (82419/500000)⟩, ⟨269, true, (75307/500000)⟩, ⟨69, true, (76833/500000)⟩, ⟨16, true, (28461/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨37, true, (93997/250000)⟩, ⟨167, true, (39389/250000)⟩, ⟨127, true, (247857/1000000)⟩, ⟨579, true, (63853/500000)⟩, ⟨17, true, (82419/500000)⟩, ⟨269, true, (75307/500000)⟩, ⟨69, true, (76833/500000)⟩, ⟨16, true, (28461/200000)⟩, ⟨479, true, (14079/125000)⟩, ⟨478, true, (76537/500000)⟩, ⟨379, false, (354347/1000000)⟩, ⟨137, false, (105891/250000)⟩, ⟨279, false, (423827/1000000)⟩, ⟨127, false, (92283/200000)⟩, ⟨456, true, (94879/500000)⟩, ⟨269, false, (357439/1000000)⟩, ⟨126, false, (368051/1000000)⟩, ⟨679, true, (1199/10000)⟩, ⟨678, true, (83609/500000)⟩, ⟨568, true, (100189/500000)⟩, ⟨179, true, (19103/200000)⟩, ⟨469, true, (410451/1000000)⟩, ⟨467, true, (71833/500000)⟩, ⟨146, true, (207049/500000)⟩, ⟨368, true, (121983/1000000)⟩, ⟨128, true, (54003/125000)⟩, ⟨123, true, (21743/62500)⟩, ⟨235, true, (358859/1000000)⟩, ⟨34, true, (6136/15625)⟩, ⟨24, true, (163693/500000)⟩, ⟨379, true, (17453/125000)⟩, ⟨48, true, (211521/1000000)⟩, ⟨178, true, (16893/125000)⟩, ⟨689, true, (45477/250000)⟩, ⟨157, true, (51759/500000)⟩, ⟨279, true, (95221/500000)⟩, ⟨578, true, (61591/500000)⟩, ⟨59, true, (69097/500000)⟩, ⟨369, true, (105103/1000000)⟩, ⟨149, true, (101303/1000000)⟩, ⟨139, true, (29143/250000)⟩, ⟨129, true, (13013/125000)⟩, ⟨248, true, (66227/500000)⟩, ⟨138, true, (44573/200000)⟩, ⟨356, true, (172859/1000000)⟩, ⟨29, true, (109857/1000000)⟩, ⟨56, true, (311629/1000000)⟩, ⟨25, true, (347471/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨15, false, (13097013183/20000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 29, 36, 41, 42, 46, 47, 48, 50, 51, 52, 53, 55, 56, 57, 58, 63, 66, 67, 69, 70, 71, 74, 79, 82, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [49, 32, 36, 34, 46, 7, 93], ⟨67, true, (68897/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [49, 77, 4, 37, 48, 99, 46], ⟨27, true, (87609/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [50, 78, 5, 38, 85, 45, 42], ⟨137, true, (191013/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [51, 79, 6, 39, 47, 27, 41], ⟨367, true, (14719/125000)⟩⟩, ⟨.polynomial 58, [0, 81], ⟨35, true, (358801/500000)⟩⟩, ⟨.polynomial 59, [92, 6], ⟨124, true, (378703/500000)⟩⟩, ⟨.polynomial 60, [93, 23], ⟨249, true, (2879/4000)⟩⟩, ⟨.polynomial 61, [5, 102, 95], ⟨25, true, (180609/500000)⟩⟩]
def state25 : List Endpoint := [⟨25, true, (180609/500000)⟩, ⟨249, true, (2879/4000)⟩, ⟨124, true, (378703/500000)⟩, ⟨35, true, (358801/500000)⟩, ⟨367, true, (14719/125000)⟩, ⟨137, true, (191013/1000000)⟩, ⟨27, true, (87609/500000)⟩, ⟨67, true, (68897/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [105, 15, 90], ⟨13, true, (65661/200000)⟩⟩, ⟨.polynomial 63, [106, 102, 33], ⟨38, true, (307983/1000000)⟩⟩, ⟨.polynomial 64, [106, 14, 89], ⟨14, true, (175419/500000)⟩⟩, ⟨.polynomial 65, [106, 10, 88], ⟨56, true, (161897/500000)⟩⟩, ⟨.polynomial 67, [104, 99, 8], ⟨237, true, (37969/125000)⟩⟩, ⟨.polynomial 1, [103, 102, 27], ⟨245, true, (187879/500000)⟩⟩, ⟨.polynomial 68, [75, 16, 93], ⟨247, false, (133573/250000)⟩⟩, ⟨.polynomial 69, [105, 102, 37], ⟨247, true, (164833/500000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (164833/500000)⟩, ⟨247, false, (133573/250000)⟩, ⟨245, true, (187879/500000)⟩, ⟨237, true, (37969/125000)⟩, ⟨56, true, (161897/500000)⟩, ⟨14, true, (175419/500000)⟩, ⟨38, true, (307983/1000000)⟩, ⟨13, true, (65661/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [105, 102, 35], ⟨258, true, (193189/500000)⟩⟩, ⟨.polynomial 72, [105, 52, 20], ⟨259, true, (102787/250000)⟩⟩, ⟨.polynomial 73, [105, 104, 36], ⟨278, true, (176609/500000)⟩⟩, ⟨.polynomial 74, [105, 24, 52], ⟨289, true, (212761/500000)⟩⟩, ⟨.polynomial 75, [99, 29, 52], ⟨148, true, (190609/500000)⟩⟩, ⟨.polynomial 76, [30, 29, 97], ⟨489, true, (179353/500000)⟩⟩, ⟨.polynomial 78, [99, 25, 39], ⟨569, true, (170303/500000)⟩⟩, ⟨.polynomial 2, [18, 117, 14, 60, 91], ⟨15, true, (33981/250000)⟩⟩]
def state27 : List Endpoint := [⟨15, true, (33981/250000)⟩, ⟨569, true, (170303/500000)⟩, ⟨489, true, (179353/500000)⟩, ⟨148, true, (190609/500000)⟩, ⟨289, true, (212761/500000)⟩, ⟨278, true, (176609/500000)⟩, ⟨259, true, (102787/250000)⟩, ⟨258, true, (193189/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 3, [53, 65, 124, 17, 85], ⟨29, true, (11543/100000)⟩⟩, ⟨.polynomial 4, [51, 67, 116, 19, 81], ⟨234, true, (69711/500000)⟩⟩, ⟨.polynomial 79, [20, 113, 116, 28, 11], ⟨126, true, (87489/500000)⟩⟩, ⟨.polynomial 95, [117, 62, 20, 114, 12], ⟨269, true, (158429/1000000)⟩⟩, ⟨.polynomial 7, [23, 112, 18, 113, 100], ⟨358, true, (16127/125000)⟩⟩, ⟨.polynomial 8, [24, 111, 126, 112, 99], ⟨356, true, (86869/500000)⟩⟩, ⟨.polynomial 9, [21, 1, 20, 113, 101], ⟨138, true, (2273/10000)⟩⟩, ⟨.polynomial 10, [5, 9, 24, 115, 84], ⟨248, true, (142159/1000000)⟩⟩]
def state28 : List Endpoint := [⟨248, true, (142159/1000000)⟩, ⟨138, true, (2273/10000)⟩, ⟨356, true, (86869/500000)⟩, ⟨358, true, (16127/125000)⟩, ⟨269, true, (158429/1000000)⟩, ⟨126, true, (87489/500000)⟩, ⟨234, true, (69711/500000)⟩, ⟨29, true, (11543/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 11, [16, 71, 25, 111, 93], ⟨479, true, (57323/500000)⟩⟩, ⟨.polynomial 80, [28, 121, 128, 60, 107], ⟨357, true, (36987/250000)⟩⟩, ⟨.polynomial 13, [134, 73, 128, 28, 100], ⟨129, true, (106297/1000000)⟩⟩, ⟨.polynomial 14, [26, 113, 129, 118, 100], ⟨139, true, (29613/250000)⟩⟩, ⟨.polynomial 96, [61, 56, 1, 68, 49], ⟨189, true, (30141/250000)⟩⟩, ⟨.polynomial 97, [127, 14, 126, 58, 52], ⟨456, true, (195413/1000000)⟩⟩, ⟨.polynomial 98, [128, 39, 125, 61, 54], ⟨467, true, (72223/500000)⟩⟩, ⟨.polynomial 81, [26, 118, 23, 36, 52], ⟨347, true, (98847/500000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (98847/500000)⟩, ⟨467, true, (72223/500000)⟩, ⟨456, true, (195413/1000000)⟩, ⟨189, true, (30141/250000)⟩, ⟨139, true, (29613/250000)⟩, ⟨129, true, (106297/1000000)⟩, ⟨357, true, (36987/250000)⟩, ⟨479, true, (57323/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨347, true, (98847/500000)⟩, ⟨467, true, (72223/500000)⟩, ⟨456, true, (195413/1000000)⟩, ⟨189, true, (30141/250000)⟩, ⟨139, true, (29613/250000)⟩, ⟨129, true, (106297/1000000)⟩, ⟨357, true, (36987/250000)⟩, ⟨479, true, (57323/500000)⟩, ⟨248, true, (142159/1000000)⟩, ⟨138, true, (2273/10000)⟩, ⟨356, true, (86869/500000)⟩, ⟨358, true, (16127/125000)⟩, ⟨269, true, (158429/1000000)⟩, ⟨126, true, (87489/500000)⟩, ⟨29, true, (11543/100000)⟩, ⟨15, true, (33981/250000)⟩, ⟨569, true, (170303/500000)⟩, ⟨148, true, (190609/500000)⟩, ⟨289, true, (212761/500000)⟩, ⟨278, true, (176609/500000)⟩, ⟨259, true, (102787/250000)⟩, ⟨258, true, (193189/500000)⟩, ⟨247, true, (164833/500000)⟩, ⟨247, false, (133573/250000)⟩, ⟨245, true, (187879/500000)⟩, ⟨56, true, (161897/500000)⟩, ⟨14, true, (175419/500000)⟩, ⟨38, true, (307983/1000000)⟩, ⟨13, true, (65661/200000)⟩, ⟨25, true, (180609/500000)⟩, ⟨249, true, (2879/4000)⟩, ⟨124, true, (378703/500000)⟩, ⟨35, true, (358801/500000)⟩, ⟨67, true, (68897/500000)⟩, ⟨37, true, (93997/250000)⟩, ⟨127, true, (247857/1000000)⟩, ⟨579, true, (63853/500000)⟩, ⟨17, true, (82419/500000)⟩, ⟨69, true, (76833/500000)⟩, ⟨16, true, (28461/200000)⟩, ⟨379, false, (354347/1000000)⟩, ⟨137, false, (105891/250000)⟩, ⟨279, false, (423827/1000000)⟩, ⟨179, true, (19103/200000)⟩, ⟨469, true, (410451/1000000)⟩, ⟨146, true, (207049/500000)⟩, ⟨368, true, (121983/1000000)⟩, ⟨34, true, (6136/15625)⟩, ⟨24, true, (163693/500000)⟩, ⟨379, true, (17453/125000)⟩, ⟨48, true, (211521/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 42, 43, 44, 46, 47, 50, 51, 52, 60, 61, 63, 64, 68, 69, 70, 71, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 82, [22, 78, 19, 7, 42], ⟨478, true, (41971/250000)⟩⟩, ⟨.polynomial 17, [31, 81, 6, 83, 61], ⟨149, true, (102723/1000000)⟩⟩, ⟨.polynomial 20, [33, 97, 19, 103, 10, 41, 61], ⟨46, true, (75457/500000)⟩⟩, ⟨.polynomial 22, [81, 34, 6, 25, 46, 11, 65], ⟨178, true, (70623/500000)⟩⟩, ⟨.polynomial 27, [35, 50, 21, 98, 12, 88, 63], ⟨346, true, (33759/200000)⟩⟩, ⟨.polynomial 28, [3, 99, 10, 0, 35, 89, 69], ⟨369, true, (1686/15625)⟩⟩, ⟨.polynomial 85, [21, 55, 86, 40, 102, 12, 47], ⟨59, true, (39961/250000)⟩⟩, ⟨.polynomial 30, [97, 24, 26, 90, 28, 88, 71], ⟨578, true, (132571/1000000)⟩⟩]
def state30 : List Endpoint := [⟨578, true, (132571/1000000)⟩, ⟨59, true, (39961/250000)⟩, ⟨369, true, (1686/15625)⟩, ⟨346, true, (33759/200000)⟩, ⟨178, true, (70623/500000)⟩, ⟨46, true, (75457/500000)⟩, ⟨149, true, (102723/1000000)⟩, ⟨478, true, (41971/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [27, 6, 86, 39, 26, 89, 62], ⟨279, true, (100827/500000)⟩⟩, ⟨.polynomial 99, [95, 48, 59, 93, 36, 54, 83], ⟨168, true, (9739/50000)⟩⟩, ⟨.polynomial 100, [57, 6, 96, 47, 37, 91, 51], ⟨48, true, (23477/100000)⟩⟩, ⟨.polynomial 87, [35, 54, 93, 46, 31, 92, 73], ⟨157, true, (22181/200000)⟩⟩, ⟨.polynomial 101, [98, 50, 1, 6, 39, 56, 86], ⟨689, true, (50393/250000)⟩⟩, ⟨.polynomial 34, [61, 9, 39, 32, 115, 12, 77], ⟨78, true, (212281/1000000)⟩⟩, ⟨.polynomial 35, [45, 92, 12, 33, 19, 13, 76], ⟨178, true, (28433/200000)⟩⟩, ⟨.polynomial 89, [62, 58, 41, 64, 43, 22, 72], ⟨79, true, (71057/500000)⟩⟩]
def state31 : List Endpoint := [⟨79, true, (71057/500000)⟩, ⟨178, true, (28433/200000)⟩, ⟨78, true, (212281/1000000)⟩, ⟨689, true, (50393/250000)⟩, ⟨157, true, (22181/200000)⟩, ⟨48, true, (23477/100000)⟩, ⟨168, true, (9739/50000)⟩, ⟨279, true, (100827/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 90, [63, 94, 102, 0, 43, 23, 56], ⟨48, true, (24001/100000)⟩⟩, ⟨.polynomial 36, [49, 60, 32, 66, 45, 53, 72], ⟨79, true, (14851/100000)⟩⟩, ⟨.polynomial 37, [50, 96, 29, 0, 45, 54, 85], ⟨379, true, (14491/100000)⟩⟩, ⟨.polynomial 39, [120, 16, 111], ⟨24, true, (168457/500000)⟩⟩, ⟨.polynomial 91, [119, 17, 15], ⟨34, true, (412709/1000000)⟩⟩, ⟨.polynomial 42, [119, 3, 28], ⟨49, true, (89039/250000)⟩⟩, ⟨.polynomial 43, [119, 8, 14], ⟨58, true, (109463/250000)⟩⟩, ⟨.polynomial 44, [117, 114, 33], ⟨235, true, (179869/500000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (179869/500000)⟩, ⟨58, true, (109463/250000)⟩, ⟨49, true, (89039/250000)⟩, ⟨34, true, (412709/1000000)⟩, ⟨24, true, (168457/500000)⟩, ⟨379, true, (14491/100000)⟩, ⟨79, true, (14851/100000)⟩, ⟨48, true, (24001/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [118, 37, 108], ⟨123, true, (180489/500000)⟩⟩, ⟨.polynomial 46, [119, 37, 19], ⟨239, true, (359333/1000000)⟩⟩, ⟨.polynomial 47, [118, 117, 28], ⟨245, true, (381413/1000000)⟩⟩, ⟨.polynomial 92, [91, 119, 40], ⟨146, false, (607171/1000000)⟩⟩, ⟨.polynomial 48, [120, 117, 29], ⟨247, true, (165223/500000)⟩⟩, ⟨.polynomial 51, [42, 117, 19], ⟨128, true, (231379/500000)⟩⟩, ⟨.polynomial 52, [111, 29, 15], ⟨148, true, (403049/1000000)⟩⟩, ⟨.polynomial 53, [30, 38, 109], ⟨489, true, (37553/100000)⟩⟩]
def state33 : List Endpoint := [⟨489, true, (37553/100000)⟩, ⟨148, true, (403049/1000000)⟩, ⟨128, true, (231379/500000)⟩, ⟨247, true, (165223/500000)⟩, ⟨146, false, (607171/1000000)⟩, ⟨245, true, (381413/1000000)⟩, ⟨239, true, (359333/1000000)⟩, ⟨123, true, (180489/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [20, 24, 17], ⟨158, true, (385641/1000000)⟩⟩, ⟨.polynomial 102, [2, 5], ⟨468, true, (163831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [111, 126, 31, 135, 110, 103], ⟨56, false, (74059/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [112, 127, 32, 136, 62, 128, 121], ⟨368, true, (61231/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [111, 124, 131, 137, 62, 67, 5], ⟨146, true, (432153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [112, 125, 132, 138, 135, 8, 36], ⟨467, true, (74179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [113, 126, 133, 139, 16, 68, 6], ⟨469, true, (212017/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [114, 127, 134, 140, 76, 74, 24], ⟨167, true, (41229/250000)⟩⟩]
def state34 : List Endpoint := [⟨167, true, (41229/250000)⟩, ⟨469, true, (212017/500000)⟩, ⟨467, true, (74179/500000)⟩, ⟨146, true, (432153/1000000)⟩, ⟨368, true, (61231/500000)⟩, ⟨56, false, (74059/125000)⟩, ⟨468, true, (163831/1000000)⟩, ⟨158, true, (385641/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨167, true, (41229/250000)⟩, ⟨469, true, (212017/500000)⟩, ⟨467, true, (74179/500000)⟩, ⟨146, true, (432153/1000000)⟩, ⟨368, true, (61231/500000)⟩, ⟨56, false, (74059/125000)⟩, ⟨468, true, (163831/1000000)⟩, ⟨158, true, (385641/1000000)⟩, ⟨148, true, (403049/1000000)⟩, ⟨128, true, (231379/500000)⟩, ⟨247, true, (165223/500000)⟩, ⟨146, false, (607171/1000000)⟩, ⟨245, true, (381413/1000000)⟩, ⟨239, true, (359333/1000000)⟩, ⟨123, true, (180489/500000)⟩, ⟨235, true, (179869/500000)⟩, ⟨58, true, (109463/250000)⟩, ⟨49, true, (89039/250000)⟩, ⟨34, true, (412709/1000000)⟩, ⟨24, true, (168457/500000)⟩, ⟨379, true, (14491/100000)⟩, ⟨79, true, (14851/100000)⟩, ⟨48, true, (24001/100000)⟩, ⟨178, true, (28433/200000)⟩, ⟨78, true, (212281/1000000)⟩, ⟨689, true, (50393/250000)⟩, ⟨157, true, (22181/200000)⟩, ⟨279, true, (100827/500000)⟩, ⟨578, true, (132571/1000000)⟩, ⟨59, true, (39961/250000)⟩, ⟨369, true, (1686/15625)⟩, ⟨46, true, (75457/500000)⟩, ⟨149, true, (102723/1000000)⟩, ⟨478, true, (41971/250000)⟩, ⟨347, true, (98847/500000)⟩, ⟨456, true, (195413/1000000)⟩, ⟨189, true, (30141/250000)⟩, ⟨139, true, (29613/250000)⟩, ⟨129, true, (106297/1000000)⟩, ⟨248, true, (142159/1000000)⟩, ⟨138, true, (2273/10000)⟩, ⟨356, true, (86869/500000)⟩, ⟨358, true, (16127/125000)⟩, ⟨126, true, (87489/500000)⟩, ⟨29, true, (11543/100000)⟩, ⟨569, true, (170303/500000)⟩, ⟨278, true, (176609/500000)⟩, ⟨247, false, (133573/250000)⟩, ⟨56, true, (161897/500000)⟩, ⟨14, true, (175419/500000)⟩, ⟨38, true, (307983/1000000)⟩, ⟨13, true, (65661/200000)⟩, ⟨25, true, (180609/500000)⟩, ⟨249, true, (2879/4000)⟩, ⟨124, true, (378703/500000)⟩, ⟨35, true, (358801/500000)⟩, ⟨67, true, (68897/500000)⟩, ⟨127, true, (247857/1000000)⟩, ⟨17, true, (82419/500000)⟩, ⟨16, true, (28461/200000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (12636300349/100000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 32, 33, 34, 37, 38, 39, 40, 42, 43, 44, 45, 48, 49, 50, 51, 53, 54, 56, 59, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [81, 93, 59, 108, 16, 42, 7], ⟨568, true, (209321/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [6, 89, 57, 107, 51, 43, 5], ⟨378, true, (153107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [78, 30, 26, 108, 107, 91, 38], ⟨179, true, (47983/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [78, 96, 46, 106, 49, 1, 26], ⟨678, true, (175061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 97, 47, 107, 31, 24, 1], ⟨679, true, (124053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [79, 40, 105, 106, 24, 57], ⟨26, true, (5881/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [79, 9, 49, 107, 79], ⟨126, false, (87499/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [80, 10, 50, 108, 19, 99], ⟨456, true, (50443/250000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (50443/250000)⟩, ⟨126, false, (87499/250000)⟩, ⟨26, true, (5881/62500)⟩, ⟨679, true, (124053/1000000)⟩, ⟨678, true, (175061/1000000)⟩, ⟨179, true, (47983/500000)⟩, ⟨378, true, (153107/1000000)⟩, ⟨568, true, (209321/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [81, 98, 65, 18, 81], ⟨127, false, (451703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [82, 99, 66, 19, 23, 75], ⟨137, false, (412479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [83, 100, 67, 20, 23, 75, 47], ⟨379, false, (341697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [84, 101, 68, 21, 64, 43], ⟨479, true, (115273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [59, 14, 110, 113, 122, 61, 70], ⟨16, true, (9399/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [60, 15, 111, 114, 57, 30, 34], ⟨69, true, (163089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [61, 16, 112, 115, 67, 41], ⟨269, true, (160381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [62, 17, 113, 116, 83, 23, 38], ⟨168, false, (224941/500000)⟩⟩]
def state36 : List Endpoint := [⟨168, false, (224941/500000)⟩, ⟨269, true, (160381/1000000)⟩, ⟨69, true, (163089/1000000)⟩, ⟨16, true, (9399/62500)⟩, ⟨479, true, (115273/1000000)⟩, ⟨379, false, (341697/1000000)⟩, ⟨137, false, (412479/1000000)⟩, ⟨127, false, (451703/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [81, 4, 36, 50, 67, 65, 121], ⟨17, true, (171389/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [28, 17, 19, 107, 108, 106, 62], ⟨579, true, (5237/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [80, 105, 6, 51, 72, 27, 56], ⟨127, true, (32251/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [80, 42, 47, 45, 74, 70, 69], ⟨37, true, (384603/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [81, 43, 48, 46, 68, 7, 124], ⟨67, true, (35957/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [81, 108, 3, 49, 73, 130, 65], ⟨27, true, (181651/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [82, 109, 4, 50, 116, 62, 59], ⟨137, true, (193643/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [83, 110, 5, 51, 64, 27, 53], ⟨367, true, (14989/125000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (14989/125000)⟩, ⟨137, true, (193643/1000000)⟩, ⟨27, true, (181651/1000000)⟩, ⟨67, true, (35957/250000)⟩, ⟨37, true, (384603/1000000)⟩, ⟨127, true, (32251/125000)⟩, ⟨579, true, (5237/40000)⟩, ⟨17, true, (171389/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨367, true, (14989/125000)⟩, ⟨137, true, (193643/1000000)⟩, ⟨27, true, (181651/1000000)⟩, ⟨67, true, (35957/250000)⟩, ⟨37, true, (384603/1000000)⟩, ⟨127, true, (32251/125000)⟩, ⟨579, true, (5237/40000)⟩, ⟨17, true, (171389/1000000)⟩, ⟨168, false, (224941/500000)⟩, ⟨269, true, (160381/1000000)⟩, ⟨69, true, (163089/1000000)⟩, ⟨16, true, (9399/62500)⟩, ⟨379, false, (341697/1000000)⟩, ⟨137, false, (412479/1000000)⟩, ⟨127, false, (451703/1000000)⟩, ⟨456, true, (50443/250000)⟩, ⟨126, false, (87499/250000)⟩, ⟨26, true, (5881/62500)⟩, ⟨679, true, (124053/1000000)⟩, ⟨678, true, (175061/1000000)⟩, ⟨179, true, (47983/500000)⟩, ⟨568, true, (209321/1000000)⟩, ⟨167, true, (41229/250000)⟩, ⟨469, true, (212017/500000)⟩, ⟨467, true, (74179/500000)⟩, ⟨146, true, (432153/1000000)⟩, ⟨368, true, (61231/500000)⟩, ⟨468, true, (163831/1000000)⟩, ⟨148, true, (403049/1000000)⟩, ⟨128, true, (231379/500000)⟩, ⟨123, true, (180489/500000)⟩, ⟨235, true, (179869/500000)⟩, ⟨34, true, (412709/1000000)⟩, ⟨379, true, (14491/100000)⟩, ⟨48, true, (24001/100000)⟩, ⟨178, true, (28433/200000)⟩, ⟨689, true, (50393/250000)⟩, ⟨157, true, (22181/200000)⟩, ⟨279, true, (100827/500000)⟩, ⟨59, true, (39961/250000)⟩, ⟨46, true, (75457/500000)⟩, ⟨149, true, (102723/1000000)⟩, ⟨129, true, (106297/1000000)⟩, ⟨248, true, (142159/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨134, false, (3493901157/4000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨259, false, (149571/200000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨13, false, (13097013183/20000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 32, 33, 38, 39, 42, 44, 46, 47, 49, 50, 51, 53, 55, 56, 62, 63, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 58, [0, 72], ⟨35, true, (359881/500000)⟩⟩, ⟨.polynomial 59, [82, 23], ⟨124, true, (382383/500000)⟩⟩, ⟨.polynomial 60, [83, 20], ⟨249, true, (723903/1000000)⟩⟩, ⟨.polynomial 103, [20, 43, 87], ⟨24, true, (33801/100000)⟩⟩, ⟨.polynomial 61, [6, 93, 86], ⟨25, true, (367651/1000000)⟩⟩, ⟨.polynomial 62, [96, 16, 81], ⟨13, true, (5256/15625)⟩⟩, ⟨.polynomial 63, [97, 93, 32], ⟨38, true, (154231/500000)⟩⟩, ⟨.polynomial 64, [97, 14, 81], ⟨14, true, (357389/1000000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (357389/1000000)⟩, ⟨38, true, (154231/500000)⟩, ⟨13, true, (5256/15625)⟩, ⟨25, true, (367651/1000000)⟩, ⟨24, true, (33801/100000)⟩, ⟨249, true, (723903/1000000)⟩, ⟨124, true, (382383/500000)⟩, ⟨35, true, (359881/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 65, [97, 11, 80], ⟨56, true, (82457/250000)⟩⟩, ⟨.polynomial 67, [95, 90, 9], ⟨237, true, (38239/125000)⟩⟩, ⟨.polynomial 1, [94, 93, 25], ⟨245, true, (96943/250000)⟩⟩, ⟨.polynomial 68, [68, 16, 85], ⟨247, false, (524141/1000000)⟩⟩, ⟨.polynomial 69, [96, 93, 36], ⟨247, true, (167179/500000)⟩⟩, ⟨.polynomial 69, [1, 97, 94], ⟨467, false, (338141/1000000)⟩⟩, ⟨.polynomial 71, [97, 94, 35], ⟨258, true, (395321/1000000)⟩⟩, ⟨.polynomial 72, [97, 53, 21], ⟨259, true, (425579/1000000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (425579/1000000)⟩, ⟨258, true, (395321/1000000)⟩, ⟨467, false, (338141/1000000)⟩, ⟨247, true, (167179/500000)⟩, ⟨247, false, (524141/1000000)⟩, ⟨245, true, (96943/250000)⟩, ⟨237, true, (38239/125000)⟩, ⟨56, true, (82457/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 73, [97, 96, 35], ⟨278, true, (361061/1000000)⟩⟩, ⟨.polynomial 74, [97, 26, 53], ⟨289, true, (454953/1000000)⟩⟩, ⟨.polynomial 77, [55, 90, 40], ⟨156, true, (368821/1000000)⟩⟩, ⟨.polynomial 78, [91, 25, 37], ⟨569, true, (173989/500000)⟩⟩, ⟨.polynomial 2, [19, 108, 14, 59, 83], ⟨15, true, (146351/1000000)⟩⟩, ⟨.polynomial 104, [17, 104, 16, 105, 79], ⟨26, true, (9511/100000)⟩⟩, ⟨.polynomial 3, [18, 64, 114, 19, 79], ⟨29, true, (58991/500000)⟩⟩, ⟨.polynomial 4, [53, 66, 108, 21, 75], ⟨234, true, (36627/250000)⟩⟩]
def state40 : List Endpoint := [⟨234, true, (36627/250000)⟩, ⟨29, true, (58991/500000)⟩, ⟨26, true, (9511/100000)⟩, ⟨15, true, (146351/1000000)⟩, ⟨569, true, (173989/500000)⟩, ⟨156, true, (368821/1000000)⟩, ⟨289, true, (454953/1000000)⟩, ⟨278, true, (361061/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 79, [22, 105, 108, 29, 12], ⟨126, true, (90737/500000)⟩⟩, ⟨.polynomial 95, [109, 63, 22, 106, 13], ⟨269, true, (2566/15625)⟩⟩, ⟨.polynomial 7, [25, 104, 19, 105, 93], ⟨358, true, (25867/200000)⟩⟩, ⟨.polynomial 8, [26, 103, 118, 104, 92], ⟨356, true, (34809/200000)⟩⟩, ⟨.polynomial 9, [22, 1, 21, 105, 94], ⟨138, true, (228897/1000000)⟩⟩, ⟨.polynomial 105, [5, 57, 27, 107, 79], ⟨248, true, (37257/250000)⟩⟩, ⟨.polynomial 106, [19, 71, 28, 105, 85], ⟨145, true, (12663/100000)⟩⟩, ⟨.polynomial 11, [18, 72, 28, 105, 88], ⟨479, true, (116173/1000000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (116173/1000000)⟩, ⟨145, true, (12663/100000)⟩, ⟨248, true, (37257/250000)⟩, ⟨138, true, (228897/1000000)⟩, ⟨356, true, (34809/200000)⟩, ⟨358, true, (25867/200000)⟩, ⟨269, true, (2566/15625)⟩, ⟨126, true, (90737/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 80, [31, 114, 121, 63, 101], ⟨357, true, (74183/500000)⟩⟩, ⟨.polynomial 13, [125, 74, 121, 31, 94], ⟨129, true, (107383/1000000)⟩⟩, ⟨.polynomial 107, [64, 54, 0, 35, 48], ⟨139, true, (4909/40000)⟩⟩, ⟨.polynomial 96, [64, 55, 1, 70, 49], ⟨189, true, (132111/1000000)⟩⟩, ⟨.polynomial 108, [120, 17, 119, 61, 52], ⟨456, true, (6651/31250)⟩⟩, ⟨.polynomial 98, [121, 59, 118, 62, 53], ⟨467, true, (158651/1000000)⟩⟩, ⟨.polynomial 109, [122, 57, 119, 65, 24], ⟨268, true, (46603/500000)⟩⟩, ⟨.polynomial 110, [43, 59, 46, 72, 52], ⟨79, true, (149691/1000000)⟩⟩]
def state42 : List Endpoint := [⟨79, true, (149691/1000000)⟩, ⟨268, true, (46603/500000)⟩, ⟨467, true, (158651/1000000)⟩, ⟨456, true, (6651/31250)⟩, ⟨189, true, (132111/1000000)⟩, ⟨139, true, (4909/40000)⟩, ⟨129, true, (107383/1000000)⟩, ⟨357, true, (74183/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 81, [30, 114, 27, 41, 54], ⟨347, true, (206321/1000000)⟩⟩, ⟨.polynomial 111, [28, 76, 24, 115, 55], ⟨478, true, (17957/100000)⟩⟩, ⟨.polynomial 17, [39, 115, 8, 117, 95], ⟨149, true, (827/8000)⟩⟩, ⟨.polynomial 20, [41, 130, 71, 21, 13, 54, 95], ⟨46, true, (157791/1000000)⟩⟩, ⟨.polynomial 22, [115, 42, 8, 31, 64, 14, 99], ⟨178, true, (2311/15625)⟩⟩, ⟨.polynomial 27, [43, 71, 73, 131, 15, 121, 97], ⟨346, true, (173501/1000000)⟩⟩, ⟨.polynomial 28, [3, 132, 12, 0, 43, 122, 103], ⟨369, true, (109201/1000000)⟩⟩, ⟨.polynomial 85, [26, 80, 120, 51, 135, 14, 60], ⟨59, true, (171581/1000000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (171581/1000000)⟩, ⟨369, true, (109201/1000000)⟩, ⟨346, true, (173501/1000000)⟩, ⟨178, true, (2311/15625)⟩, ⟨46, true, (157791/1000000)⟩, ⟨149, true, (827/8000)⟩, ⟨478, true, (17957/100000)⟩, ⟨347, true, (206321/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨59, true, (171581/1000000)⟩, ⟨369, true, (109201/1000000)⟩, ⟨346, true, (173501/1000000)⟩, ⟨178, true, (2311/15625)⟩, ⟨46, true, (157791/1000000)⟩, ⟨149, true, (827/8000)⟩, ⟨478, true, (17957/100000)⟩, ⟨347, true, (206321/1000000)⟩, ⟨79, true, (149691/1000000)⟩, ⟨268, true, (46603/500000)⟩, ⟨467, true, (158651/1000000)⟩, ⟨456, true, (6651/31250)⟩, ⟨189, true, (132111/1000000)⟩, ⟨139, true, (4909/40000)⟩, ⟨129, true, (107383/1000000)⟩, ⟨479, true, (116173/1000000)⟩, ⟨145, true, (12663/100000)⟩, ⟨248, true, (37257/250000)⟩, ⟨138, true, (228897/1000000)⟩, ⟨356, true, (34809/200000)⟩, ⟨358, true, (25867/200000)⟩, ⟨269, true, (2566/15625)⟩, ⟨126, true, (90737/500000)⟩, ⟨29, true, (58991/500000)⟩, ⟨26, true, (9511/100000)⟩, ⟨15, true, (146351/1000000)⟩, ⟨569, true, (173989/500000)⟩, ⟨289, true, (454953/1000000)⟩, ⟨278, true, (361061/1000000)⟩, ⟨259, true, (425579/1000000)⟩, ⟨258, true, (395321/1000000)⟩, ⟨247, false, (524141/1000000)⟩, ⟨245, true, (96943/250000)⟩, ⟨56, true, (82457/250000)⟩, ⟨14, true, (357389/1000000)⟩, ⟨38, true, (154231/500000)⟩, ⟨13, true, (5256/15625)⟩, ⟨25, true, (367651/1000000)⟩, ⟨24, true, (33801/100000)⟩, ⟨249, true, (723903/1000000)⟩, ⟨124, true, (382383/500000)⟩, ⟨35, true, (359881/500000)⟩, ⟨137, true, (193643/1000000)⟩, ⟨67, true, (35957/250000)⟩, ⟨127, true, (32251/125000)⟩, ⟨579, true, (5237/40000)⟩, ⟨17, true, (171389/1000000)⟩, ⟨168, false, (224941/500000)⟩, ⟨69, true, (163089/1000000)⟩, ⟨16, true, (9399/62500)⟩, ⟨379, false, (341697/1000000)⟩, ⟨137, false, (412479/1000000)⟩, ⟨678, true, (175061/1000000)⟩, ⟨179, true, (47983/500000)⟩, ⟨469, true, (212017/500000)⟩, ⟨146, true, (432153/1000000)⟩, ⟨148, true, (403049/1000000)⟩, ⟨34, true, (412709/1000000)⟩, ⟨379, true, (14491/100000)⟩, ⟨48, true, (24001/100000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨135, false, (174327/200000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 53, 54, 55, 56, 58, 59, 60, 61, 67, 68, 71, 73, 76, 80, 81, 82, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [94, 56, 28, 16, 30, 87, 71], ⟨578, true, (34271/250000)⟩⟩, ⟨.polynomial 31, [29, 6, 85, 41, 28, 88, 64], ⟨279, true, (41561/200000)⟩⟩, ⟨.polynomial 99, [93, 51, 61, 91, 37, 57, 82], ⟨168, true, (205911/1000000)⟩⟩, ⟨.polynomial 112, [94, 25, 20, 92, 100, 58, 50], ⟨234, true, (19707/125000)⟩⟩, ⟨.polynomial 100, [61, 7, 95, 50, 39, 91, 55], ⟨48, true, (16011/62500)⟩⟩, ⟨.polynomial 87, [37, 58, 93, 49, 34, 92, 74], ⟨157, true, (7189/62500)⟩⟩, ⟨.polynomial 101, [97, 54, 1, 7, 41, 60, 86], ⟨689, true, (211169/1000000)⟩⟩, ⟨.polynomial 34, [45, 10, 41, 35, 111, 13, 78], ⟨78, true, (27957/125000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (27957/125000)⟩, ⟨689, true, (211169/1000000)⟩, ⟨157, true, (7189/62500)⟩, ⟨48, true, (16011/62500)⟩, ⟨234, true, (19707/125000)⟩, ⟨168, true, (205911/1000000)⟩, ⟨279, true, (41561/200000)⟩, ⟨578, true, (34271/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 90, [65, 92, 99, 16, 43, 23, 58], ⟨48, true, (128971/500000)⟩⟩, ⟨.polynomial 36, [50, 62, 34, 67, 45, 54, 73], ⟨79, true, (77051/500000)⟩⟩, ⟨.polynomial 37, [51, 94, 30, 0, 45, 55, 84], ⟨379, true, (73627/500000)⟩⟩, ⟨.polynomial 39, [35, 15, 107], ⟨24, true, (345901/1000000)⟩⟩, ⟨.polynomial 113, [36, 111, 21], ⟨28, true, (70329/250000)⟩⟩, ⟨.polynomial 91, [116, 17, 15], ⟨34, true, (106073/250000)⟩⟩, ⟨.polynomial 42, [116, 4, 29], ⟨49, true, (14531/40000)⟩⟩, ⟨.polynomial 44, [113, 110, 34], ⟨235, true, (72009/200000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (72009/200000)⟩, ⟨49, true, (14531/40000)⟩, ⟨34, true, (106073/250000)⟩, ⟨28, true, (70329/250000)⟩, ⟨24, true, (345901/1000000)⟩, ⟨379, true, (73627/500000)⟩, ⟨79, true, (77051/500000)⟩, ⟨48, true, (128971/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [114, 38, 105], ⟨123, true, (183737/500000)⟩⟩, ⟨.polynomial 46, [115, 38, 18], ⟨239, true, (14657/40000)⟩⟩, ⟨.polynomial 47, [114, 113, 29], ⟨245, true, (24927/62500)⟩⟩, ⟨.polynomial 92, [90, 115, 41], ⟨146, false, (24027/40000)⟩⟩, ⟨.polynomial 48, [116, 113, 30], ⟨247, true, (344651/1000000)⟩⟩, ⟨.polynomial 51, [43, 30, 18], ⟨128, true, (480591/1000000)⟩⟩, ⟨.polynomial 114, [115, 31, 74], ⟨278, true, (361267/1000000)⟩⟩, ⟨.polynomial 93, [30, 65, 110], ⟨134, true, (123241/250000)⟩⟩]
def state46 : List Endpoint := [⟨134, true, (123241/250000)⟩, ⟨278, true, (361267/1000000)⟩, ⟨128, true, (480591/1000000)⟩, ⟨247, true, (344651/1000000)⟩, ⟨146, false, (24027/40000)⟩, ⟨245, true, (24927/62500)⟩, ⟨239, true, (14657/40000)⟩, ⟨123, true, (183737/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 52, [111, 30, 27], ⟨148, true, (210237/500000)⟩⟩, ⟨.polynomial 53, [31, 40, 109], ⟨489, true, (388743/1000000)⟩⟩, ⟨.polynomial 102, [1, 6], ⟨468, true, (10849/62500)⟩⟩, ⟨.polynomial 115, [43], ⟨134, false, (87337/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [111, 124, 32, 52, 110, 104], ⟨56, false, (37021/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [112, 125, 33, 53, 64, 126, 120], ⟨368, true, (3829/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [111, 39, 129, 54, 64, 70, 5], ⟨146, true, (110257/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [112, 40, 130, 55, 16, 70, 5], ⟨469, true, (43181/100000)⟩⟩]
def state47 : List Endpoint := [⟨469, true, (43181/100000)⟩, ⟨146, true, (110257/250000)⟩, ⟨368, true, (3829/31250)⟩, ⟨56, false, (37021/62500)⟩, ⟨134, false, (87337/100000)⟩, ⟨468, true, (10849/62500)⟩, ⟨489, true, (388743/1000000)⟩, ⟨148, true, (210237/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨469, true, (43181/100000)⟩, ⟨146, true, (110257/250000)⟩, ⟨368, true, (3829/31250)⟩, ⟨56, false, (37021/62500)⟩, ⟨134, false, (87337/100000)⟩, ⟨468, true, (10849/62500)⟩, ⟨148, true, (210237/500000)⟩, ⟨134, true, (123241/250000)⟩, ⟨278, true, (361267/1000000)⟩, ⟨128, true, (480591/1000000)⟩, ⟨247, true, (344651/1000000)⟩, ⟨146, false, (24027/40000)⟩, ⟨245, true, (24927/62500)⟩, ⟨239, true, (14657/40000)⟩, ⟨123, true, (183737/500000)⟩, ⟨235, true, (72009/200000)⟩, ⟨49, true, (14531/40000)⟩, ⟨34, true, (106073/250000)⟩, ⟨28, true, (70329/250000)⟩, ⟨24, true, (345901/1000000)⟩, ⟨379, true, (73627/500000)⟩, ⟨79, true, (77051/500000)⟩, ⟨48, true, (128971/500000)⟩, ⟨78, true, (27957/125000)⟩, ⟨689, true, (211169/1000000)⟩, ⟨157, true, (7189/62500)⟩, ⟨234, true, (19707/125000)⟩, ⟨279, true, (41561/200000)⟩, ⟨578, true, (34271/250000)⟩, ⟨59, true, (171581/1000000)⟩, ⟨369, true, (109201/1000000)⟩, ⟨178, true, (2311/15625)⟩, ⟨46, true, (157791/1000000)⟩, ⟨149, true, (827/8000)⟩, ⟨268, true, (46603/500000)⟩, ⟨467, true, (158651/1000000)⟩, ⟨456, true, (6651/31250)⟩, ⟨189, true, (132111/1000000)⟩, ⟨139, true, (4909/40000)⟩, ⟨129, true, (107383/1000000)⟩, ⟨145, true, (12663/100000)⟩, ⟨248, true, (37257/250000)⟩, ⟨138, true, (228897/1000000)⟩, ⟨356, true, (34809/200000)⟩, ⟨358, true, (25867/200000)⟩, ⟨126, true, (90737/500000)⟩, ⟨29, true, (58991/500000)⟩, ⟨26, true, (9511/100000)⟩, ⟨569, true, (173989/500000)⟩, ⟨247, false, (524141/1000000)⟩, ⟨56, true, (82457/250000)⟩, ⟨14, true, (357389/1000000)⟩, ⟨38, true, (154231/500000)⟩, ⟨13, true, (5256/15625)⟩, ⟨25, true, (367651/1000000)⟩, ⟨249, true, (723903/1000000)⟩, ⟨124, true, (382383/500000)⟩, ⟨35, true, (359881/500000)⟩, ⟨67, true, (35957/250000)⟩, ⟨127, true, (32251/125000)⟩, ⟨17, true, (171389/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 36, 37, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 58, 63, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 78, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [81, 34, 99, 47, 60, 59, 31], ⟨167, true, (17159/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [4, 86, 59, 102, 53, 45, 3], ⟨378, true, (153373/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 30, 25, 103, 102, 88, 39], ⟨179, true, (97209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [76, 92, 48, 101, 11, 1, 34], ⟨678, true, (4493/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [77, 93, 49, 102, 31, 24, 1], ⟨679, true, (126783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [77, 41, 100, 101, 24, 59], ⟨26, true, (48087/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [77, 7, 51, 102, 77], ⟨126, false, (341121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [78, 8, 52, 103, 19, 47], ⟨456, true, (107223/500000)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (107223/500000)⟩, ⟨126, false, (341121/1000000)⟩, ⟨26, true, (48087/500000)⟩, ⟨679, true, (126783/1000000)⟩, ⟨678, true, (4493/25000)⟩, ⟨179, true, (97209/1000000)⟩, ⟨378, true, (153373/1000000)⟩, ⟨167, true, (17159/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [79, 95, 67, 18, 79], ⟨127, false, (218749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [80, 96, 68, 19, 78, 48], ⟨279, false, (12367/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [81, 97, 69, 20, 36, 17], ⟨347, true, (52723/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [82, 98, 70, 21, 25, 15], ⟨137, false, (198779/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [83, 99, 71, 22, 25, 77, 50], ⟨379, false, (64797/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [84, 100, 72, 23, 54, 19], ⟨478, true, (181427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [85, 101, 73, 24, 69, 47], ⟨479, true, (58819/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [64, 50, 108, 111, 98, 117], ⟨46, false, (52661/125000)⟩⟩]
def state49 : List Endpoint := [⟨46, false, (52661/125000)⟩, ⟨479, true, (58819/500000)⟩, ⟨478, true, (181427/1000000)⟩, ⟨379, false, (64797/200000)⟩, ⟨137, false, (198779/500000)⟩, ⟨347, true, (52723/250000)⟩, ⟨279, false, (12367/31250)⟩, ⟨127, false, (218749/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [65, 51, 109, 112, 120, 67, 76], ⟨16, true, (7691/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [66, 52, 110, 113, 63, 33, 38], ⟨69, true, (83957/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [67, 53, 111, 114, 73, 45], ⟨269, true, (33063/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [68, 54, 112, 115, 86, 25, 50], ⟨168, false, (438299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,5, false⟩, [89, 20, 1, 116, 102, 96, 49], ⟨56, false, (29599/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [86, 6, 41, 10, 74, 72, 121], ⟨17, true, (21891/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 21, 57, 109, 110, 108, 70], ⟨579, true, (132477/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [86, 107, 8, 9, 79, 32, 62], ⟨127, true, (66041/250000)⟩⟩]
def state50 : List Endpoint := [⟨127, true, (66041/250000)⟩, ⟨579, true, (132477/1000000)⟩, ⟨17, true, (21891/125000)⟩, ⟨56, false, (29599/50000)⟩, ⟨168, false, (438299/1000000)⟩, ⟨269, true, (33063/200000)⟩, ⟨69, true, (83957/500000)⟩, ⟨16, true, (7691/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [86, 55, 52, 49, 81, 77, 76], ⟨37, true, (389777/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [87, 56, 53, 50, 75, 8, 124], ⟨67, true, (73767/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [87, 110, 3, 54, 80, 44, 72], ⟨27, true, (46269/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [88, 111, 4, 55, 117, 69, 65], ⟨137, true, (49261/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [89, 112, 5, 56, 71, 30, 58], ⟨367, true, (120861/1000000)⟩⟩, ⟨.polynomial 58, [0, 114], ⟨35, true, (720711/1000000)⟩⟩, ⟨.polynomial 59, [123, 29], ⟨124, true, (9643/12500)⟩⟩, ⟨.polynomial 60, [124, 26], ⟨249, true, (726633/1000000)⟩⟩]
def state51 : List Endpoint := [⟨249, true, (726633/1000000)⟩, ⟨124, true, (9643/12500)⟩, ⟨35, true, (720711/1000000)⟩, ⟨367, true, (120861/1000000)⟩, ⟨137, true, (49261/250000)⟩, ⟨27, true, (46269/250000)⟩, ⟨67, true, (73767/500000)⟩, ⟨37, true, (389777/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨249, true, (726633/1000000)⟩, ⟨124, true, (9643/12500)⟩, ⟨35, true, (720711/1000000)⟩, ⟨367, true, (120861/1000000)⟩, ⟨137, true, (49261/250000)⟩, ⟨27, true, (46269/250000)⟩, ⟨67, true, (73767/500000)⟩, ⟨37, true, (389777/1000000)⟩, ⟨127, true, (66041/250000)⟩, ⟨579, true, (132477/1000000)⟩, ⟨17, true, (21891/125000)⟩, ⟨56, false, (29599/50000)⟩, ⟨168, false, (438299/1000000)⟩, ⟨269, true, (33063/200000)⟩, ⟨69, true, (83957/500000)⟩, ⟨16, true, (7691/50000)⟩, ⟨46, false, (52661/125000)⟩, ⟨478, true, (181427/1000000)⟩, ⟨379, false, (64797/200000)⟩, ⟨137, false, (198779/500000)⟩, ⟨347, true, (52723/250000)⟩, ⟨279, false, (12367/31250)⟩, ⟨127, false, (218749/500000)⟩, ⟨456, true, (107223/500000)⟩, ⟨126, false, (341121/1000000)⟩, ⟨26, true, (48087/500000)⟩, ⟨679, true, (126783/1000000)⟩, ⟨678, true, (4493/25000)⟩, ⟨179, true, (97209/1000000)⟩, ⟨167, true, (17159/100000)⟩, ⟨469, true, (43181/100000)⟩, ⟨146, true, (110257/250000)⟩, ⟨368, true, (3829/31250)⟩, ⟨134, false, (87337/100000)⟩, ⟨468, true, (10849/62500)⟩, ⟨128, true, (480591/1000000)⟩, ⟨247, true, (344651/1000000)⟩, ⟨235, true, (72009/200000)⟩, ⟨34, true, (106073/250000)⟩, ⟨379, true, (73627/500000)⟩, ⟨48, true, (128971/500000)⟩, ⟨689, true, (211169/1000000)⟩, ⟨157, true, (7189/62500)⟩, ⟨234, true, (19707/125000)⟩, ⟨279, true, (41561/200000)⟩, ⟨59, true, (171581/1000000)⟩, ⟨369, true, (109201/1000000)⟩, ⟨178, true, (2311/15625)⟩, ⟨46, true, (157791/1000000)⟩, ⟨149, true, (827/8000)⟩, ⟨268, true, (46603/500000)⟩, ⟨129, true, (107383/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (164954289037/200000000000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 41, 42, 47, 49, 52, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 71, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 103, [25, 48, 87], ⟨24, true, (69393/200000)⟩⟩, ⟨.polynomial 61, [6, 93, 86], ⟨25, true, (92769/250000)⟩⟩, ⟨.polynomial 62, [96, 17, 82], ⟨13, true, (16991/50000)⟩⟩, ⟨.polynomial 63, [97, 93, 35], ⟨38, true, (19283/62500)⟩⟩, ⟨.polynomial 64, [97, 14, 82], ⟨14, true, (45141/125000)⟩⟩, ⟨.polynomial 65, [97, 11, 81], ⟨56, true, (166767/500000)⟩⟩, ⟨.polynomial 67, [95, 90, 9], ⟨237, true, (306861/1000000)⟩⟩, ⟨.polynomial 116, [96, 20, 53], ⟨239, true, (91879/250000)⟩⟩]
def state52 : List Endpoint := [⟨239, true, (91879/250000)⟩, ⟨237, true, (306861/1000000)⟩, ⟨56, true, (166767/500000)⟩, ⟨14, true, (45141/125000)⟩, ⟨38, true, (19283/62500)⟩, ⟨13, true, (16991/50000)⟩, ⟨25, true, (92769/250000)⟩, ⟨24, true, (69393/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 1, [95, 94, 31], ⟨245, true, (200223/500000)⟩⟩, ⟨.polynomial 68, [71, 17, 87], ⟨247, false, (103597/200000)⟩⟩, ⟨.polynomial 69, [0, 97, 94], ⟨467, false, (66397/200000)⟩⟩, ⟨.polynomial 72, [96, 55, 20], ⟨259, true, (216641/500000)⟩⟩, ⟨.polynomial 73, [96, 62, 39], ⟨278, true, (182963/500000)⟩⟩, ⟨.polynomial 74, [63, 26, 54], ⟨289, true, (46969/100000)⟩⟩, ⟨.polynomial 117, [34, 18, 92], ⟨134, true, (62617/125000)⟩⟩, ⟨.polynomial 75, [93, 32, 62], ⟨148, true, (422331/1000000)⟩⟩]
def state53 : List Endpoint := [⟨148, true, (422331/1000000)⟩, ⟨134, true, (62617/125000)⟩, ⟨289, true, (46969/100000)⟩, ⟨278, true, (182963/500000)⟩, ⟨259, true, (216641/500000)⟩, ⟨467, false, (66397/200000)⟩, ⟨247, false, (103597/200000)⟩, ⟨245, true, (200223/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 77, [58, 92, 45], ⟨156, true, (189807/500000)⟩⟩, ⟨.polynomial 78, [93, 26, 43], ⟨569, true, (17613/50000)⟩⟩, ⟨.polynomial 2, [20, 109, 15, 63, 86], ⟨15, true, (3799/25000)⟩⟩, ⟨.polynomial 104, [18, 105, 17, 106, 82], ⟨26, true, (96779/1000000)⟩⟩, ⟨.polynomial 3, [19, 71, 115, 20, 82], ⟨29, true, (119791/1000000)⟩⟩, ⟨.polynomial 79, [22, 105, 108, 29, 11], ⟨126, true, (92967/500000)⟩⟩, ⟨.polynomial 95, [109, 66, 22, 106, 12], ⟨269, true, (16777/100000)⟩⟩, ⟨.polynomial 7, [25, 105, 19, 106, 94], ⟨358, true, (32363/250000)⟩⟩]
def state54 : List Endpoint := [⟨358, true, (32363/250000)⟩, ⟨269, true, (16777/100000)⟩, ⟨126, true, (92967/500000)⟩, ⟨29, true, (119791/1000000)⟩, ⟨26, true, (96779/1000000)⟩, ⟨15, true, (3799/25000)⟩, ⟨569, true, (17613/50000)⟩, ⟨156, true, (189807/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 105, [67, 8, 25, 106, 57], ⟨248, true, (79191/500000)⟩⟩, ⟨.polynomial 106, [16, 74, 26, 104, 85], ⟨145, true, (64561/500000)⟩⟩, ⟨.polynomial 80, [28, 111, 118, 63, 99], ⟨357, true, (148539/1000000)⟩⟩, ⟨.polynomial 13, [122, 76, 118, 28, 93], ⟨129, true, (10829/100000)⟩⟩, ⟨.polynomial 118, [29, 105, 0, 2, 87], ⟨149, true, (104123/1000000)⟩⟩, ⟨.polynomial 96, [64, 57, 1, 76, 51], ⟨189, true, (143393/1000000)⟩⟩, ⟨.polynomial 108, [117, 13, 116, 61, 54], ⟨456, true, (55933/250000)⟩⟩, ⟨.polynomial 98, [118, 60, 115, 62, 55], ⟨467, true, (83509/500000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (83509/500000)⟩, ⟨456, true, (55933/250000)⟩, ⟨189, true, (143393/1000000)⟩, ⟨149, true, (104123/1000000)⟩, ⟨129, true, (10829/100000)⟩, ⟨357, true, (148539/1000000)⟩, ⟨145, true, (64561/500000)⟩, ⟨248, true, (79191/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 109, [119, 59, 116, 66, 21], ⟨268, true, (24743/250000)⟩⟩, ⟨.polynomial 110, [40, 61, 43, 72, 52], ⟨79, true, (160173/1000000)⟩⟩, ⟨.polynomial 81, [27, 112, 70, 38, 56], ⟨347, true, (27557/125000)⟩⟩, ⟨.polynomial 111, [71, 82, 22, 113, 57], ⟨478, true, (194301/1000000)⟩⟩, ⟨.polynomial 119, [72, 64, 80, 114, 58], ⟨479, true, (7547/62500)⟩⟩, ⟨.polynomial 120, [122, 112, 24, 46, 58], ⟨578, true, (2887/20000)⟩⟩, ⟨.polynomial 121, [30, 66, 10, 77, 59], ⟨139, true, (130569/1000000)⟩⟩, ⟨.polynomial 20, [40, 129, 23, 19, 14, 54, 97], ⟨46, true, (81953/500000)⟩⟩]
def state56 : List Endpoint := [⟨46, true, (81953/500000)⟩, ⟨139, true, (130569/1000000)⟩, ⟨578, true, (2887/20000)⟩, ⟨479, true, (7547/62500)⟩, ⟨478, true, (194301/1000000)⟩, ⟨347, true, (27557/125000)⟩, ⟨79, true, (160173/1000000)⟩, ⟨268, true, (24743/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨46, true, (81953/500000)⟩, ⟨139, true, (130569/1000000)⟩, ⟨578, true, (2887/20000)⟩, ⟨479, true, (7547/62500)⟩, ⟨478, true, (194301/1000000)⟩, ⟨347, true, (27557/125000)⟩, ⟨79, true, (160173/1000000)⟩, ⟨268, true, (24743/250000)⟩, ⟨467, true, (83509/500000)⟩, ⟨456, true, (55933/250000)⟩, ⟨189, true, (143393/1000000)⟩, ⟨149, true, (104123/1000000)⟩, ⟨129, true, (10829/100000)⟩, ⟨357, true, (148539/1000000)⟩, ⟨145, true, (64561/500000)⟩, ⟨248, true, (79191/500000)⟩, ⟨358, true, (32363/250000)⟩, ⟨269, true, (16777/100000)⟩, ⟨126, true, (92967/500000)⟩, ⟨29, true, (119791/1000000)⟩, ⟨26, true, (96779/1000000)⟩, ⟨15, true, (3799/25000)⟩, ⟨569, true, (17613/50000)⟩, ⟨148, true, (422331/1000000)⟩, ⟨134, true, (62617/125000)⟩, ⟨289, true, (46969/100000)⟩, ⟨278, true, (182963/500000)⟩, ⟨259, true, (216641/500000)⟩, ⟨247, false, (103597/200000)⟩, ⟨245, true, (200223/500000)⟩, ⟨56, true, (166767/500000)⟩, ⟨14, true, (45141/125000)⟩, ⟨38, true, (19283/62500)⟩, ⟨13, true, (16991/50000)⟩, ⟨25, true, (92769/250000)⟩, ⟨24, true, (69393/200000)⟩, ⟨249, true, (726633/1000000)⟩, ⟨124, true, (9643/12500)⟩, ⟨35, true, (720711/1000000)⟩, ⟨67, true, (73767/500000)⟩, ⟨37, true, (389777/1000000)⟩, ⟨127, true, (66041/250000)⟩, ⟨579, true, (132477/1000000)⟩, ⟨17, true, (21891/125000)⟩, ⟨56, false, (29599/50000)⟩, ⟨168, false, (438299/1000000)⟩, ⟨69, true, (83957/500000)⟩, ⟨16, true, (7691/50000)⟩, ⟨46, false, (52661/125000)⟩, ⟨379, false, (64797/200000)⟩, ⟨137, false, (198779/500000)⟩, ⟨678, true, (4493/25000)⟩, ⟨179, true, (97209/1000000)⟩, ⟨469, true, (43181/100000)⟩, ⟨146, true, (110257/250000)⟩, ⟨368, true, (3829/31250)⟩, ⟨247, true, (344651/1000000)⟩, ⟨34, true, (106073/250000)⟩, ⟨379, true, (73627/500000)⟩, ⟨48, true, (128971/500000)⟩, ⟨234, true, (19707/125000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 59, 67, 68, 70, 71, 72, 76, 78, 79, 80, 83, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 122, [24, 98, 23, 102, 90, 47, 48], ⟨138, true, (29721/125000)⟩⟩, ⟨.polynomial 21, [53, 61, 59, 38, 2, 57, 70], ⟨137, true, (198493/1000000)⟩⟩, ⟨.polynomial 22, [85, 39, 12, 58, 54, 17, 71], ⟨178, true, (155851/1000000)⟩⟩, ⟨.polynomial 27, [40, 58, 26, 100, 18, 91, 70], ⟨346, true, (177727/1000000)⟩⟩, ⟨.polynomial 28, [15, 101, 16, 0, 40, 92, 75], ⟨369, true, (55137/500000)⟩⟩, ⟨.polynomial 85, [26, 63, 90, 45, 104, 18, 55], ⟨59, true, (45553/250000)⟩⟩, ⟨.polynomial 31, [32, 17, 89, 43, 31, 92, 70], ⟨279, true, (10581/50000)⟩⟩, ⟨.polynomial 99, [97, 54, 66, 95, 39, 61, 86], ⟨168, true, (211683/1000000)⟩⟩]
def state57 : List Endpoint := [⟨168, true, (211683/1000000)⟩, ⟨279, true, (10581/50000)⟩, ⟨59, true, (45553/250000)⟩, ⟨369, true, (55137/500000)⟩, ⟨346, true, (177727/1000000)⟩, ⟨178, true, (155851/1000000)⟩, ⟨137, true, (198493/1000000)⟩, ⟨138, true, (29721/125000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 112, [98, 26, 23, 96, 104, 62, 53], ⟨234, true, (166637/1000000)⟩⟩, ⟨.polynomial 100, [66, 6, 99, 52, 41, 95, 59], ⟨48, true, (17467/62500)⟩⟩, ⟨.polynomial 87, [39, 62, 97, 51, 37, 96, 79], ⟨157, true, (118451/1000000)⟩⟩, ⟨.polynomial 101, [101, 57, 1, 6, 43, 64, 90], ⟨689, true, (218113/1000000)⟩⟩, ⟨.polynomial 34, [47, 9, 43, 38, 115, 16, 83], ⟨78, true, (46687/200000)⟩⟩, ⟨.polynomial 90, [70, 96, 103, 19, 45, 16, 62], ⟨48, true, (282761/1000000)⟩⟩, ⟨.polynomial 37, [52, 97, 30, 20, 46, 56, 88], ⟨379, true, (148851/1000000)⟩⟩, ⟨.polynomial 39, [35, 15, 110], ⟨24, true, (70737/200000)⟩⟩]
def state58 : List Endpoint := [⟨24, true, (70737/200000)⟩, ⟨379, true, (148851/1000000)⟩, ⟨48, true, (282761/1000000)⟩, ⟨78, true, (46687/200000)⟩, ⟨689, true, (218113/1000000)⟩, ⟨157, true, (118451/1000000)⟩, ⟨48, true, (17467/62500)⟩, ⟨234, true, (166637/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 113, [36, 114, 23], ⟨28, true, (288751/1000000)⟩⟩, ⟨.polynomial 91, [119, 17, 13], ⟨34, true, (434633/1000000)⟩⟩, ⟨.polynomial 42, [119, 24, 21], ⟨49, true, (14957/40000)⟩⟩, ⟨.polynomial 45, [116, 37, 107], ⟨123, true, (185967/500000)⟩⟩, ⟨.polynomial 46, [117, 37, 15], ⟨239, true, (92761/250000)⟩⟩, ⟨.polynomial 47, [116, 115, 30], ⟨245, true, (102433/250000)⟩⟩, ⟨.polynomial 92, [93, 117, 40], ⟨146, false, (119243/200000)⟩⟩, ⟨.polynomial 48, [118, 115, 31], ⟨247, true, (176509/500000)⟩⟩]
def state59 : List Endpoint := [⟨247, true, (176509/500000)⟩, ⟨146, false, (119243/200000)⟩, ⟨245, true, (102433/250000)⟩, ⟨239, true, (92761/250000)⟩, ⟨123, true, (185967/500000)⟩, ⟨49, true, (14957/40000)⟩, ⟨34, true, (434633/1000000)⟩, ⟨28, true, (288751/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 51, [42, 31, 16], ⟨128, true, (496589/1000000)⟩⟩, ⟨.polynomial 114, [117, 32, 76], ⟨278, true, (92923/250000)⟩⟩, ⟨.polynomial 93, [31, 24, 112], ⟨134, true, (511949/1000000)⟩⟩, ⟨.polynomial 52, [113, 31, 24], ⟨148, true, (27697/62500)⟩⟩, ⟨.polynomial 53, [31, 91, 111], ⟨478, false, (114057/250000)⟩⟩, ⟨.polynomial 53, [33, 32, 112], ⟨489, true, (408053/1000000)⟩⟩, ⟨.polynomial 102, [2, 7], ⟨468, true, (92439/500000)⟩⟩, ⟨.polynomial 115, [45], ⟨134, false, (435439/500000)⟩⟩]
def state60 : List Endpoint := [⟨134, false, (435439/500000)⟩, ⟨468, true, (92439/500000)⟩, ⟨489, true, (408053/1000000)⟩, ⟨478, false, (114057/250000)⟩, ⟨148, true, (27697/62500)⟩, ⟨134, true, (511949/1000000)⟩, ⟨278, true, (92923/250000)⟩, ⟨128, true, (496589/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨134, false, (435439/500000)⟩, ⟨468, true, (92439/500000)⟩, ⟨489, true, (408053/1000000)⟩, ⟨478, false, (114057/250000)⟩, ⟨148, true, (27697/62500)⟩, ⟨134, true, (511949/1000000)⟩, ⟨278, true, (92923/250000)⟩, ⟨128, true, (496589/1000000)⟩, ⟨247, true, (176509/500000)⟩, ⟨146, false, (119243/200000)⟩, ⟨245, true, (102433/250000)⟩, ⟨239, true, (92761/250000)⟩, ⟨123, true, (185967/500000)⟩, ⟨49, true, (14957/40000)⟩, ⟨34, true, (434633/1000000)⟩, ⟨28, true, (288751/1000000)⟩, ⟨24, true, (70737/200000)⟩, ⟨379, true, (148851/1000000)⟩, ⟨48, true, (282761/1000000)⟩, ⟨78, true, (46687/200000)⟩, ⟨689, true, (218113/1000000)⟩, ⟨157, true, (118451/1000000)⟩, ⟨234, true, (166637/1000000)⟩, ⟨279, true, (10581/50000)⟩, ⟨59, true, (45553/250000)⟩, ⟨369, true, (55137/500000)⟩, ⟨346, true, (177727/1000000)⟩, ⟨178, true, (155851/1000000)⟩, ⟨138, true, (29721/125000)⟩, ⟨46, true, (81953/500000)⟩, ⟨139, true, (130569/1000000)⟩, ⟨578, true, (2887/20000)⟩, ⟨479, true, (7547/62500)⟩, ⟨79, true, (160173/1000000)⟩, ⟨268, true, (24743/250000)⟩, ⟨467, true, (83509/500000)⟩, ⟨456, true, (55933/250000)⟩, ⟨189, true, (143393/1000000)⟩, ⟨149, true, (104123/1000000)⟩, ⟨129, true, (10829/100000)⟩, ⟨145, true, (64561/500000)⟩, ⟨248, true, (79191/500000)⟩, ⟨358, true, (32363/250000)⟩, ⟨126, true, (92967/500000)⟩, ⟨29, true, (119791/1000000)⟩, ⟨26, true, (96779/1000000)⟩, ⟨569, true, (17613/50000)⟩, ⟨247, false, (103597/200000)⟩, ⟨56, true, (166767/500000)⟩, ⟨14, true, (45141/125000)⟩, ⟨38, true, (19283/62500)⟩, ⟨13, true, (16991/50000)⟩, ⟨25, true, (92769/250000)⟩, ⟨249, true, (726633/1000000)⟩, ⟨124, true, (9643/12500)⟩, ⟨35, true, (720711/1000000)⟩, ⟨67, true, (73767/500000)⟩, ⟨127, true, (66041/250000)⟩, ⟨17, true, (21891/125000)⟩, ⟨56, false, (29599/50000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨25, false, (338329657753/500000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 75, 76, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 94, 29, 45, 50, 95, 89], ⟨368, true, (122537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [80, 35, 98, 46, 50, 55, 5], ⟨146, true, (448981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 36, 99, 47, 15, 55, 4], ⟨469, true, (221367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [82, 37, 100, 48, 61, 60, 30], ⟨167, true, (44671/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [80, 3, 101, 105, 102, 34, 41], ⟨169, true, (53991/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [64, 88, 61, 104, 55, 47, 4], ⟨378, true, (153479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 37, 25, 105, 104, 90, 43], ⟨179, true, (98423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [79, 94, 50, 103, 13, 1, 34], ⟨678, true, (36961/200000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (36961/200000)⟩, ⟨179, true, (98423/1000000)⟩, ⟨378, true, (153479/1000000)⟩, ⟨169, true, (53991/500000)⟩, ⟨167, true, (44671/250000)⟩, ⟨469, true, (221367/500000)⟩, ⟨146, true, (448981/1000000)⟩, ⟨368, true, (122537/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 95, 51, 104, 31, 25, 1], ⟨679, true, (8051/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [80, 45, 102, 103, 25, 61], ⟨26, true, (19537/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [80, 8, 53, 104, 80], ⟨126, false, (20823/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [81, 9, 54, 105, 21, 51], ⟨456, true, (223927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [82, 97, 69, 20, 82], ⟨127, false, (429131/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [83, 98, 70, 21, 81, 52], ⟨279, false, (192987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [84, 99, 71, 22, 36, 19], ⟨347, true, (112109/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [85, 100, 72, 23, 27, 15], ⟨137, false, (48439/125000)⟩⟩]
def state62 : List Endpoint := [⟨137, false, (48439/125000)⟩, ⟨347, true, (112109/500000)⟩, ⟨279, false, (192987/500000)⟩, ⟨127, false, (429131/1000000)⟩, ⟨456, true, (223927/1000000)⟩, ⟨126, false, (20823/62500)⟩, ⟨26, true, (19537/200000)⟩, ⟨679, true, (8051/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [86, 101, 73, 24, 27, 80, 46], ⟨379, false, (311291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [87, 102, 74, 25, 58, 21], ⟨478, true, (195589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [65, 53, 109, 112, 99, 118], ⟨46, false, (41823/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [66, 54, 110, 113, 121, 68, 77], ⟨16, true, (31177/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,9, true⟩, [67, 55, 111, 114, 64, 33, 53], ⟨69, true, (43167/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [68, 56, 112, 115, 74, 44], ⟨269, true, (33691/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,8, false⟩, [69, 57, 113, 116, 91, 25], ⟨468, false, (488711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [70, 58, 114, 117, 10, 108], ⟨167, false, (12917/50000)⟩⟩]
def state63 : List Endpoint := [⟨167, false, (12917/50000)⟩, ⟨468, false, (488711/1000000)⟩, ⟨269, true, (33691/200000)⟩, ⟨69, true, (43167/250000)⟩, ⟨16, true, (31177/200000)⟩, ⟨46, false, (41823/100000)⟩, ⟨478, true, (195589/1000000)⟩, ⟨379, false, (311291/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,8, false⟩, [71, 59, 115, 118, 90, 28, 51], ⟨168, false, (214039/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [72, 60, 116, 119, 90, 27, 107], ⟨689, false, (58953/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,5, false⟩, [94, 23, 4, 120, 106, 101, 50], ⟨56, false, (118137/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [95, 24, 5, 121, 95], ⟨469, false, (122953/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [92, 60, 45, 13, 79, 77, 126], ⟨17, true, (11109/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [38, 25, 64, 114, 38], ⟨467, false, (324531/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [39, 26, 65, 115, 116, 114, 76], ⟨579, true, (417/3125)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 6,8, true⟩, [3, 22, 63, 66, 8, 5], ⟨678, false, (388077/1000000)⟩⟩]
def state64 : List Endpoint := [⟨678, false, (388077/1000000)⟩, ⟨579, true, (417/3125)⟩, ⟨467, false, (324531/1000000)⟩, ⟨17, true, (11109/62500)⟩, ⟨469, false, (122953/200000)⟩, ⟨56, false, (118137/200000)⟩, ⟨689, false, (58953/125000)⟩, ⟨168, false, (214039/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨678, false, (388077/1000000)⟩, ⟨579, true, (417/3125)⟩, ⟨467, false, (324531/1000000)⟩, ⟨17, true, (11109/62500)⟩, ⟨56, false, (118137/200000)⟩, ⟨168, false, (214039/500000)⟩, ⟨167, false, (12917/50000)⟩, ⟨269, true, (33691/200000)⟩, ⟨69, true, (43167/250000)⟩, ⟨16, true, (31177/200000)⟩, ⟨46, false, (41823/100000)⟩, ⟨478, true, (195589/1000000)⟩, ⟨379, false, (311291/1000000)⟩, ⟨137, false, (48439/125000)⟩, ⟨347, true, (112109/500000)⟩, ⟨279, false, (192987/500000)⟩, ⟨127, false, (429131/1000000)⟩, ⟨456, true, (223927/1000000)⟩, ⟨126, false, (20823/62500)⟩, ⟨26, true, (19537/200000)⟩, ⟨679, true, (8051/62500)⟩, ⟨678, true, (36961/200000)⟩, ⟨179, true, (98423/1000000)⟩, ⟨169, true, (53991/500000)⟩, ⟨167, true, (44671/250000)⟩, ⟨469, true, (221367/500000)⟩, ⟨146, true, (448981/1000000)⟩, ⟨368, true, (122537/1000000)⟩, ⟨134, false, (435439/500000)⟩, ⟨468, true, (92439/500000)⟩, ⟨128, true, (496589/1000000)⟩, ⟨247, true, (176509/500000)⟩, ⟨123, true, (185967/500000)⟩, ⟨34, true, (434633/1000000)⟩, ⟨28, true, (288751/1000000)⟩, ⟨379, true, (148851/1000000)⟩, ⟨48, true, (282761/1000000)⟩, ⟨689, true, (218113/1000000)⟩, ⟨157, true, (118451/1000000)⟩, ⟨234, true, (166637/1000000)⟩, ⟨279, true, (10581/50000)⟩, ⟨369, true, (55137/500000)⟩, ⟨346, true, (177727/1000000)⟩, ⟨178, true, (155851/1000000)⟩, ⟨138, true, (29721/125000)⟩, ⟨46, true, (81953/500000)⟩, ⟨139, true, (130569/1000000)⟩, ⟨578, true, (2887/20000)⟩, ⟨479, true, (7547/62500)⟩, ⟨268, true, (24743/250000)⟩, ⟨149, true, (104123/1000000)⟩, ⟨129, true, (10829/100000)⟩, ⟨29, true, (119791/1000000)⟩, ⟨56, true, (166767/500000)⟩, ⟨38, true, (19283/62500)⟩, ⟨13, true, (16991/50000)⟩, ⟨25, true, (92769/250000)⟩, ⟨124, true, (9643/12500)⟩, ⟨35, true, (720711/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (50576373973/100000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (25673/200000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 39, 40, 44, 46, 47, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 70, 71, 76, 80, 82, 83, 84, 86, 87, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [61, 78, 48, 11, 57, 30, 51], ⟨127, true, (135163/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [62, 79, 49, 12, 43, 28, 42], ⟨367, true, (121847/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [62, 45, 49, 40, 60, 57, 56], ⟨37, true, (394993/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [63, 46, 50, 41, 56, 12, 96], ⟨67, true, (75779/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [63, 82, 5, 51, 60, 38, 56], ⟨27, true, (47117/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 83, 6, 52, 89, 49, 51], ⟨137, true, (40831/200000)⟩⟩, ⟨.polynomial 58, [4, 85], ⟨35, true, (721697/1000000)⟩⟩, ⟨.polynomial 59, [94, 31], ⟨124, true, (389267/500000)⟩⟩]
def state65 : List Endpoint := [⟨124, true, (389267/500000)⟩, ⟨35, true, (721697/1000000)⟩, ⟨137, true, (40831/200000)⟩, ⟨27, true, (47117/250000)⟩, ⟨67, true, (75779/500000)⟩, ⟨37, true, (394993/1000000)⟩, ⟨367, true, (121847/1000000)⟩, ⟨127, true, (135163/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 60, [95, 28], ⟨249, true, (364333/500000)⟩⟩, ⟨.polynomial 103, [28, 54, 99], ⟨24, true, (354591/1000000)⟩⟩, ⟨.polynomial 61, [5, 105, 98], ⟨25, true, (93617/250000)⟩⟩, ⟨.polynomial 62, [108, 20, 94], ⟨13, true, (68377/200000)⟩⟩, ⟨.polynomial 63, [109, 105, 39], ⟨38, true, (308537/1000000)⟩⟩, ⟨.polynomial 64, [109, 16, 94], ⟨14, true, (11367/31250)⟩⟩, ⟨.polynomial 65, [109, 10, 93], ⟨56, true, (168779/500000)⟩⟩, ⟨.polynomial 67, [107, 102, 13], ⟨237, true, (307847/1000000)⟩⟩]
def state66 : List Endpoint := [⟨237, true, (307847/1000000)⟩, ⟨56, true, (168779/500000)⟩, ⟨14, true, (11367/31250)⟩, ⟨38, true, (308537/1000000)⟩, ⟨13, true, (68377/200000)⟩, ⟨25, true, (93617/250000)⟩, ⟨24, true, (354591/1000000)⟩, ⟨249, true, (364333/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 1, [106, 105, 33], ⟨245, true, (409927/1000000)⟩⟩, ⟨.polynomial 68, [86, 16, 98], ⟨247, false, (511823/1000000)⟩⟩, ⟨.polynomial 72, [106, 58, 19], ⟨259, true, (21903/50000)⟩⟩, ⟨.polynomial 73, [106, 68, 40], ⟨278, true, (376777/1000000)⟩⟩, ⟨.polynomial 74, [69, 27, 57], ⟨289, true, (24277/50000)⟩⟩, ⟨.polynomial 117, [35, 15, 102], ⟨134, true, (521373/1000000)⟩⟩, ⟨.polynomial 123, [36, 57, 70], ⟨349, true, (493821/1000000)⟩⟩, ⟨.polynomial 75, [104, 34, 66], ⟨148, true, (11111/25000)⟩⟩]
def state67 : List Endpoint := [⟨148, true, (11111/25000)⟩, ⟨349, true, (493821/1000000)⟩, ⟨134, true, (521373/1000000)⟩, ⟨289, true, (24277/50000)⟩, ⟨278, true, (376777/1000000)⟩, ⟨259, true, (21903/50000)⟩, ⟨247, false, (511823/1000000)⟩, ⟨245, true, (409927/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 76, [35, 72, 102], ⟨489, true, (409341/1000000)⟩⟩, ⟨.polynomial 77, [63, 104, 49], ⟨156, true, (78027/200000)⟩⟩, ⟨.polynomial 78, [105, 27, 46], ⟨569, true, (44407/125000)⟩⟩, ⟨.polynomial 3, [17, 78, 125, 18, 96], ⟨29, true, (12131/100000)⟩⟩, ⟨.polynomial 124, [18, 115, 23, 118, 10], ⟨26, true, (3947/40000)⟩⟩, ⟨.polynomial 79, [21, 116, 119, 28, 11], ⟨126, true, (190581/1000000)⟩⟩, ⟨.polynomial 95, [120, 70, 21, 117, 12], ⟨269, true, (170853/1000000)⟩⟩, ⟨.polynomial 7, [24, 116, 18, 117, 106], ⟨358, true, (25913/200000)⟩⟩]
def state68 : List Endpoint := [⟨358, true, (25913/200000)⟩, ⟨269, true, (170853/1000000)⟩, ⟨126, true, (190581/1000000)⟩, ⟨26, true, (3947/40000)⟩, ⟨29, true, (12131/100000)⟩, ⟨569, true, (44407/125000)⟩, ⟨156, true, (78027/200000)⟩, ⟨489, true, (409341/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 105, [71, 8, 24, 117, 60], ⟨248, true, (168179/1000000)⟩⟩, ⟨.polynomial 106, [16, 83, 25, 115, 100], ⟨145, true, (8209/62500)⟩⟩, ⟨.polynomial 13, [132, 84, 128, 26, 106], ⟨129, true, (109261/1000000)⟩⟩, ⟨.polynomial 107, [67, 57, 0, 29, 51], ⟨139, true, (34321/250000)⟩⟩, ⟨.polynomial 118, [28, 116, 1, 2, 102], ⟨149, true, (105371/1000000)⟩⟩, ⟨.polynomial 96, [67, 59, 2, 80, 53], ⟨189, true, (6143/40000)⟩⟩, ⟨.polynomial 108, [128, 12, 127, 64, 56], ⟨456, true, (234229/1000000)⟩⟩, ⟨.polynomial 98, [129, 63, 126, 65, 57], ⟨467, true, (35041/200000)⟩⟩]
def state69 : List Endpoint := [⟨467, true, (35041/200000)⟩, ⟨456, true, (234229/1000000)⟩, ⟨189, true, (6143/40000)⟩, ⟨149, true, (105371/1000000)⟩, ⟨139, true, (34321/250000)⟩, ⟨129, true, (109261/1000000)⟩, ⟨145, true, (8209/62500)⟩, ⟨248, true, (168179/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨467, true, (35041/200000)⟩, ⟨456, true, (234229/1000000)⟩, ⟨189, true, (6143/40000)⟩, ⟨149, true, (105371/1000000)⟩, ⟨139, true, (34321/250000)⟩, ⟨129, true, (109261/1000000)⟩, ⟨145, true, (8209/62500)⟩, ⟨248, true, (168179/1000000)⟩, ⟨358, true, (25913/200000)⟩, ⟨269, true, (170853/1000000)⟩, ⟨126, true, (190581/1000000)⟩, ⟨26, true, (3947/40000)⟩, ⟨29, true, (12131/100000)⟩, ⟨569, true, (44407/125000)⟩, ⟨489, true, (409341/1000000)⟩, ⟨148, true, (11111/25000)⟩, ⟨349, true, (493821/1000000)⟩, ⟨134, true, (521373/1000000)⟩, ⟨289, true, (24277/50000)⟩, ⟨278, true, (376777/1000000)⟩, ⟨259, true, (21903/50000)⟩, ⟨247, false, (511823/1000000)⟩, ⟨245, true, (409927/1000000)⟩, ⟨237, true, (307847/1000000)⟩, ⟨56, true, (168779/500000)⟩, ⟨14, true, (11367/31250)⟩, ⟨38, true, (308537/1000000)⟩, ⟨13, true, (68377/200000)⟩, ⟨25, true, (93617/250000)⟩, ⟨249, true, (364333/500000)⟩, ⟨124, true, (389267/500000)⟩, ⟨35, true, (721697/1000000)⟩, ⟨137, true, (40831/200000)⟩, ⟨27, true, (47117/250000)⟩, ⟨67, true, (75779/500000)⟩, ⟨37, true, (394993/1000000)⟩, ⟨127, true, (135163/500000)⟩, ⟨678, false, (388077/1000000)⟩, ⟨579, true, (417/3125)⟩, ⟨467, false, (324531/1000000)⟩, ⟨17, true, (11109/62500)⟩, ⟨56, false, (118137/200000)⟩, ⟨168, false, (214039/500000)⟩, ⟨167, false, (12917/50000)⟩, ⟨69, true, (43167/250000)⟩, ⟨16, true, (31177/200000)⟩, ⟨46, false, (41823/100000)⟩, ⟨379, false, (311291/1000000)⟩, ⟨137, false, (48439/125000)⟩, ⟨279, false, (192987/500000)⟩, ⟨127, false, (429131/1000000)⟩, ⟨678, true, (36961/200000)⟩, ⟨179, true, (98423/1000000)⟩, ⟨169, true, (53991/500000)⟩, ⟨469, true, (221367/500000)⟩, ⟨146, true, (448981/1000000)⟩, ⟨368, true, (122537/1000000)⟩, ⟨134, false, (435439/500000)⟩, ⟨468, true, (92439/500000)⟩, ⟨247, true, (176509/500000)⟩, ⟨34, true, (434633/1000000)⟩, ⟨379, true, (148851/1000000)⟩, ⟨48, true, (282761/1000000)⟩, ⟨234, true, (166637/1000000)⟩, ⟨279, true, (10581/50000)⟩, ⟨178, true, (155851/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 53, 55, 56, 61, 62, 63, 65, 66, 67, 68, 69, 71, 73, 75, 76, 79, 80, 83, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 109, [95, 51, 92, 58, 39], ⟨268, true, (105939/1000000)⟩⟩, ⟨.polynomial 110, [36, 53, 41, 62, 49], ⟨79, true, (84299/500000)⟩⟩, ⟨.polynomial 81, [25, 90, 61, 34, 52], ⟨347, true, (11733/50000)⟩⟩, ⟨.polynomial 111, [62, 68, 22, 91, 53], ⟨478, true, (104931/500000)⟩⟩, ⟨.polynomial 119, [63, 56, 68, 92, 54], ⟨479, true, (126827/1000000)⟩⟩, ⟨.polynomial 120, [98, 90, 24, 43, 54], ⟨578, true, (38167/250000)⟩⟩, ⟨.polynomial 122, [23, 104, 21, 108, 97, 51, 52], ⟨138, true, (249427/1000000)⟩⟩, ⟨.polynomial 125, [98, 51, 21, 109, 23, 105, 53], ⟨389, true, (239227/1000000)⟩⟩]
def state70 : List Endpoint := [⟨389, true, (239227/1000000)⟩, ⟨138, true, (249427/1000000)⟩, ⟨578, true, (38167/250000)⟩, ⟨479, true, (126827/1000000)⟩, ⟨478, true, (104931/500000)⟩, ⟨347, true, (11733/50000)⟩, ⟨79, true, (84299/500000)⟩, ⟨268, true, (105939/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 126, [23, 43, 1, 109, 99, 48, 65], ⟨78, true, (61799/250000)⟩⟩, ⟨.polynomial 127, [99, 38, 62, 72, 13, 104, 85], ⟨369, true, (112583/1000000)⟩⟩, ⟨.polynomial 21, [62, 73, 71, 40, 14, 69, 84], ⟨137, true, (51571/250000)⟩⟩, ⟨.polynomial 22, [96, 41, 13, 70, 63, 18, 85], ⟨178, true, (40849/250000)⟩⟩, ⟨.polynomial 128, [70, 115, 110, 42, 74, 22, 84], ⟨46, true, (42923/250000)⟩⟩, ⟨.polynomial 27, [43, 69, 28, 110, 20, 103, 85], ⟨346, true, (91163/500000)⟩⟩, ⟨.polynomial 31, [33, 17, 99, 44, 32, 102, 83], ⟨279, true, (216767/1000000)⟩⟩, ⟨.polynomial 99, [106, 60, 77, 105, 41, 70, 97], ⟨168, true, (108851/500000)⟩⟩]
def state71 : List Endpoint := [⟨168, true, (108851/500000)⟩, ⟨279, true, (216767/1000000)⟩, ⟨346, true, (91163/500000)⟩, ⟨46, true, (42923/250000)⟩, ⟨178, true, (40849/250000)⟩, ⟨137, true, (51571/250000)⟩, ⟨369, true, (112583/1000000)⟩, ⟨78, true, (61799/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 112, [107, 26, 23, 106, 112, 71, 58], ⟨234, true, (175481/1000000)⟩⟩, ⟨.polynomial 100, [77, 5, 108, 57, 43, 105, 65], ⟨48, true, (4687/15625)⟩⟩, ⟨.polynomial 87, [40, 70, 107, 54, 38, 106, 92], ⟨157, true, (7577/62500)⟩⟩, ⟨.polynomial 101, [110, 63, 1, 9, 45, 73, 101], ⟨689, true, (226331/1000000)⟩⟩, ⟨.polynomial 90, [80, 105, 111, 18, 46, 15, 67], ⟨48, true, (305923/1000000)⟩⟩, ⟨.polynomial 37, [52, 106, 29, 19, 47, 59, 99], ⟨379, true, (75293/500000)⟩⟩, ⟨.polynomial 39, [33, 9, 117], ⟨24, true, (363367/1000000)⟩⟩, ⟨.polynomial 113, [34, 121, 22], ⟨28, true, (148807/500000)⟩⟩]
def state72 : List Endpoint := [⟨28, true, (148807/500000)⟩, ⟨24, true, (363367/1000000)⟩, ⟨379, true, (75293/500000)⟩, ⟨48, true, (305923/1000000)⟩, ⟨689, true, (226331/1000000)⟩, ⟨157, true, (7577/62500)⟩, ⟨48, true, (4687/15625)⟩, ⟨234, true, (175481/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨28, true, (148807/500000)⟩, ⟨24, true, (363367/1000000)⟩, ⟨379, true, (75293/500000)⟩, ⟨48, true, (305923/1000000)⟩, ⟨689, true, (226331/1000000)⟩, ⟨157, true, (7577/62500)⟩, ⟨234, true, (175481/1000000)⟩, ⟨168, true, (108851/500000)⟩, ⟨279, true, (216767/1000000)⟩, ⟨346, true, (91163/500000)⟩, ⟨46, true, (42923/250000)⟩, ⟨178, true, (40849/250000)⟩, ⟨137, true, (51571/250000)⟩, ⟨369, true, (112583/1000000)⟩, ⟨78, true, (61799/250000)⟩, ⟨389, true, (239227/1000000)⟩, ⟨138, true, (249427/1000000)⟩, ⟨578, true, (38167/250000)⟩, ⟨479, true, (126827/1000000)⟩, ⟨478, true, (104931/500000)⟩, ⟨347, true, (11733/50000)⟩, ⟨79, true, (84299/500000)⟩, ⟨268, true, (105939/1000000)⟩, ⟨467, true, (35041/200000)⟩, ⟨456, true, (234229/1000000)⟩, ⟨189, true, (6143/40000)⟩, ⟨149, true, (105371/1000000)⟩, ⟨139, true, (34321/250000)⟩, ⟨129, true, (109261/1000000)⟩, ⟨145, true, (8209/62500)⟩, ⟨248, true, (168179/1000000)⟩, ⟨358, true, (25913/200000)⟩, ⟨269, true, (170853/1000000)⟩, ⟨126, true, (190581/1000000)⟩, ⟨26, true, (3947/40000)⟩, ⟨29, true, (12131/100000)⟩, ⟨569, true, (44407/125000)⟩, ⟨247, false, (511823/1000000)⟩, ⟨56, true, (168779/500000)⟩, ⟨14, true, (11367/31250)⟩, ⟨38, true, (308537/1000000)⟩, ⟨13, true, (68377/200000)⟩, ⟨25, true, (93617/250000)⟩, ⟨249, true, (364333/500000)⟩, ⟨124, true, (389267/500000)⟩, ⟨35, true, (721697/1000000)⟩, ⟨27, true, (47117/250000)⟩, ⟨67, true, (75779/500000)⟩, ⟨127, true, (135163/500000)⟩, ⟨678, false, (388077/1000000)⟩, ⟨17, true, (11109/62500)⟩, ⟨56, false, (118137/200000)⟩, ⟨167, false, (12917/50000)⟩, ⟨678, true, (36961/200000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨38, false, (27300896151/50000000000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 45, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 64, 65, 67, 75, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 91, [90, 10, 9], ⟨34, true, (223509/500000)⟩⟩, ⟨.polynomial 129, [70, 91, 39], ⟨356, false, (441077/1000000)⟩⟩, ⟨.polynomial 42, [91, 23, 20], ⟨49, true, (15537/40000)⟩⟩, ⟨.polynomial 45, [88, 36, 81], ⟨123, true, (376581/1000000)⟩⟩, ⟨.polynomial 46, [89, 36, 17], ⟨239, true, (94109/250000)⟩⟩, ⟨.polynomial 47, [88, 87, 29], ⟨245, true, (420229/1000000)⟩⟩, ⟨.polynomial 92, [70, 89, 39], ⟨146, false, (36973/62500)⟩⟩, ⟨.polynomial 48, [90, 87, 30], ⟨247, true, (72241/200000)⟩⟩]
def state73 : List Endpoint := [⟨247, true, (72241/200000)⟩, ⟨146, false, (36973/62500)⟩, ⟨245, true, (420229/1000000)⟩, ⟨239, true, (94109/250000)⟩, ⟨123, true, (376581/1000000)⟩, ⟨49, true, (15537/40000)⟩, ⟨356, false, (441077/1000000)⟩, ⟨34, true, (223509/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 51, [41, 30, 15], ⟨128, true, (257111/500000)⟩⟩, ⟨.polynomial 114, [89, 31, 62], ⟨278, true, (5996/15625)⟩⟩, ⟨.polynomial 130, [32, 42, 14], ⟨289, true, (503123/1000000)⟩⟩, ⟨.polynomial 93, [31, 23, 87], ⟨134, true, (66743/125000)⟩⟩, ⟨.polynomial 52, [88, 31, 23], ⟨148, true, (233129/500000)⟩⟩, ⟨.polynomial 53, [31, 69, 86], ⟨478, false, (450153/1000000)⟩⟩, ⟨.polynomial 53, [33, 32, 87], ⟨489, true, (429689/1000000)⟩⟩, ⟨.polynomial 131, [39, 13], ⟨345, true, (66619/500000)⟩⟩]
def state74 : List Endpoint := [⟨345, true, (66619/500000)⟩, ⟨489, true, (429689/1000000)⟩, ⟨478, false, (450153/1000000)⟩, ⟨148, true, (233129/500000)⟩, ⟨134, true, (66743/125000)⟩, ⟨289, true, (503123/1000000)⟩, ⟨278, true, (5996/15625)⟩, ⟨128, true, (257111/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 102, [3, 9], ⟨468, true, (39327/200000)⟩⟩, ⟨.polynomial 132, [69, 66], ⟨168, false, (416243/1000000)⟩⟩, ⟨.polynomial 115, [47], ⟨134, false, (54291/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 102, 29, 53, 59, 103, 98], ⟨368, true, (61269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 42, 106, 54, 59, 64, 7], ⟨146, true, (456541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [92, 43, 107, 55, 18, 64, 6], ⟨469, true, (45649/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [93, 44, 108, 56, 72, 70, 33], ⟨167, true, (37049/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [91, 3, 109, 113, 110, 50, 48], ⟨169, true, (5543/50000)⟩⟩]
def state75 : List Endpoint := [⟨169, true, (5543/50000)⟩, ⟨167, true, (37049/200000)⟩, ⟨469, true, (45649/100000)⟩, ⟨146, true, (456541/1000000)⟩, ⟨368, true, (61269/500000)⟩, ⟨134, false, (54291/62500)⟩, ⟨168, false, (416243/1000000)⟩, ⟨468, true, (39327/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [75, 98, 71, 112, 64, 55, 4], ⟨378, true, (1229/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [91, 42, 39, 113, 112, 100, 50], ⟨179, true, (49759/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [91, 104, 59, 111, 16, 1, 37], ⟨678, true, (187693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [92, 105, 60, 112, 35, 29, 1], ⟨679, true, (131031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [93, 106, 61, 113, 17, 43, 53], ⟨689, true, (228143/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [93, 8, 62, 112, 93], ⟨246, false, (228027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [94, 9, 63, 113, 94], ⟨126, false, (40701/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [95, 107, 79, 23, 95], ⟨127, false, (26309/62500)⟩⟩]
def state76 : List Endpoint := [⟨127, false, (26309/62500)⟩, ⟨126, false, (40701/125000)⟩, ⟨246, false, (228027/1000000)⟩, ⟨689, true, (228143/1000000)⟩, ⟨679, true, (131031/1000000)⟩, ⟨678, true, (187693/1000000)⟩, ⟨179, true, (49759/500000)⟩, ⟨378, true, (1229/8000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [96, 108, 80, 24, 94, 60], ⟨279, false, (94091/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [97, 109, 81, 25, 39, 21], ⟨347, true, (9561/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [98, 110, 82, 26, 30, 15], ⟨137, false, (377803/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [99, 111, 83, 27, 119, 114, 51], ⟨378, true, (78781/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [100, 112, 84, 28, 31, 94, 63], ⟨379, false, (299029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [101, 113, 85, 29, 67, 24], ⟨478, true, (210313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [75, 61, 118, 121, 39, 84], ⟨26, true, (10027/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [76, 62, 119, 122, 111, 128], ⟨46, false, (83019/200000)⟩⟩]
def state77 : List Endpoint := [⟨46, false, (83019/200000)⟩, ⟨26, true, (10027/100000)⟩, ⟨478, true, (210313/1000000)⟩, ⟨379, false, (299029/1000000)⟩, ⟨378, true, (78781/500000)⟩, ⟨137, false, (377803/1000000)⟩, ⟨347, true, (9561/40000)⟩, ⟨279, false, (94091/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨46, false, (83019/200000)⟩, ⟨26, true, (10027/100000)⟩, ⟨478, true, (210313/1000000)⟩, ⟨379, false, (299029/1000000)⟩, ⟨378, true, (78781/500000)⟩, ⟨137, false, (377803/1000000)⟩, ⟨347, true, (9561/40000)⟩, ⟨279, false, (94091/250000)⟩, ⟨127, false, (26309/62500)⟩, ⟨126, false, (40701/125000)⟩, ⟨246, false, (228027/1000000)⟩, ⟨689, true, (228143/1000000)⟩, ⟨679, true, (131031/1000000)⟩, ⟨678, true, (187693/1000000)⟩, ⟨179, true, (49759/500000)⟩, ⟨169, true, (5543/50000)⟩, ⟨167, true, (37049/200000)⟩, ⟨469, true, (45649/100000)⟩, ⟨146, true, (456541/1000000)⟩, ⟨368, true, (61269/500000)⟩, ⟨134, false, (54291/62500)⟩, ⟨168, false, (416243/1000000)⟩, ⟨468, true, (39327/200000)⟩, ⟨345, true, (66619/500000)⟩, ⟨489, true, (429689/1000000)⟩, ⟨478, false, (450153/1000000)⟩, ⟨134, true, (66743/125000)⟩, ⟨128, true, (257111/500000)⟩, ⟨247, true, (72241/200000)⟩, ⟨146, false, (36973/62500)⟩, ⟨245, true, (420229/1000000)⟩, ⟨123, true, (376581/1000000)⟩, ⟨34, true, (223509/500000)⟩, ⟨28, true, (148807/500000)⟩, ⟨379, true, (75293/500000)⟩, ⟨48, true, (305923/1000000)⟩, ⟨157, true, (7577/62500)⟩, ⟨234, true, (175481/1000000)⟩, ⟨279, true, (216767/1000000)⟩, ⟨346, true, (91163/500000)⟩, ⟨46, true, (42923/250000)⟩, ⟨178, true, (40849/250000)⟩, ⟨369, true, (112583/1000000)⟩, ⟨138, true, (249427/1000000)⟩, ⟨578, true, (38167/250000)⟩, ⟨479, true, (126827/1000000)⟩, ⟨268, true, (105939/1000000)⟩, ⟨467, true, (35041/200000)⟩, ⟨149, true, (105371/1000000)⟩, ⟨139, true, (34321/250000)⟩, ⟨129, true, (109261/1000000)⟩, ⟨29, true, (12131/100000)⟩, ⟨569, true, (44407/125000)⟩, ⟨247, false, (511823/1000000)⟩, ⟨56, true, (168779/500000)⟩, ⟨14, true, (11367/31250)⟩, ⟨38, true, (308537/1000000)⟩, ⟨13, true, (68377/200000)⟩, ⟨25, true, (93617/250000)⟩, ⟨249, true, (364333/500000)⟩, ⟨124, true, (389267/500000)⟩, ⟨35, true, (721697/1000000)⟩, ⟨17, true, (11109/62500)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨289, false, (43811/50000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨248, false, (15867862279/25000000000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 33, 34, 36, 39, 40, 42, 43, 45, 46, 48, 49, 50, 51, 53, 56, 57, 58, 62, 63, 66, 67, 68, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 90, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [53, 47, 88, 91, 99, 55, 62], ⟨16, true, (157593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [54, 48, 89, 92, 60, 39], ⟨269, true, (42947/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,8, false⟩, [55, 49, 90, 93, 74, 27], ⟨468, false, (9717/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [56, 50, 91, 94, 11, 87], ⟨167, false, (3923/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 8,9, true⟩, [57, 51, 92, 95, 72, 28, 85], ⟨689, false, (231411/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [76, 22, 3, 96, 76], ⟨469, false, (76429/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [73, 51, 40, 12, 63, 61, 101], ⟨17, true, (180929/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [36, 23, 54, 91, 80, 17], ⟨247, false, (499369/1000000)⟩⟩]
def state78 : List Endpoint := [⟨247, false, (499369/1000000)⟩, ⟨17, true, (180929/1000000)⟩, ⟨469, false, (76429/125000)⟩, ⟨689, false, (231411/500000)⟩, ⟨167, false, (3923/15625)⟩, ⟨468, false, (9717/20000)⟩, ⟨269, true, (42947/250000)⟩, ⟨16, true, (157593/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [37, 24, 55, 92, 37], ⟨467, false, (313323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [38, 25, 56, 93, 94, 92, 61], ⟨579, true, (134229/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 6,8, true⟩, [4, 22, 55, 57, 7, 5], ⟨678, false, (189237/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [76, 92, 56, 13, 71, 38, 61], ⟨127, true, (139411/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [77, 93, 57, 14, 38, 55, 61], ⟨137, true, (213573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [78, 94, 58, 15, 52, 32, 55], ⟨367, true, (31037/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [78, 55, 58, 50, 75, 71, 70], ⟨37, true, (99959/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [79, 56, 59, 51, 69, 14, 109], ⟨67, true, (155653/1000000)⟩⟩]
def state79 : List Endpoint := [⟨67, true, (155653/1000000)⟩, ⟨37, true, (99959/250000)⟩, ⟨367, true, (31037/250000)⟩, ⟨137, true, (213573/1000000)⟩, ⟨127, true, (139411/500000)⟩, ⟨678, false, (189237/500000)⟩, ⟨579, true, (134229/1000000)⟩, ⟨467, false, (313323/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [79, 97, 6, 60, 74, 49, 67], ⟨27, true, (191921/1000000)⟩⟩, ⟨.polynomial 58, [3, 99], ⟨35, true, (361999/500000)⟩⟩, ⟨.polynomial 59, [106, 34], ⟨124, true, (157019/200000)⟩⟩, ⟨.polynomial 60, [107, 31], ⟨249, true, (730881/1000000)⟩⟩, ⟨.polynomial 103, [21, 60, 111], ⟨24, true, (182481/500000)⟩⟩, ⟨.polynomial 61, [4, 117, 110], ⟨25, true, (377921/1000000)⟩⟩, ⟨.polynomial 62, [120, 21, 108], ⟨13, true, (343593/1000000)⟩⟩, ⟨.polynomial 63, [121, 117, 42], ⟨38, true, (154269/500000)⟩⟩]
def state80 : List Endpoint := [⟨38, true, (154269/500000)⟩, ⟨13, true, (343593/1000000)⟩, ⟨25, true, (377921/1000000)⟩, ⟨24, true, (182481/500000)⟩, ⟨249, true, (730881/1000000)⟩, ⟨124, true, (157019/200000)⟩, ⟨35, true, (361999/500000)⟩, ⟨27, true, (191921/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨38, true, (154269/500000)⟩, ⟨13, true, (343593/1000000)⟩, ⟨25, true, (377921/1000000)⟩, ⟨24, true, (182481/500000)⟩, ⟨249, true, (730881/1000000)⟩, ⟨124, true, (157019/200000)⟩, ⟨35, true, (361999/500000)⟩, ⟨27, true, (191921/1000000)⟩, ⟨67, true, (155653/1000000)⟩, ⟨37, true, (99959/250000)⟩, ⟨367, true, (31037/250000)⟩, ⟨137, true, (213573/1000000)⟩, ⟨127, true, (139411/500000)⟩, ⟨678, false, (189237/500000)⟩, ⟨579, true, (134229/1000000)⟩, ⟨467, false, (313323/1000000)⟩, ⟨247, false, (499369/1000000)⟩, ⟨17, true, (180929/1000000)⟩, ⟨167, false, (3923/15625)⟩, ⟨269, true, (42947/250000)⟩, ⟨16, true, (157593/1000000)⟩, ⟨46, false, (83019/200000)⟩, ⟨478, true, (210313/1000000)⟩, ⟨379, false, (299029/1000000)⟩, ⟨378, true, (78781/500000)⟩, ⟨137, false, (377803/1000000)⟩, ⟨347, true, (9561/40000)⟩, ⟨279, false, (94091/250000)⟩, ⟨127, false, (26309/62500)⟩, ⟨126, false, (40701/125000)⟩, ⟨689, true, (228143/1000000)⟩, ⟨679, true, (131031/1000000)⟩, ⟨678, true, (187693/1000000)⟩, ⟨179, true, (49759/500000)⟩, ⟨169, true, (5543/50000)⟩, ⟨167, true, (37049/200000)⟩, ⟨146, true, (456541/1000000)⟩, ⟨368, true, (61269/500000)⟩, ⟨134, false, (54291/62500)⟩, ⟨168, false, (416243/1000000)⟩, ⟨468, true, (39327/200000)⟩, ⟨345, true, (66619/500000)⟩, ⟨128, true, (257111/500000)⟩, ⟨247, true, (72241/200000)⟩, ⟨245, true, (420229/1000000)⟩, ⟨123, true, (376581/1000000)⟩, ⟨34, true, (223509/500000)⟩, ⟨379, true, (75293/500000)⟩, ⟨48, true, (305923/1000000)⟩, ⟨157, true, (7577/62500)⟩, ⟨234, true, (175481/1000000)⟩, ⟨279, true, (216767/1000000)⟩, ⟨178, true, (40849/250000)⟩, ⟨268, true, (105939/1000000)⟩, ⟨149, true, (105371/1000000)⟩, ⟨129, true, (109261/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨125, false, (82331586991/100000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 65, 70, 72, 74, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 64, [88, 17, 75], ⟨14, true, (366929/1000000)⟩⟩, ⟨.polynomial 65, [88, 9, 74], ⟨56, true, (341653/1000000)⟩⟩, ⟨.polynomial 67, [86, 81, 12], ⟨237, true, (77537/250000)⟩⟩, ⟨.polynomial 72, [83, 54, 17], ⟨259, true, (110999/250000)⟩⟩, ⟨.polynomial 73, [83, 57, 36], ⟨278, true, (48329/125000)⟩⟩, ⟨.polynomial 74, [58, 24, 35], ⟨289, true, (50587/100000)⟩⟩, ⟨.polynomial 117, [32, 17, 81], ⟨134, true, (272799/500000)⟩⟩, ⟨.polynomial 75, [82, 29, 59], ⟨148, true, (466709/1000000)⟩⟩]
def state81 : List Endpoint := [⟨148, true, (466709/1000000)⟩, ⟨134, true, (272799/500000)⟩, ⟨289, true, (50587/100000)⟩, ⟨278, true, (48329/125000)⟩, ⟨259, true, (110999/250000)⟩, ⟨237, true, (77537/250000)⟩, ⟨56, true, (341653/1000000)⟩, ⟨14, true, (366929/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 77, [57, 81, 43], ⟨156, true, (399477/1000000)⟩⟩, ⟨.polynomial 78, [82, 23, 40], ⟨569, true, (17913/50000)⟩⟩, ⟨.polynomial 3, [13, 65, 100, 14, 74], ⟨29, true, (123233/1000000)⟩⟩, ⟨.polynomial 124, [14, 90, 18, 93, 27], ⟨26, true, (103711/1000000)⟩⟩, ⟨.polynomial 79, [17, 91, 94, 24, 28], ⟨126, true, (99069/500000)⟩⟩, ⟨.polynomial 7, [19, 91, 13, 54, 82], ⟨358, true, (2633/20000)⟩⟩, ⟨.polynomial 105, [64, 6, 19, 92, 52], ⟨248, true, (35667/200000)⟩⟩, ⟨.polynomial 106, [59, 69, 20, 91, 78], ⟨145, true, (133863/1000000)⟩⟩]
def state82 : List Endpoint := [⟨145, true, (133863/1000000)⟩, ⟨248, true, (35667/200000)⟩, ⟨358, true, (2633/20000)⟩, ⟨126, true, (99069/500000)⟩, ⟨26, true, (103711/1000000)⟩, ⟨29, true, (123233/1000000)⟩, ⟨569, true, (17913/50000)⟩, ⟨156, true, (399477/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 13, [106, 70, 102, 21, 83], ⟨129, true, (27557/250000)⟩⟩, ⟨.polynomial 107, [62, 50, 0, 28, 45], ⟨139, true, (28991/200000)⟩⟩, ⟨.polynomial 118, [23, 92, 1, 2, 80], ⟨149, true, (26651/250000)⟩⟩, ⟨.polynomial 96, [61, 52, 2, 71, 47], ⟨189, true, (164357/1000000)⟩⟩, ⟨.polynomial 108, [102, 11, 101, 56, 49], ⟨456, true, (48899/200000)⟩⟩, ⟨.polynomial 98, [103, 56, 100, 57, 50], ⟨467, true, (91653/500000)⟩⟩, ⟨.polynomial 109, [104, 54, 101, 62, 37], ⟨268, true, (4563/40000)⟩⟩, ⟨.polynomial 110, [32, 56, 40, 70, 48], ⟨79, true, (177437/1000000)⟩⟩]
def state83 : List Endpoint := [⟨79, true, (177437/1000000)⟩, ⟨268, true, (4563/40000)⟩, ⟨467, true, (91653/500000)⟩, ⟨456, true, (48899/200000)⟩, ⟨189, true, (164357/1000000)⟩, ⟨149, true, (26651/250000)⟩, ⟨139, true, (28991/200000)⟩, ⟨129, true, (27557/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 81, [21, 99, 67, 35, 52], ⟨347, true, (50357/200000)⟩⟩, ⟨.polynomial 119, [68, 58, 76, 100, 53], ⟨479, true, (26657/200000)⟩⟩, ⟨.polynomial 82, [69, 98, 21, 0, 53], ⟨478, true, (9047/40000)⟩⟩, ⟨.polynomial 120, [107, 99, 22, 41, 54], ⟨578, true, (160871/1000000)⟩⟩, ⟨.polynomial 122, [21, 113, 20, 117, 106, 48, 49], ⟨138, true, (26211/100000)⟩⟩, ⟨.polynomial 126, [21, 38, 0, 117, 107, 46, 67], ⟨78, true, (52451/200000)⟩⟩, ⟨.polynomial 127, [107, 34, 64, 80, 12, 112, 94], ⟨369, true, (57651/500000)⟩⟩, ⟨.polynomial 21, [64, 81, 78, 36, 13, 74, 94], ⟨137, true, (21461/100000)⟩⟩]
def state84 : List Endpoint := [⟨137, true, (21461/100000)⟩, ⟨369, true, (57651/500000)⟩, ⟨78, true, (52451/200000)⟩, ⟨138, true, (26211/100000)⟩, ⟨578, true, (160871/1000000)⟩, ⟨478, true, (9047/40000)⟩, ⟨479, true, (26657/200000)⟩, ⟨347, true, (50357/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨137, true, (21461/100000)⟩, ⟨369, true, (57651/500000)⟩, ⟨78, true, (52451/200000)⟩, ⟨138, true, (26211/100000)⟩, ⟨578, true, (160871/1000000)⟩, ⟨478, true, (9047/40000)⟩, ⟨479, true, (26657/200000)⟩, ⟨347, true, (50357/200000)⟩, ⟨79, true, (177437/1000000)⟩, ⟨268, true, (4563/40000)⟩, ⟨467, true, (91653/500000)⟩, ⟨456, true, (48899/200000)⟩, ⟨189, true, (164357/1000000)⟩, ⟨149, true, (26651/250000)⟩, ⟨139, true, (28991/200000)⟩, ⟨129, true, (27557/250000)⟩, ⟨145, true, (133863/1000000)⟩, ⟨248, true, (35667/200000)⟩, ⟨358, true, (2633/20000)⟩, ⟨126, true, (99069/500000)⟩, ⟨26, true, (103711/1000000)⟩, ⟨29, true, (123233/1000000)⟩, ⟨569, true, (17913/50000)⟩, ⟨148, true, (466709/1000000)⟩, ⟨289, true, (50587/100000)⟩, ⟨278, true, (48329/125000)⟩, ⟨259, true, (110999/250000)⟩, ⟨56, true, (341653/1000000)⟩, ⟨14, true, (366929/1000000)⟩, ⟨38, true, (154269/500000)⟩, ⟨13, true, (343593/1000000)⟩, ⟨25, true, (377921/1000000)⟩, ⟨124, true, (157019/200000)⟩, ⟨35, true, (361999/500000)⟩, ⟨27, true, (191921/1000000)⟩, ⟨127, true, (139411/500000)⟩, ⟨678, false, (189237/500000)⟩, ⟨579, true, (134229/1000000)⟩, ⟨247, false, (499369/1000000)⟩, ⟨17, true, (180929/1000000)⟩, ⟨167, false, (3923/15625)⟩, ⟨16, true, (157593/1000000)⟩, ⟨379, false, (299029/1000000)⟩, ⟨378, true, (78781/500000)⟩, ⟨678, true, (187693/1000000)⟩, ⟨179, true, (49759/500000)⟩, ⟨146, true, (456541/1000000)⟩, ⟨368, true, (61269/500000)⟩, ⟨168, false, (416243/1000000)⟩, ⟨468, true, (39327/200000)⟩, ⟨247, true, (72241/200000)⟩, ⟨245, true, (420229/1000000)⟩, ⟨34, true, (223509/500000)⟩, ⟨48, true, (305923/1000000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨148, false, (36273981761/50000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨35, false, (174327/200000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 30, 31, 32, 33, 34, 37, 38, 39, 44, 45, 46, 48, 49, 50, 52, 55, 56, 64, 65, 68, 69, 71, 72, 75, 76, 78, 80, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 22, [69, 32, 12, 50, 45, 17, 60], ⟨178, true, (34267/200000)⟩⟩, ⟨.polynomial 128, [50, 88, 83, 33, 54, 20, 60], ⟨46, true, (181779/1000000)⟩⟩, ⟨.polynomial 27, [34, 49, 25, 83, 19, 76, 61], ⟨346, true, (186897/1000000)⟩⟩, ⟨.polynomial 31, [28, 16, 72, 35, 27, 75, 60], ⟨279, true, (111151/500000)⟩⟩, ⟨.polynomial 99, [79, 45, 57, 78, 33, 50, 70], ⟨168, true, (111671/500000)⟩⟩, ⟨.polynomial 112, [80, 24, 22, 79, 85, 51, 53], ⟨234, true, (186117/1000000)⟩⟩, ⟨.polynomial 87, [57, 51, 79, 41, 32, 78, 66], ⟨157, true, (62223/500000)⟩⟩, ⟨.polynomial 90, [59, 76, 82, 15, 36, 13, 49], ⟨48, true, (331733/1000000)⟩⟩]
def state85 : List Endpoint := [⟨48, true, (331733/1000000)⟩, ⟨157, true, (62223/500000)⟩, ⟨234, true, (186117/1000000)⟩, ⟨168, true, (111671/500000)⟩, ⟨279, true, (111151/500000)⟩, ⟨346, true, (186897/1000000)⟩, ⟨46, true, (181779/1000000)⟩, ⟨178, true, (34267/200000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 37, [41, 77, 26, 16, 37, 45, 71], ⟨379, true, (152869/1000000)⟩⟩, ⟨.polynomial 39, [29, 7, 88], ⟨24, true, (37849/100000)⟩⟩, ⟨.polynomial 113, [30, 92, 19], ⟨28, true, (155393/500000)⟩⟩, ⟨.polynomial 129, [76, 97, 38], ⟨356, false, (218491/500000)⟩⟩, ⟨.polynomial 45, [93, 31, 86], ⟨123, true, (192069/500000)⟩⟩, ⟨.polynomial 92, [74, 92, 32], ⟨146, false, (584011/1000000)⟩⟩, ⟨.polynomial 48, [93, 90, 24], ⟨247, true, (184653/500000)⟩⟩, ⟨.polynomial 133, [0, 75, 11], ⟨479, false, (71153/250000)⟩⟩]
def state86 : List Endpoint := [⟨479, false, (71153/250000)⟩, ⟨247, true, (184653/500000)⟩, ⟨146, false, (584011/1000000)⟩, ⟨123, true, (192069/500000)⟩, ⟨356, false, (218491/500000)⟩, ⟨28, true, (155393/500000)⟩, ⟨24, true, (37849/100000)⟩, ⟨379, true, (152869/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 51, [35, 25, 11], ⟨128, true, (107111/200000)⟩⟩, ⟨.polynomial 114, [93, 26, 61], ⟨278, true, (24673/62500)⟩⟩, ⟨.polynomial 93, [25, 18, 90], ⟨134, true, (111879/200000)⟩⟩, ⟨.polynomial 52, [91, 24, 18], ⟨148, true, (49051/100000)⟩⟩, ⟨.polynomial 131, [31, 8], ⟨345, true, (140057/1000000)⟩⟩, ⟨.polynomial 102, [1, 7], ⟨468, true, (210487/1000000)⟩⟩, ⟨.polynomial 132, [62, 58], ⟨168, false, (79701/200000)⟩⟩, ⟨.polynomial 115, [39], ⟨134, false, (866137/1000000)⟩⟩]
def state87 : List Endpoint := [⟨134, false, (866137/1000000)⟩, ⟨168, false, (79701/200000)⟩, ⟨468, true, (210487/1000000)⟩, ⟨345, true, (140057/1000000)⟩, ⟨148, true, (49051/100000)⟩, ⟨134, true, (111879/200000)⟩, ⟨278, true, (24673/62500)⟩, ⟨128, true, (107111/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 33, 106, 44, 52, 56, 4], ⟨146, true, (7273/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [92, 34, 107, 45, 64, 60, 24], ⟨167, true, (24059/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [93, 35, 108, 46, 34, 22, 95], ⟨679, true, (5371/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [90, 31, 29, 111, 110, 98, 39], ⟨179, true, (100679/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [90, 102, 47, 109, 10, 71, 27], ⟨678, true, (38641/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [90, 4, 48, 108, 90], ⟨246, false, (211539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [91, 5, 49, 109, 91], ⟨126, false, (316677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [92, 103, 66, 16, 92], ⟨127, false, (412843/1000000)⟩⟩]
def state88 : List Endpoint := [⟨127, false, (412843/1000000)⟩, ⟨126, false, (316677/1000000)⟩, ⟨246, false, (211539/1000000)⟩, ⟨678, true, (38641/200000)⟩, ⟨179, true, (100679/1000000)⟩, ⟨679, true, (5371/40000)⟩, ⟨167, true, (24059/125000)⟩, ⟨146, true, (7273/15625)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨127, false, (412843/1000000)⟩, ⟨126, false, (316677/1000000)⟩, ⟨246, false, (211539/1000000)⟩, ⟨678, true, (38641/200000)⟩, ⟨179, true, (100679/1000000)⟩, ⟨679, true, (5371/40000)⟩, ⟨167, true, (24059/125000)⟩, ⟨134, false, (866137/1000000)⟩, ⟨168, false, (79701/200000)⟩, ⟨468, true, (210487/1000000)⟩, ⟨345, true, (140057/1000000)⟩, ⟨148, true, (49051/100000)⟩, ⟨134, true, (111879/200000)⟩, ⟨128, true, (107111/200000)⟩, ⟨479, false, (71153/250000)⟩, ⟨247, true, (184653/500000)⟩, ⟨146, false, (584011/1000000)⟩, ⟨123, true, (192069/500000)⟩, ⟨356, false, (218491/500000)⟩, ⟨28, true, (155393/500000)⟩, ⟨24, true, (37849/100000)⟩, ⟨379, true, (152869/1000000)⟩, ⟨48, true, (331733/1000000)⟩, ⟨157, true, (62223/500000)⟩, ⟨234, true, (186117/1000000)⟩, ⟨279, true, (111151/500000)⟩, ⟨346, true, (186897/1000000)⟩, ⟨46, true, (181779/1000000)⟩, ⟨178, true, (34267/200000)⟩, ⟨369, true, (57651/500000)⟩, ⟨138, true, (26211/100000)⟩, ⟨578, true, (160871/1000000)⟩, ⟨478, true, (9047/40000)⟩, ⟨479, true, (26657/200000)⟩, ⟨268, true, (4563/40000)⟩, ⟨467, true, (91653/500000)⟩, ⟨149, true, (26651/250000)⟩, ⟨139, true, (28991/200000)⟩, ⟨129, true, (27557/250000)⟩, ⟨126, true, (99069/500000)⟩, ⟨29, true, (123233/1000000)⟩, ⟨569, true, (17913/50000)⟩, ⟨56, true, (341653/1000000)⟩, ⟨14, true, (366929/1000000)⟩, ⟨38, true, (154269/500000)⟩, ⟨13, true, (343593/1000000)⟩, ⟨25, true, (377921/1000000)⟩, ⟨124, true, (157019/200000)⟩, ⟨35, true, (361999/500000)⟩, ⟨27, true, (191921/1000000)⟩, ⟨127, true, (139411/500000)⟩, ⟨247, false, (499369/1000000)⟩, ⟨17, true, (180929/1000000)⟩, ⟨368, true, (61269/500000)⟩, ⟨589, false, (133713715541/200000000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨489, false, (66997918069/100000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨24, false, (169650369489/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 35, 36, 37, 38, 41, 42, 45, 46, 47, 51, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 79, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [60, 70, 50, 15, 59, 38], ⟨279, false, (366833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [61, 71, 51, 16, 25, 13], ⟨347, true, (127919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 72, 52, 17, 19, 9], ⟨137, false, (367771/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 73, 53, 18, 81, 76, 33], ⟨378, true, (164363/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,2, false⟩, [55, 39, 78, 81, 24, 53], ⟨26, true, (10623/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,4, false⟩, [56, 40, 79, 82, 71, 88], ⟨46, false, (408523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [57, 41, 80, 83, 91, 49, 58], ⟨16, true, (16039/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [58, 42, 81, 84, 66, 21], ⟨469, false, (30143/50000)⟩⟩]
def state89 : List Endpoint := [⟨469, false, (30143/50000)⟩, ⟨16, true, (16039/100000)⟩, ⟨46, false, (408523/1000000)⟩, ⟨26, true, (10623/100000)⟩, ⟨378, true, (164363/1000000)⟩, ⟨137, false, (367771/1000000)⟩, ⟨347, true, (127919/500000)⟩, ⟨279, false, (366833/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 41, 29, 6, 53, 51, 89], ⟨17, true, (184503/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [25, 15, 44, 79, 69, 11], ⟨247, false, (120263/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [26, 16, 45, 80, 57, 49], ⟨127, true, (58059/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [27, 17, 46, 81, 82, 80, 52], ⟨579, true, (3381/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [68, 79, 45, 44, 24, 42, 49], ⟨137, true, (22579/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [69, 80, 46, 45, 39, 66, 42], ⟨367, true, (126679/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [69, 42, 45, 37, 62, 59, 58], ⟨37, true, (405147/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [70, 43, 46, 38, 57, 8, 95], ⟨67, true, (160209/1000000)⟩⟩]
def state90 : List Endpoint := [⟨67, true, (160209/1000000)⟩, ⟨37, true, (405147/1000000)⟩, ⟨367, true, (126679/1000000)⟩, ⟨137, true, (22579/100000)⟩, ⟨579, true, (3381/25000)⟩, ⟨127, true, (58059/200000)⟩, ⟨247, false, (120263/250000)⟩, ⟨17, true, (184503/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [70, 83, 4, 47, 62, 35, 56], ⟨27, true, (196599/1000000)⟩⟩, ⟨.polynomial 58, [3, 85], ⟨35, true, (726529/1000000)⟩⟩, ⟨.polynomial 59, [92, 24], ⟨124, true, (396161/500000)⟩⟩, ⟨.polynomial 103, [14, 46, 96], ⟨24, true, (381009/1000000)⟩⟩, ⟨.polynomial 64, [103, 11, 90], ⟨14, true, (370503/1000000)⟩⟩, ⟨.polynomial 65, [103, 5, 89], ⟨56, true, (346209/1000000)⟩⟩, ⟨.polynomial 67, [101, 96, 8], ⟨237, true, (312679/1000000)⟩⟩, ⟨.polynomial 69, [13, 100, 97], ⟨467, false, (73763/250000)⟩⟩]
def state91 : List Endpoint := [⟨467, false, (73763/250000)⟩, ⟨237, true, (312679/1000000)⟩, ⟨56, true, (346209/1000000)⟩, ⟨14, true, (370503/1000000)⟩, ⟨24, true, (381009/1000000)⟩, ⟨124, true, (396161/500000)⟩, ⟨35, true, (726529/1000000)⟩, ⟨27, true, (196599/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨467, false, (73763/250000)⟩, ⟨237, true, (312679/1000000)⟩, ⟨56, true, (346209/1000000)⟩, ⟨14, true, (370503/1000000)⟩, ⟨24, true, (381009/1000000)⟩, ⟨124, true, (396161/500000)⟩, ⟨35, true, (726529/1000000)⟩, ⟨27, true, (196599/1000000)⟩, ⟨37, true, (405147/1000000)⟩, ⟨367, true, (126679/1000000)⟩, ⟨137, true, (22579/100000)⟩, ⟨579, true, (3381/25000)⟩, ⟨127, true, (58059/200000)⟩, ⟨247, false, (120263/250000)⟩, ⟨17, true, (184503/1000000)⟩, ⟨469, false, (30143/50000)⟩, ⟨46, false, (408523/1000000)⟩, ⟨378, true, (164363/1000000)⟩, ⟨137, false, (367771/1000000)⟩, ⟨347, true, (127919/500000)⟩, ⟨279, false, (366833/1000000)⟩, ⟨127, false, (412843/1000000)⟩, ⟨126, false, (316677/1000000)⟩, ⟨678, true, (38641/200000)⟩, ⟨179, true, (100679/1000000)⟩, ⟨679, true, (5371/40000)⟩, ⟨167, true, (24059/125000)⟩, ⟨134, false, (866137/1000000)⟩, ⟨168, false, (79701/200000)⟩, ⟨468, true, (210487/1000000)⟩, ⟨345, true, (140057/1000000)⟩, ⟨148, true, (49051/100000)⟩, ⟨128, true, (107111/200000)⟩, ⟨247, true, (184653/500000)⟩, ⟨146, false, (584011/1000000)⟩, ⟨356, false, (218491/500000)⟩, ⟨379, true, (152869/1000000)⟩, ⟨48, true, (331733/1000000)⟩, ⟨157, true, (62223/500000)⟩, ⟨234, true, (186117/1000000)⟩, ⟨279, true, (111151/500000)⟩, ⟨346, true, (186897/1000000)⟩, ⟨178, true, (34267/200000)⟩, ⟨268, true, (4563/40000)⟩, ⟨467, true, (91653/500000)⟩, ⟨149, true, (26651/250000)⟩, ⟨38, true, (154269/500000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨14, false, (75129/100000)⟩, ⟨34, false, (41184995739/50000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 42, 45, 46, 47, 48, 49, 50, 52, 58, 59, 60, 68, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 73, [64, 43, 23], ⟨278, true, (10007/25000)⟩⟩, ⟨.polynomial 117, [20, 11, 61], ⟨134, true, (143657/250000)⟩⟩, ⟨.polynomial 134, [62, 46, 28], ⟨146, true, (234389/500000)⟩⟩, ⟨.polynomial 77, [41, 61, 29], ⟨156, true, (204959/500000)⟩⟩, ⟨.polynomial 78, [62, 15, 29], ⟨569, true, (72503/200000)⟩⟩, ⟨.polynomial 124, [9, 69, 12, 72, 18], ⟨26, true, (55833/500000)⟩⟩, ⟨.polynomial 79, [11, 70, 73, 18, 19], ⟨126, true, (104649/500000)⟩⟩, ⟨.polynomial 7, [13, 70, 53, 37, 62], ⟨358, true, (13449/100000)⟩⟩]
def state92 : List Endpoint := [⟨358, true, (13449/100000)⟩, ⟨126, true, (104649/500000)⟩, ⟨26, true, (55833/500000)⟩, ⟨569, true, (72503/200000)⟩, ⟨156, true, (204959/500000)⟩, ⟨146, true, (234389/500000)⟩, ⟨134, true, (143657/250000)⟩, ⟨278, true, (10007/25000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 105, [47, 39, 13, 71, 35], ⟨248, true, (7619/40000)⟩⟩, ⟨.polynomial 13, [83, 54, 79, 14, 63], ⟨129, true, (4451/40000)⟩⟩, ⟨.polynomial 135, [15, 36, 3, 70, 44], ⟨127, true, (147227/500000)⟩⟩, ⟨.polynomial 96, [43, 35, 1, 53, 32], ⟨189, true, (11049/62500)⟩⟩, ⟨.polynomial 15, [85, 8, 14, 74, 47], ⟨16, true, (160921/1000000)⟩⟩, ⟨.polynomial 136, [80, 22, 77, 54, 13], ⟨236, true, (49419/500000)⟩⟩, ⟨.polynomial 108, [81, 10, 80, 11, 36], ⟨456, true, (5161/20000)⟩⟩, ⟨.polynomial 98, [82, 41, 79, 12, 37], ⟨467, true, (12137/62500)⟩⟩]
def state93 : List Endpoint := [⟨467, true, (12137/62500)⟩, ⟨456, true, (5161/20000)⟩, ⟨236, true, (49419/500000)⟩, ⟨16, true, (160921/1000000)⟩, ⟨189, true, (11049/62500)⟩, ⟨127, true, (147227/500000)⟩, ⟨129, true, (4451/40000)⟩, ⟨248, true, (7619/40000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 109, [83, 39, 80, 45, 16], ⟨268, true, (127243/1000000)⟩⟩, ⟨.polynomial 110, [25, 41, 31, 53, 35], ⟨79, true, (93801/500000)⟩⟩, ⟨.polynomial 81, [19, 78, 51, 28, 39], ⟨347, true, (54483/200000)⟩⟩, ⟨.polynomial 119, [52, 43, 59, 79, 40], ⟨479, true, (140139/1000000)⟩⟩, ⟨.polynomial 82, [53, 77, 19, 0, 40], ⟨478, true, (246543/1000000)⟩⟩, ⟨.polynomial 120, [86, 78, 20, 32, 41], ⟨578, true, (42787/250000)⟩⟩, ⟨.polynomial 137, [11, 79, 21, 46, 42], ⟨178, true, (184509/1000000)⟩⟩, ⟨.polynomial 122, [21, 92, 54, 96, 86, 10, 39], ⟨138, true, (279111/1000000)⟩⟩]
def state94 : List Endpoint := [⟨138, true, (279111/1000000)⟩, ⟨178, true, (184509/1000000)⟩, ⟨578, true, (42787/250000)⟩, ⟨478, true, (246543/1000000)⟩, ⟨479, true, (140139/1000000)⟩, ⟨347, true, (54483/200000)⟩, ⟨79, true, (93801/500000)⟩, ⟨268, true, (127243/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨138, true, (279111/1000000)⟩, ⟨178, true, (184509/1000000)⟩, ⟨578, true, (42787/250000)⟩, ⟨478, true, (246543/1000000)⟩, ⟨479, true, (140139/1000000)⟩, ⟨347, true, (54483/200000)⟩, ⟨79, true, (93801/500000)⟩, ⟨268, true, (127243/1000000)⟩, ⟨467, true, (12137/62500)⟩, ⟨456, true, (5161/20000)⟩, ⟨236, true, (49419/500000)⟩, ⟨16, true, (160921/1000000)⟩, ⟨189, true, (11049/62500)⟩, ⟨127, true, (147227/500000)⟩, ⟨129, true, (4451/40000)⟩, ⟨248, true, (7619/40000)⟩, ⟨358, true, (13449/100000)⟩, ⟨126, true, (104649/500000)⟩, ⟨26, true, (55833/500000)⟩, ⟨569, true, (72503/200000)⟩, ⟨146, true, (234389/500000)⟩, ⟨56, true, (346209/1000000)⟩, ⟨14, true, (370503/1000000)⟩, ⟨124, true, (396161/500000)⟩, ⟨35, true, (726529/1000000)⟩, ⟨37, true, (405147/1000000)⟩, ⟨579, true, (3381/25000)⟩, ⟨247, false, (120263/250000)⟩, ⟨17, true, (184503/1000000)⟩, ⟨469, false, (30143/50000)⟩, ⟨378, true, (164363/1000000)⟩, ⟨678, true, (38641/200000)⟩, ⟨179, true, (100679/1000000)⟩, ⟨167, true, (24059/125000)⟩, ⟨134, false, (866137/1000000)⟩, ⟨168, false, (79701/200000)⟩, ⟨468, true, (210487/1000000)⟩, ⟨148, true, (49051/100000)⟩, ⟨48, true, (331733/1000000)⟩, ⟨157, true, (62223/500000)⟩, ⟨38, true, (154269/500000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨128, false, (20892882623/25000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 26, 27, 29, 30, 32, 35, 37, 38, 39, 41, 47, 48, 50, 51, 52, 53, 55, 61, 62, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 126, [37, 25, 0, 61, 54, 28, 34], ⟨78, true, (139611/500000)⟩⟩, ⟨.polynomial 128, [37, 64, 59, 24, 39, 18, 44], ⟨46, true, (97337/500000)⟩⟩, ⟨.polynomial 112, [56, 19, 17, 55, 59, 22, 37], ⟨234, true, (40539/200000)⟩⟩, ⟨.polynomial 138, [27, 4, 19, 31, 43, 42, 50], ⟨137, true, (28533/125000)⟩⟩, ⟨.polynomial 139, [13, 36, 23, 55, 56, 37, 33], ⟨157, true, (128709/1000000)⟩⟩, ⟨.polynomial 37, [29, 54, 21, 11, 45, 31, 52], ⟨379, true, (155667/1000000)⟩⟩, ⟨.polynomial 41, [68, 17, 59], ⟨13, true, (346921/1000000)⟩⟩, ⟨.polynomial 92, [52, 63, 24], ⟨146, false, (572851/1000000)⟩⟩]
def state95 : List Endpoint := [⟨146, false, (572851/1000000)⟩, ⟨13, true, (346921/1000000)⟩, ⟨379, true, (155667/1000000)⟩, ⟨157, true, (128709/1000000)⟩, ⟨137, true, (28533/125000)⟩, ⟨234, true, (40539/200000)⟩, ⟨46, true, (97337/500000)⟩, ⟨78, true, (139611/500000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 48, [64, 63, 16], ⟨247, true, (11881/31250)⟩⟩, ⟨.polynomial 114, [64, 16, 40], ⟨278, true, (51681/125000)⟩⟩, ⟨.polynomial 93, [15, 6, 61], ⟨134, true, (593679/1000000)⟩⟩, ⟨.polynomial 140, [62, 19, 44], ⟨146, true, (29979/62500)⟩⟩, ⟨.polynomial 140, [4, 20, 45], ⟨147, false, (186187/1000000)⟩⟩, ⟨.polynomial 52, [64, 16, 14], ⟨148, true, (131013/250000)⟩⟩, ⟨.polynomial 102, [0, 6], ⟨468, true, (230597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [63, 22, 73, 33, 43, 28, 16], ⟨167, true, (25499/125000)⟩⟩]
def state96 : List Endpoint := [⟨167, true, (25499/125000)⟩, ⟨468, true, (230597/1000000)⟩, ⟨148, true, (131013/250000)⟩, ⟨147, false, (186187/1000000)⟩, ⟨146, true, (29979/62500)⟩, ⟨134, true, (593679/1000000)⟩, ⟨278, true, (51681/125000)⟩, ⟨247, true, (11881/31250)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨167, true, (25499/125000)⟩, ⟨468, true, (230597/1000000)⟩, ⟨147, false, (186187/1000000)⟩, ⟨146, true, (29979/62500)⟩, ⟨134, true, (593679/1000000)⟩, ⟨278, true, (51681/125000)⟩, ⟨247, true, (11881/31250)⟩, ⟨13, true, (346921/1000000)⟩, ⟨379, true, (155667/1000000)⟩, ⟨157, true, (128709/1000000)⟩, ⟨234, true, (40539/200000)⟩, ⟨46, true, (97337/500000)⟩, ⟨78, true, (139611/500000)⟩, ⟨178, true, (184509/1000000)⟩, ⟨578, true, (42787/250000)⟩, ⟨479, true, (140139/1000000)⟩, ⟨467, true, (12137/62500)⟩, ⟨236, true, (49419/500000)⟩, ⟨189, true, (11049/62500)⟩, ⟨127, true, (147227/500000)⟩, ⟨129, true, (4451/40000)⟩, ⟨126, true, (104649/500000)⟩, ⟨56, true, (346209/1000000)⟩, ⟨14, true, (370503/1000000)⟩, ⟨247, false, (120263/250000)⟩, ⟨17, true, (184503/1000000)⟩, ⟨378, true, (164363/1000000)⟩, ⟨158, false, (19879629023/25000000000)⟩, ⟨349, false, (32906157093/40000000000)⟩, ⟨249, false, (43811/50000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨123, false, (26194219659/40000000000)⟩, ⟨58, false, (432088423201/500000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 20, 24, 26, 28, 29, 30, 33, 37, 38, 43, 44, 46, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 74, 75, 76, 79] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [32, 14, 12, 42, 41, 35, 18], ⟨179, true, (1594/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [32, 38, 22, 18, 6, 27, 14], ⟨678, true, (202777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [32, 5, 23, 41, 32], ⟨246, false, (186187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [33, 6, 24, 42, 33], ⟨126, false, (60497/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [34, 40, 23, 10, 34], ⟨127, false, (401957/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [35, 41, 24, 11, 34, 25], ⟨279, false, (88527/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [36, 42, 25, 12, 16, 10], ⟨347, true, (69863/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [31, 23, 45, 46, 50, 30, 32], ⟨16, true, (82169/500000)⟩⟩]
def state97 : List Endpoint := [⟨16, true, (82169/500000)⟩, ⟨347, true, (69863/250000)⟩, ⟨279, false, (88527/250000)⟩, ⟨127, false, (401957/1000000)⟩, ⟨126, false, (60497/200000)⟩, ⟨246, false, (186187/1000000)⟩, ⟨678, true, (202777/1000000)⟩, ⟨179, true, (1594/15625)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [32, 24, 46, 47, 38, 10], ⟨146, false, (114553/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 7,9, true⟩, [33, 25, 47, 48, 3, 24], ⟨679, false, (190099/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [38, 25, 18, 3, 17, 33, 51], ⟨17, true, (94383/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [2, 11, 27, 47, 41, 8], ⟨247, false, (90319/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [3, 12, 28, 48, 51, 8], ⟨267, false, (56259/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [40, 26, 27, 22, 35, 5, 53], ⟨67, true, (83553/500000)⟩⟩, ⟨.polynomial 69, [2, 53, 52], ⟨467, false, (53119/200000)⟩⟩, ⟨.polynomial 134, [51, 31, 15], ⟨146, true, (30699/62500)⟩⟩]
def state98 : List Endpoint := [⟨146, true, (30699/62500)⟩, ⟨467, false, (53119/200000)⟩, ⟨67, true, (83553/500000)⟩, ⟨267, false, (56259/500000)⟩, ⟨247, false, (90319/200000)⟩, ⟨17, true, (94383/500000)⟩, ⟨679, false, (190099/1000000)⟩, ⟨146, false, (114553/200000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨146, true, (30699/62500)⟩, ⟨467, false, (53119/200000)⟩, ⟨67, true, (83553/500000)⟩, ⟨267, false, (56259/500000)⟩, ⟨17, true, (94383/500000)⟩, ⟨679, false, (190099/1000000)⟩, ⟨127, false, (401957/1000000)⟩, ⟨678, true, (202777/1000000)⟩, ⟨179, true, (1594/15625)⟩, ⟨167, true, (25499/125000)⟩, ⟨468, true, (230597/1000000)⟩, ⟨247, true, (11881/31250)⟩, ⟨46, true, (97337/500000)⟩, ⟨124, false, (4375743211/5000000000)⟩, ⟨28, false, (131176184901/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 5, 6, 11, 14, 15, 16, 17, 22, 27, 46, 49, 50, 52, 54, 55, 56] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 141, [12, 17, 2, 18, 1], ⟨26, true, (126679/1000000)⟩⟩, ⟨.polynomial 98, [19, 10, 18, 1, 2], ⟨126, true, (12171/50000)⟩⟩, ⟨.polynomial 109, [20, 9, 19, 12, 3], ⟨268, true, (151749/1000000)⟩⟩, ⟨.polynomial 142, [14, 12, 20, 19, 9], ⟨467, true, (214463/1000000)⟩⟩, ⟨.polynomial 143, [13, 19, 12, 11, 9], ⟨178, true, (26077/125000)⟩⟩, ⟨.polynomial 92, [18, 23, 3], ⟨146, false, (538729/1000000)⟩⟩, ⟨.polynomial 144, [4, 9, 15], ⟨127, true, (167447/500000)⟩⟩, ⟨.polynomial 140, [23, 3, 16], ⟨146, true, (102291/200000)⟩⟩]
def state99 : List Endpoint := [⟨146, true, (102291/200000)⟩, ⟨127, true, (167447/500000)⟩, ⟨146, false, (538729/1000000)⟩, ⟨178, true, (26077/125000)⟩, ⟨467, true, (214463/1000000)⟩, ⟨268, true, (151749/1000000)⟩, ⟨126, true, (12171/50000)⟩, ⟨26, true, (126679/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 140, [2, 24, 17], ⟨467, false, (241737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [23, 6, 28, 8, 13, 2, 4], ⟨167, true, (109729/500000)⟩⟩]
def state100 : List Endpoint := [⟨167, true, (109729/500000)⟩, ⟨467, false, (241737/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨124, false, (4375743211/5000000000)⟩, ⟨146, true, (102291/200000)⟩, ⟨126, true, (12171/50000)⟩, ⟨246, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨467, false, (241737/1000000)⟩, ⟨167, true, (109729/500000)⟩]
def zeroTest : BaryTest := ⟨(2,4,1),6,6,7,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-1813028582499/625106173000000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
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
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate100 (⟨124, false, (4375743211/5000000000)⟩) (by decide +kernel), hstate100 (⟨146, true, (102291/200000)⟩) (by decide +kernel), hstate100 (⟨126, true, (12171/50000)⟩) (by decide +kernel), hstate100 (⟨246, true, (93/1000)⟩) (by decide +kernel), hstate100 (⟨267, true, (93/1000)⟩) (by decide +kernel), hstate100 (⟨467, false, (241737/1000000)⟩) (by decide +kernel), hstate100 (⟨167, true, (109729/500000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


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
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmpmpppmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP hBFP hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rpmmpmpppmpmm
