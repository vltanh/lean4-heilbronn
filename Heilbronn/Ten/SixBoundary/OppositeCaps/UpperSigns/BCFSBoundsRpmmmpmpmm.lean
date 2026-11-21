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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmpmpm

/-! The scalar contradiction of the BC/FS route BoundsRpmmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmpmpmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-94702775061/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2495649747/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3456950203/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4281536923/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1315297909/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-132516786343/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-27424557903/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-79693720147/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((40549115729/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨128, false, (1325694463/1600000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨248, false, (32777531379/50000000000)⟩, ⟨245, false, (164021743653/250000000000)⟩, ⟨239, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨45, false, (647023785541/1000000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (26922989949/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (264816228861/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨345, true, (30937/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (85978256347/250000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨245, true, (87990256337/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (179240439297/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (102571981251/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (206314460623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((206314460623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (467641/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((467641/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (748547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((748547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219063/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219063/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (66527495967/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((66527495967/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (1325694463/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((1325694463/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (102729746573/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((102729746573/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (412009743663/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((412009743663/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (32777531379/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((32777531379/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (164021743653/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164021743653/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (748547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((748547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (748547/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((748547/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (327774508907/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((327774508907/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (647023785541/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((647023785541/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (53746657443/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((53746657443/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219063/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219063/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (20965042827/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((20965042827/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (22664702953/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((22664702953/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (26922989949/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((26922989949/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (264816228861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-264816228861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (532359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-532359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (30937/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30937/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85978256347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85978256347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (532359/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-532359/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (87990256337/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-87990256337/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (179240439297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-179240439297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (102571981251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-102571981251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 1 2 3 7 9
def clause : Clause := [[(-1,[237, 159]), (-1,[379, 125]), (1,[279, 135]), (-1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 64, 47], ⟨25, true, (288571/1000000)⟩⟩, ⟨.polynomial 1, [77, 67, 76, 71, 20], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [77, 51, 74, 53, 8], ⟨24, true, (13161/62500)⟩⟩, ⟨.polynomial 3, [54, 48, 53, 49, 12], ⟨126, true, (115103/1000000)⟩⟩, ⟨.polynomial 4, [74, 46, 72, 48, 21], ⟨358, true, (59067/500000)⟩⟩, ⟨.polynomial 5, [48, 38, 46, 43, 7], ⟨346, true, (21489/200000)⟩⟩, ⟨.polynomial 6, [46, 39, 45, 44, 8], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [4, 36, 74, 56, 17], ⟨48, true, (148493/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (148493/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨346, true, (21489/200000)⟩, ⟨358, true, (59067/500000)⟩, ⟨126, true, (115103/1000000)⟩, ⟨24, true, (13161/62500)⟩, ⟨13, true, (106073/1000000)⟩, ⟨25, true, (288571/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 35, 59, 38, 9], ⟨247, true, (140867/1000000)⟩⟩, ⟨.polynomial 9, [79, 56, 73, 66, 28], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [85, 36, 70, 61, 15], ⟨14, true, (4371/40000)⟩⟩, ⟨.polynomial 11, [9, 35, 71, 51, 13], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [63, 37, 60, 39, 13], ⟨127, true, (21783/125000)⟩⟩, ⟨.polynomial 13, [56, 37, 49, 44, 17], ⟨149, true, (29067/200000)⟩⟩, ⟨.polynomial 14, [38, 72, 50, 66, 53, 65, 18], ⟨249, true, (255147/1000000)⟩⟩, ⟨.polynomial 15, [53, 6, 50, 66, 52, 65, 28], ⟨167, true, (8443/62500)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (8443/62500)⟩, ⟨249, true, (255147/1000000)⟩, ⟨149, true, (29067/200000)⟩, ⟨127, true, (21783/125000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (4371/40000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨247, true, (140867/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 1, 49, 67, 52, 66, 29], ⟨169, true, (1513/10000)⟩⟩, ⟨.polynomial 17, [61, 91, 84, 73, 87, 67, 34], ⟨256, true, (30407/250000)⟩⟩, ⟨.polynomial 18, [7, 8, 45, 88, 80, 62, 22], ⟨47, true, (20629/200000)⟩⟩, ⟨.polynomial 19, [82, 14, 78, 59, 80, 12, 35], ⟨168, true, (100113/1000000)⟩⟩, ⟨.polynomial 20, [71, 13, 16, 64, 70, 60, 32], ⟨146, true, (198519/1000000)⟩⟩, ⟨.polynomial 21, [20, 48, 68, 10, 85, 72, 22], ⟨27, true, (18499/100000)⟩⟩, ⟨.polynomial 22, [87, 49, 45, 11, 86, 1, 23], ⟨67, true, (14587/125000)⟩⟩, ⟨.polynomial 23, [78, 47, 55, 71, 76, 48, 27], ⟨279, true, (95723/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (95723/1000000)⟩, ⟨67, true, (14587/125000)⟩, ⟨27, true, (18499/100000)⟩, ⟨146, true, (198519/1000000)⟩, ⟨168, true, (100113/1000000)⟩, ⟨47, true, (20629/200000)⟩, ⟨256, true, (30407/250000)⟩, ⟨169, true, (1513/10000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨279, true, (95723/1000000)⟩, ⟨67, true, (14587/125000)⟩, ⟨27, true, (18499/100000)⟩, ⟨168, true, (100113/1000000)⟩, ⟨47, true, (20629/200000)⟩, ⟨256, true, (30407/250000)⟩, ⟨169, true, (1513/10000)⟩, ⟨167, true, (8443/62500)⟩, ⟨149, true, (29067/200000)⟩, ⟨127, true, (21783/125000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨48, true, (148493/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨346, true, (21489/200000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨239, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨45, false, (647023785541/1000000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (26922989949/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨345, true, (30937/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨245, true, (87990256337/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (179240439297/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 17, 18, 24, 25, 26, 27, 28, 29, 31, 32, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 64, 66, 67, 68, 69, 71, 73, 74, 75, 76, 78, 80, 83, 84, 88, 93, 94, 95, 98, 99, 100] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [2, 62, 53], ⟨25, true, (37099/100000)⟩⟩, ⟨.polynomial 25, [5, 63, 42], ⟨45, true, (57829/200000)⟩⟩, ⟨.polynomial 26, [64, 3, 37], ⟨56, true, (37837/125000)⟩⟩, ⟨.polynomial 27, [62, 58, 17], ⟨234, true, (58689/200000)⟩⟩, ⟨.polynomial 28, [63, 9, 17], ⟨235, true, (345771/1000000)⟩⟩, ⟨.polynomial 29, [58, 14, 42], ⟨125, true, (45033/125000)⟩⟩, ⟨.polynomial 30, [59, 6, 40], ⟨259, true, (281723/1000000)⟩⟩, ⟨.polynomial 31, [18, 50, 41], ⟨359, true, (317143/1000000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (317143/1000000)⟩, ⟨259, true, (281723/1000000)⟩, ⟨125, true, (45033/125000)⟩, ⟨235, true, (345771/1000000)⟩, ⟨234, true, (58689/200000)⟩, ⟨56, true, (37837/125000)⟩, ⟨45, true, (57829/200000)⟩, ⟨25, true, (37099/100000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [55, 54, 15], ⟨137, true, (5017/15625)⟩⟩, ⟨.polynomial 33, [56, 54, 12], ⟨138, true, (286113/1000000)⟩⟩, ⟨.polynomial 34, [57, 54, 16], ⟨139, true, (3373/10000)⟩⟩, ⟨.polynomial 35, [7], ⟨123, true, (58689/200000)⟩⟩, ⟨.polynomial 36, [22], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 37, [55], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 38, [62], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [46, 68, 77, 17, 47, 39], ⟨237, false, (24193/40000)⟩⟩]
def state4 : List Endpoint := [⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (58689/200000)⟩, ⟨139, true, (3373/10000)⟩, ⟨138, true, (286113/1000000)⟩, ⟨137, true, (5017/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [47, 69, 78, 18, 81, 12, 67], ⟨347, true, (89129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [48, 70, 79, 19, 81, 12], ⟨357, true, (140143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [49, 71, 80, 20, 5, 6, 37], ⟨137, false, (14649/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 72, 81, 21, 31, 73, 59], ⟨478, true, (125549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [50, 72, 80, 86, 18, 77, 60], ⟨456, true, (138813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 34, 18, 84, 82, 10, 57], ⟨169, true, (177391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [49, 67, 82, 85, 26, 5, 2], ⟨467, true, (60009/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [49, 64, 85, 27, 89, 78, 28], ⟨267, true, (97563/1000000)⟩⟩]
def state5 : List Endpoint := [⟨267, true, (97563/1000000)⟩, ⟨467, true, (60009/500000)⟩, ⟨169, true, (177391/1000000)⟩, ⟨456, true, (138813/1000000)⟩, ⟨478, true, (125549/1000000)⟩, ⟨137, false, (14649/25000)⟩, ⟨357, true, (140143/1000000)⟩, ⟨347, true, (89129/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 38, 79, 83, 23, 88, 22], ⟨56, true, (179997/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 39, 80, 84, 19, 73, 67], ⟨156, true, (351193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 40, 81, 85, 79, 8, 67], ⟨567, true, (99687/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [52, 41, 82, 86, 36, 18, 65], ⟨167, true, (138677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [12, 74, 4, 87, 82, 77, 8], ⟨468, true, (31651/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 66, 38, 82, 25, 80, 79], ⟨347, true, (23627/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [49, 4, 77, 43, 98, 29, 97], ⟨26, true, (15313/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 68, 22, 13, 99, 30, 98], ⟨27, true, (12179/62500)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (12179/62500)⟩, ⟨26, true, (15313/125000)⟩, ⟨347, true, (23627/125000)⟩, ⟨468, true, (31651/250000)⟩, ⟨167, true, (138677/1000000)⟩, ⟨567, true, (99687/1000000)⟩, ⟨156, true, (351193/1000000)⟩, ⟨56, true, (179997/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 66, 75, 14, 19, 42, 93], ⟨17, true, (48343/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 5, 79, 80, 83, 3], ⟨346, true, (28623/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 6, 80, 81, 20, 72], ⟨146, false, (3819/8000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [52, 13, 79, 82, 83, 27], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 73, 74, 77, 32, 31, 24], ⟨237, true, (303851/1000000)⟩⟩, ⟨.polynomial 0, [5, 99, 90], ⟨25, true, (5951/15625)⟩⟩, ⟨.polynomial 39, [97, 93, 4], ⟨234, true, (75123/250000)⟩⟩, ⟨.polynomial 40, [98, 44, 3], ⟨235, true, (5483/15625)⟩⟩]
def state7 : List Endpoint := [⟨235, true, (5483/15625)⟩, ⟨234, true, (75123/250000)⟩, ⟨25, true, (5951/15625)⟩, ⟨237, true, (303851/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨146, false, (3819/8000)⟩, ⟨346, true, (28623/250000)⟩, ⟨17, true, (48343/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨235, true, (5483/15625)⟩, ⟨234, true, (75123/250000)⟩, ⟨25, true, (5951/15625)⟩, ⟨237, true, (303851/1000000)⟩, ⟨146, false, (3819/8000)⟩, ⟨346, true, (28623/250000)⟩, ⟨17, true, (48343/500000)⟩, ⟨26, true, (15313/125000)⟩, ⟨347, true, (23627/125000)⟩, ⟨468, true, (31651/250000)⟩, ⟨167, true, (138677/1000000)⟩, ⟨567, true, (99687/1000000)⟩, ⟨56, true, (179997/500000)⟩, ⟨467, true, (60009/500000)⟩, ⟨169, true, (177391/1000000)⟩, ⟨456, true, (138813/1000000)⟩, ⟨137, false, (14649/25000)⟩, ⟨357, true, (140143/1000000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (58689/200000)⟩, ⟨138, true, (286113/1000000)⟩, ⟨259, true, (281723/1000000)⟩, ⟨45, true, (57829/200000)⟩, ⟨149, true, (29067/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨135, false, (219063/250000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨239, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨34, false, (20965042827/25000000000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨345, true, (30937/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (179240439297/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25, 26, 28, 30, 33, 38, 48, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 100, 101, 102, 103, 104, 105, 107, 108] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [63, 61, 9], ⟨248, true, (78151/250000)⟩⟩, ⟨.polynomial 42, [18, 53, 45], ⟨359, true, (326143/1000000)⟩⟩, ⟨.polynomial 43, [58, 57, 12], ⟨137, true, (324677/1000000)⟩⟩, ⟨.polynomial 44, [59, 56, 17], ⟨139, true, (363391/1000000)⟩⟩, ⟨.polynomial 45, [15, 48, 47], ⟨569, true, (285687/1000000)⟩⟩, ⟨.polynomial 46, [26, 60, 8, 61, 21], ⟨236, true, (94799/1000000)⟩⟩, ⟨.polynomial 47, [66, 28, 64, 63, 26], ⟨358, true, (2166/15625)⟩⟩, ⟨.polynomial 6, [64, 60, 5, 63, 36], ⟨356, true, (137497/1000000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (137497/1000000)⟩, ⟨358, true, (2166/15625)⟩, ⟨236, true, (94799/1000000)⟩, ⟨569, true, (285687/1000000)⟩, ⟨139, true, (363391/1000000)⟩, ⟨137, true, (324677/1000000)⟩, ⟨359, true, (326143/1000000)⟩, ⟨248, true, (78151/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [79, 57, 32, 66, 27], ⟨48, true, (196827/1000000)⟩⟩, ⟨.polynomial 49, [10, 56, 73, 17, 29], ⟨247, true, (178321/1000000)⟩⟩, ⟨.polynomial 50, [74, 25, 73, 61, 14], ⟨245, true, (104577/500000)⟩⟩, ⟨.polynomial 9, [81, 73, 79, 11, 53], ⟨357, true, (28167/200000)⟩⟩, ⟨.polynomial 51, [69, 61, 5, 63, 39], ⟨345, true, (125073/1000000)⟩⟩, ⟨.polynomial 52, [6, 61, 11, 62, 32], ⟨589, true, (35313/250000)⟩⟩, ⟨.polynomial 53, [86, 71, 40, 35, 48], ⟨13, true, (116727/1000000)⟩⟩, ⟨.polynomial 10, [87, 40, 82, 79, 47], ⟨14, true, (5921/50000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (5921/50000)⟩, ⟨13, true, (116727/1000000)⟩, ⟨589, true, (35313/250000)⟩, ⟨345, true, (125073/1000000)⟩, ⟨357, true, (28167/200000)⟩, ⟨245, true, (104577/500000)⟩, ⟨247, true, (178321/1000000)⟩, ⟨48, true, (196827/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [1, 61, 83, 73, 45], ⟨15, true, (109271/1000000)⟩⟩, ⟨.polynomial 13, [76, 62, 13, 68, 48], ⟨149, true, (34441/200000)⟩⟩, ⟨.polynomial 54, [39, 30, 74, 20, 12, 1, 57], ⟨126, true, (172801/1000000)⟩⟩, ⟨.polynomial 55, [40, 87, 16, 21, 22, 2, 58], ⟨127, true, (52539/250000)⟩⟩, ⟨.polynomial 15, [76, 10, 75, 84, 17, 83, 57], ⟨167, true, (146881/1000000)⟩⟩, ⟨.polynomial 56, [8, 1, 72, 24, 80, 83, 52], ⟨247, true, (45811/250000)⟩⟩, ⟨.polynomial 57, [11, 78, 37, 43, 85, 79, 42], ⟨256, true, (2703/15625)⟩⟩, ⟨.polynomial 58, [86, 20, 36, 44, 1, 79, 43], ⟨267, true, (57181/500000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (57181/500000)⟩, ⟨256, true, (2703/15625)⟩, ⟨247, true, (45811/250000)⟩, ⟨167, true, (146881/1000000)⟩, ⟨127, true, (52539/250000)⟩, ⟨126, true, (172801/1000000)⟩, ⟨149, true, (34441/200000)⟩, ⟨15, true, (109271/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [1, 20, 19, 45, 47, 80, 55], ⟨269, true, (98657/500000)⟩⟩, ⟨.polynomial 21, [27, 72, 87, 9, 93, 89, 53], ⟨27, true, (205163/1000000)⟩⟩, ⟨.polynomial 60, [96, 73, 9, 34, 11, 76, 57], ⟨47, true, (6851/62500)⟩⟩, ⟨.polynomial 61, [76, 24, 20, 74, 85, 73, 46], ⟨178, true, (169071/1000000)⟩⟩, ⟨.polynomial 62, [15, 94, 52, 82, 98, 37, 68], ⟨568, true, (150709/1000000)⟩⟩, ⟨.polynomial 63, [86, 95, 12, 83, 14, 0, 68], ⟨168, true, (10533/100000)⟩⟩, ⟨.polynomial 64, [17, 0, 81, 84, 87, 39, 50], ⟨568, true, (88061/500000)⟩⟩, ⟨.polynomial 24, [5, 99, 93], ⟨25, true, (391163/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (391163/1000000)⟩, ⟨568, true, (88061/500000)⟩, ⟨168, true, (10533/100000)⟩, ⟨568, true, (150709/1000000)⟩, ⟨178, true, (169071/1000000)⟩, ⟨47, true, (6851/62500)⟩, ⟨27, true, (205163/1000000)⟩, ⟨269, true, (98657/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨25, true, (391163/1000000)⟩, ⟨568, true, (88061/500000)⟩, ⟨168, true, (10533/100000)⟩, ⟨178, true, (169071/1000000)⟩, ⟨47, true, (6851/62500)⟩, ⟨27, true, (205163/1000000)⟩, ⟨269, true, (98657/500000)⟩, ⟨267, true, (57181/500000)⟩, ⟨256, true, (2703/15625)⟩, ⟨167, true, (146881/1000000)⟩, ⟨127, true, (52539/250000)⟩, ⟨126, true, (172801/1000000)⟩, ⟨149, true, (34441/200000)⟩, ⟨15, true, (109271/1000000)⟩, ⟨13, true, (116727/1000000)⟩, ⟨589, true, (35313/250000)⟩, ⟨345, true, (125073/1000000)⟩, ⟨357, true, (28167/200000)⟩, ⟨245, true, (104577/500000)⟩, ⟨48, true, (196827/1000000)⟩, ⟨356, true, (137497/1000000)⟩, ⟨358, true, (2166/15625)⟩, ⟨236, true, (94799/1000000)⟩, ⟨139, true, (363391/1000000)⟩, ⟨248, true, (78151/250000)⟩, ⟨237, true, (303851/1000000)⟩, ⟨346, true, (28623/250000)⟩, ⟨17, true, (48343/500000)⟩, ⟨26, true, (15313/125000)⟩, ⟨56, true, (179997/500000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨239, false, (748547/1000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 31, 35, 37, 38, 39, 44, 50, 51, 52, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [4, 69, 52], ⟨45, true, (4619/15625)⟩⟩, ⟨.polynomial 27, [23, 65, 27], ⟨234, true, (302291/1000000)⟩⟩, ⟨.polynomial 28, [24, 10, 22], ⟨235, true, (50661/125000)⟩⟩, ⟨.polynomial 29, [66, 13, 52], ⟨125, true, (99039/250000)⟩⟩, ⟨.polynomial 65, [12, 66, 5], ⟨258, true, (221057/500000)⟩⟩, ⟨.polynomial 31, [22, 59, 52], ⟨359, true, (65367/200000)⟩⟩, ⟨.polynomial 32, [64, 63, 15], ⟨137, true, (332881/1000000)⟩⟩, ⟨.polynomial 33, [65, 63, 9], ⟨138, true, (29133/100000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (29133/100000)⟩, ⟨137, true, (332881/1000000)⟩, ⟨359, true, (65367/200000)⟩, ⟨258, true, (221057/500000)⟩, ⟨125, true, (99039/250000)⟩, ⟨235, true, (50661/125000)⟩, ⟨234, true, (302291/1000000)⟩, ⟨45, true, (4619/15625)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [6], ⟨123, true, (302291/1000000)⟩⟩, ⟨.polynomial 38, [25], ⟨135, false, (874927/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 73, 79, 15, 81, 7], ⟨357, true, (37041/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [57, 74, 80, 16, 25, 2, 1], ⟨137, false, (582601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 75, 81, 17, 31, 36, 63], ⟨478, true, (8537/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 75, 80, 41, 12, 31, 64], ⟨456, true, (3633/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 34, 43, 84, 82, 37, 62], ⟨169, true, (40817/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [58, 71, 82, 85, 42, 8, 18], ⟨167, true, (469/3125)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (469/3125)⟩, ⟨169, true, (40817/200000)⟩, ⟨456, true, (3633/25000)⟩, ⟨478, true, (8537/62500)⟩, ⟨137, false, (582601/1000000)⟩, ⟨357, true, (37041/250000)⟩, ⟨135, false, (874927/1000000)⟩, ⟨123, true, (302291/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 42, 80, 38, 16, 87, 15], ⟨56, true, (18441/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 43, 81, 39, 13, 76, 70], ⟨156, true, (71667/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [48, 75, 25, 40, 42, 78, 5], ⟨468, true, (133599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [59, 74, 25, 41, 14, 40, 34], ⟨568, true, (88331/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 69, 30, 83, 18, 36, 81], ⟨347, true, (597/3125)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 3, 79, 41, 94, 21, 93], ⟨26, true, (124693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 71, 15, 11, 95, 22, 94], ⟨27, true, (206441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 70, 77, 12, 37, 36, 91], ⟨17, true, (97969/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (97969/1000000)⟩, ⟨27, true, (206441/1000000)⟩, ⟨26, true, (124693/1000000)⟩, ⟨347, true, (597/3125)⟩, ⟨568, true, (88331/500000)⟩, ⟨468, true, (133599/1000000)⟩, ⟨156, true, (71667/200000)⟩, ⟨56, true, (18441/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [12, 8, 81, 82, 15, 49], ⟨236, true, (96757/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 9, 82, 83, 86, 4], ⟨346, true, (4619/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 10, 83, 84, 58, 76], ⟨146, false, (47597/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 12, 82, 85, 86, 21], ⟨356, true, (13759/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [62, 77, 78, 80, 26, 25, 19], ⟨237, true, (161387/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [63, 78, 79, 81, 93, 37, 40], ⟨267, true, (62389/500000)⟩⟩, ⟨.polynomial 66, [54, 75], ⟨48, true, (216839/1000000)⟩⟩, ⟨.polynomial 0, [8, 100, 94], ⟨25, true, (392441/1000000)⟩⟩]
def state15 : List Endpoint := [⟨25, true, (392441/1000000)⟩, ⟨48, true, (216839/1000000)⟩, ⟨267, true, (62389/500000)⟩, ⟨237, true, (161387/500000)⟩, ⟨356, true, (13759/100000)⟩, ⟨146, false, (47597/100000)⟩, ⟨346, true, (4619/40000)⟩, ⟨236, true, (96757/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨25, true, (392441/1000000)⟩, ⟨48, true, (216839/1000000)⟩, ⟨267, true, (62389/500000)⟩, ⟨237, true, (161387/500000)⟩, ⟨356, true, (13759/100000)⟩, ⟨146, false, (47597/100000)⟩, ⟨346, true, (4619/40000)⟩, ⟨236, true, (96757/1000000)⟩, ⟨17, true, (97969/1000000)⟩, ⟨26, true, (124693/1000000)⟩, ⟨347, true, (597/3125)⟩, ⟨568, true, (88331/500000)⟩, ⟨468, true, (133599/1000000)⟩, ⟨56, true, (18441/50000)⟩, ⟨167, true, (469/3125)⟩, ⟨169, true, (40817/200000)⟩, ⟨456, true, (3633/25000)⟩, ⟨137, false, (582601/1000000)⟩, ⟨357, true, (37041/250000)⟩, ⟨135, false, (874927/1000000)⟩, ⟨123, true, (302291/1000000)⟩, ⟨138, true, (29133/100000)⟩, ⟨256, true, (2703/15625)⟩, ⟨149, true, (34441/200000)⟩, ⟨345, true, (125073/1000000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 40, 44, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [7, 22, 4], ⟨235, true, (407339/1000000)⟩⟩, ⟨.polynomial 41, [59, 57, 13], ⟨248, true, (319599/1000000)⟩⟩, ⟨.polynomial 42, [20, 50, 43], ⟨359, true, (83541/250000)⟩⟩, ⟨.polynomial 43, [55, 54, 17], ⟨137, true, (4201/12500)⟩⟩, ⟨.polynomial 44, [56, 53, 19], ⟨139, true, (78017/200000)⟩⟩, ⟨.polynomial 46, [25, 56, 8, 57, 22], ⟨236, true, (49889/500000)⟩⟩, ⟨.polynomial 47, [30, 27, 60, 59, 33], ⟨358, true, (70027/500000)⟩⟩, ⟨.polynomial 6, [60, 56, 4, 59, 37], ⟨356, true, (69289/500000)⟩⟩]
def state16 : List Endpoint := [⟨356, true, (69289/500000)⟩, ⟨358, true, (70027/500000)⟩, ⟨236, true, (49889/500000)⟩, ⟨139, true, (78017/200000)⟩, ⟨137, true, (4201/12500)⟩, ⟨359, true, (83541/250000)⟩, ⟨248, true, (319599/1000000)⟩, ⟨235, true, (407339/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [67, 24, 66, 55, 13], ⟨245, true, (4341/20000)⟩⟩, ⟨.polynomial 9, [74, 66, 72, 8, 49], ⟨357, true, (148441/1000000)⟩⟩, ⟨.polynomial 51, [63, 55, 3, 57, 38], ⟨345, true, (125557/1000000)⟩⟩, ⟨.polynomial 67, [77, 6, 73, 31, 43], ⟨13, true, (24197/200000)⟩⟩, ⟨.polynomial 10, [78, 35, 74, 71, 44], ⟨14, true, (24623/200000)⟩⟩, ⟨.polynomial 11, [1, 55, 75, 66, 43], ⟨15, true, (21969/200000)⟩⟩, ⟨.polynomial 13, [69, 56, 9, 61, 33], ⟨149, true, (90489/500000)⟩⟩, ⟨.polynomial 54, [35, 28, 67, 15, 9, 1, 53], ⟨126, true, (36279/200000)⟩⟩]
def state17 : List Endpoint := [⟨126, true, (36279/200000)⟩, ⟨149, true, (90489/500000)⟩, ⟨15, true, (21969/200000)⟩, ⟨14, true, (24623/200000)⟩, ⟨13, true, (24197/200000)⟩, ⟨345, true, (125557/1000000)⟩, ⟨357, true, (148441/1000000)⟩, ⟨245, true, (4341/20000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [36, 79, 12, 16, 19, 2, 54], ⟨127, true, (223063/1000000)⟩⟩, ⟨.polynomial 57, [8, 69, 33, 37, 75, 70, 44], ⟨256, true, (178441/1000000)⟩⟩, ⟨.polynomial 21, [18, 62, 75, 5, 81, 77, 47], ⟨27, true, (208399/1000000)⟩⟩, ⟨.polynomial 60, [84, 63, 5, 29, 7, 65, 38], ⟨47, true, (110613/1000000)⟩⟩, ⟨.polynomial 61, [65, 16, 13, 64, 74, 63, 46], ⟨178, true, (43243/250000)⟩⟩, ⟨.polynomial 63, [74, 82, 7, 71, 9, 32, 59], ⟨168, true, (109707/1000000)⟩⟩, ⟨.polynomial 64, [11, 0, 69, 72, 75, 34, 49], ⟨568, true, (22961/125000)⟩⟩, ⟨.polynomial 24, [4, 86, 80], ⟨25, true, (394399/1000000)⟩⟩]
def state18 : List Endpoint := [⟨25, true, (394399/1000000)⟩, ⟨568, true, (22961/125000)⟩, ⟨168, true, (109707/1000000)⟩, ⟨178, true, (43243/250000)⟩, ⟨47, true, (110613/1000000)⟩, ⟨27, true, (208399/1000000)⟩, ⟨256, true, (178441/1000000)⟩, ⟨127, true, (223063/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 25, [4, 87, 70], ⟨45, true, (296613/1000000)⟩⟩, ⟨.polynomial 27, [19, 83, 31], ⟨234, true, (308253/1000000)⟩⟩, ⟨.polynomial 28, [20, 8, 18], ⟨235, true, (416797/1000000)⟩⟩, ⟨.polynomial 29, [84, 10, 70], ⟨125, true, (409063/1000000)⟩⟩, ⟨.polynomial 31, [18, 76, 69], ⟨359, true, (334441/1000000)⟩⟩, ⟨.polynomial 33, [81, 79, 7], ⟨138, true, (295707/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (308253/1000000)⟩⟩, ⟨.polynomial 38, [20], ⟨135, false, (874443/1000000)⟩⟩]
def state19 : List Endpoint := [⟨135, false, (874443/1000000)⟩, ⟨123, true, (308253/1000000)⟩, ⟨138, true, (295707/1000000)⟩, ⟨359, true, (334441/1000000)⟩, ⟨125, true, (409063/1000000)⟩, ⟨235, true, (416797/1000000)⟩, ⟨234, true, (308253/1000000)⟩, ⟨45, true, (296613/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 89, 95, 13, 97, 5], ⟨357, true, (37429/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [73, 90, 96, 14, 21, 2, 1], ⟨137, false, (58087/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 91, 97, 15, 35, 32, 79], ⟨478, true, (17529/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 91, 96, 44, 10, 26, 80], ⟨456, true, (146779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 28, 49, 100, 98, 31, 78], ⟨169, true, (54511/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 87, 98, 101, 45, 33, 16], ⟨167, true, (38037/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 44, 96, 32, 14, 103, 13], ⟨56, true, (370213/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [75, 45, 97, 33, 11, 92, 86], ⟨156, true, (22549/62500)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (22549/62500)⟩, ⟨56, true, (370213/1000000)⟩, ⟨167, true, (38037/250000)⟩, ⟨169, true, (54511/250000)⟩, ⟨456, true, (146779/1000000)⟩, ⟨478, true, (17529/125000)⟩, ⟨137, false, (58087/100000)⟩, ⟨357, true, (37429/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨156, true, (22549/62500)⟩, ⟨56, true, (370213/1000000)⟩, ⟨167, true, (38037/250000)⟩, ⟨169, true, (54511/250000)⟩, ⟨456, true, (146779/1000000)⟩, ⟨478, true, (17529/125000)⟩, ⟨137, false, (58087/100000)⟩, ⟨357, true, (37429/250000)⟩, ⟨135, false, (874443/1000000)⟩, ⟨123, true, (308253/1000000)⟩, ⟨138, true, (295707/1000000)⟩, ⟨359, true, (334441/1000000)⟩, ⟨235, true, (416797/1000000)⟩, ⟨234, true, (308253/1000000)⟩, ⟨25, true, (394399/1000000)⟩, ⟨568, true, (22961/125000)⟩, ⟨256, true, (178441/1000000)⟩, ⟨127, true, (223063/1000000)⟩, ⟨126, true, (36279/200000)⟩, ⟨149, true, (90489/500000)⟩, ⟨15, true, (21969/200000)⟩, ⟨13, true, (24197/200000)⟩, ⟨345, true, (125557/1000000)⟩, ⟨356, true, (69289/500000)⟩, ⟨236, true, (49889/500000)⟩, ⟨137, true, (4201/12500)⟩, ⟨248, true, (319599/1000000)⟩, ⟨267, true, (62389/500000)⟩, ⟨237, true, (161387/500000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 22, 23, 24, 25, 26, 28, 29, 32, 34, 36, 38, 42, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [29, 55, 27, 24, 26, 58, 5], ⟨468, true, (67817/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [39, 48, 18, 62, 14, 23, 60], ⟨347, true, (24011/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 58, 25, 73, 16, 72], ⟨26, true, (62527/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 50, 28, 10, 74, 17, 73], ⟨27, true, (104419/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 49, 56, 11, 25, 24, 70], ⟨17, true, (98569/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 60, 61, 14, 33], ⟨236, true, (10103/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 61, 62, 65, 4], ⟨346, true, (115987/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 62, 63, 38, 55], ⟨146, false, (11881/25000)⟩⟩]
def state21 : List Endpoint := [⟨146, false, (11881/25000)⟩, ⟨346, true, (115987/1000000)⟩, ⟨236, true, (10103/100000)⟩, ⟨17, true, (98569/1000000)⟩, ⟨27, true, (104419/500000)⟩, ⟨26, true, (62527/500000)⟩, ⟨347, true, (24011/125000)⟩, ⟨468, true, (67817/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 11, 61, 64, 65, 19], ⟨356, true, (27723/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [42, 56, 57, 59, 22, 21, 18], ⟨237, true, (329839/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [43, 57, 58, 60, 72, 26, 28], ⟨267, true, (12757/100000)⟩⟩, ⟨.polynomial 66, [37, 54], ⟨48, true, (221691/1000000)⟩⟩, ⟨.polynomial 0, [8, 79, 73], ⟨25, true, (197419/500000)⟩⟩, ⟨.polynomial 40, [7, 29, 4], ⟨235, true, (209043/500000)⟩⟩, ⟨.polynomial 41, [76, 74, 13], ⟨248, true, (160817/500000)⟩⟩, ⟨.polynomial 42, [22, 67, 60], ⟨359, true, (83929/250000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (83929/250000)⟩, ⟨248, true, (160817/500000)⟩, ⟨235, true, (209043/500000)⟩, ⟨25, true, (197419/500000)⟩, ⟨48, true, (221691/1000000)⟩, ⟨267, true, (12757/100000)⟩, ⟨237, true, (329839/1000000)⟩, ⟨356, true, (27723/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [72, 71, 18], ⟨137, true, (84537/250000)⟩⟩, ⟨.polynomial 44, [73, 70, 20], ⟨139, true, (101011/250000)⟩⟩, ⟨.polynomial 46, [27, 73, 8, 74, 24], ⟨236, true, (102161/1000000)⟩⟩, ⟨.polynomial 47, [41, 29, 77, 76, 50], ⟨358, true, (35253/250000)⟩⟩, ⟨.polynomial 6, [77, 73, 4, 76, 54], ⟨356, true, (138787/1000000)⟩⟩, ⟨.polynomial 50, [84, 25, 83, 72, 13], ⟨245, true, (109509/500000)⟩⟩, ⟨.polynomial 9, [91, 83, 89, 8, 66], ⟨357, true, (149889/1000000)⟩⟩, ⟨.polynomial 51, [80, 72, 3, 74, 55], ⟨345, true, (125881/1000000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (125881/1000000)⟩, ⟨357, true, (149889/1000000)⟩, ⟨245, true, (109509/500000)⟩, ⟨356, true, (138787/1000000)⟩, ⟨358, true, (35253/250000)⟩, ⟨236, true, (102161/1000000)⟩, ⟨139, true, (101011/250000)⟩, ⟨137, true, (84537/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 67, [94, 6, 90, 33, 60], ⟨13, true, (62233/500000)⟩⟩, ⟨.polynomial 10, [95, 44, 91, 88, 61], ⟨14, true, (15581/125000)⟩⟩, ⟨.polynomial 11, [1, 72, 92, 83, 60], ⟨15, true, (55157/500000)⟩⟩, ⟨.polynomial 54, [36, 28, 83, 14, 8, 0, 69], ⟨126, true, (92501/500000)⟩⟩, ⟨.polynomial 55, [37, 95, 11, 15, 18, 1, 70], ⟨127, true, (226609/1000000)⟩⟩, ⟨.polynomial 57, [7, 85, 33, 38, 91, 86, 60], ⟨256, true, (180521/1000000)⟩⟩, ⟨.polynomial 21, [17, 78, 91, 4, 97, 93, 63], ⟨27, true, (10459/50000)⟩⟩, ⟨.polynomial 60, [100, 79, 4, 29, 6, 81, 39], ⟨47, true, (111279/1000000)⟩⟩]
def state24 : List Endpoint := [⟨47, true, (111279/1000000)⟩, ⟨27, true, (10459/50000)⟩, ⟨256, true, (180521/1000000)⟩, ⟨127, true, (226609/1000000)⟩, ⟨126, true, (92501/500000)⟩, ⟨15, true, (55157/500000)⟩, ⟨14, true, (15581/125000)⟩, ⟨13, true, (62233/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨47, true, (111279/1000000)⟩, ⟨27, true, (10459/50000)⟩, ⟨256, true, (180521/1000000)⟩, ⟨127, true, (226609/1000000)⟩, ⟨126, true, (92501/500000)⟩, ⟨15, true, (55157/500000)⟩, ⟨13, true, (62233/500000)⟩, ⟨345, true, (125881/1000000)⟩, ⟨357, true, (149889/1000000)⟩, ⟨245, true, (109509/500000)⟩, ⟨356, true, (138787/1000000)⟩, ⟨358, true, (35253/250000)⟩, ⟨236, true, (102161/1000000)⟩, ⟨139, true, (101011/250000)⟩, ⟨137, true, (84537/250000)⟩, ⟨248, true, (160817/500000)⟩, ⟨48, true, (221691/1000000)⟩, ⟨267, true, (12757/100000)⟩, ⟨237, true, (329839/1000000)⟩, ⟨346, true, (115987/1000000)⟩, ⟨17, true, (98569/1000000)⟩, ⟨26, true, (62527/500000)⟩, ⟨468, true, (67817/500000)⟩, ⟨56, true, (370213/1000000)⟩, ⟨568, true, (22961/125000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 25, 27, 29, 31, 33, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 61, [45, 14, 11, 44, 54, 43, 26], ⟨178, true, (173891/1000000)⟩⟩, ⟨.polynomial 63, [54, 62, 6, 51, 7, 25, 39], ⟨168, true, (3483/31250)⟩⟩, ⟨.polynomial 64, [9, 0, 49, 52, 55, 24, 29], ⟨568, true, (186001/1000000)⟩⟩, ⟨.polynomial 24, [4, 66, 60], ⟨25, true, (19759/50000)⟩⟩, ⟨.polynomial 25, [4, 67, 50], ⟨45, true, (297279/1000000)⟩⟩, ⟨.polynomial 27, [17, 63, 24], ⟨234, true, (77787/250000)⟩⟩, ⟨.polynomial 28, [18, 8, 16], ⟨235, true, (421469/1000000)⟩⟩, ⟨.polynomial 29, [64, 10, 50], ⟨125, true, (412609/1000000)⟩⟩]
def state25 : List Endpoint := [⟨125, true, (412609/1000000)⟩, ⟨235, true, (421469/1000000)⟩, ⟨234, true, (77787/250000)⟩, ⟨45, true, (297279/1000000)⟩, ⟨25, true, (19759/50000)⟩, ⟨568, true, (186001/1000000)⟩, ⟨168, true, (3483/31250)⟩, ⟨178, true, (173891/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [16, 56, 49], ⟨359, true, (335889/1000000)⟩⟩, ⟨.polynomial 33, [61, 59, 7], ⟨138, true, (18591/62500)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (77787/250000)⟩⟩, ⟨.polynomial 38, [18], ⟨135, false, (874119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 69, 75, 13, 77, 5], ⟨357, true, (30069/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [53, 70, 76, 14, 19, 2, 1], ⟨137, false, (289887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [54, 71, 77, 15, 30, 29, 59], ⟨478, true, (141161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [54, 71, 76, 36, 10, 24, 60], ⟨456, true, (36803/250000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (36803/250000)⟩, ⟨478, true, (141161/1000000)⟩, ⟨137, false, (289887/500000)⟩, ⟨357, true, (30069/200000)⟩, ⟨135, false, (874119/1000000)⟩, ⟨123, true, (77787/250000)⟩, ⟨138, true, (18591/62500)⟩, ⟨359, true, (335889/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 26, 39, 80, 78, 29, 58], ⟨169, true, (112207/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 67, 78, 81, 37, 31, 16], ⟨167, true, (153057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 37, 76, 30, 14, 83, 13], ⟨56, true, (370881/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [55, 38, 77, 31, 11, 72, 66], ⟨156, true, (361513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [45, 71, 37, 32, 35, 74, 5], ⟨468, true, (13629/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [55, 64, 24, 78, 15, 28, 76], ⟨347, true, (96333/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 74, 32, 89, 18, 88], ⟨26, true, (125149/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 66, 37, 10, 90, 19, 89], ⟨27, true, (26237/125000)⟩⟩]
def state27 : List Endpoint := [⟨27, true, (26237/125000)⟩, ⟨26, true, (125149/1000000)⟩, ⟨347, true, (96333/500000)⟩, ⟨468, true, (13629/100000)⟩, ⟨156, true, (361513/1000000)⟩, ⟨56, true, (370881/1000000)⟩, ⟨167, true, (153057/1000000)⟩, ⟨169, true, (112207/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 65, 72, 11, 30, 29, 86], ⟨17, true, (4953/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 76, 77, 14, 43], ⟨236, true, (102819/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 77, 78, 81, 4], ⟨346, true, (116299/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 78, 79, 54, 71], ⟨146, false, (18991/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 11, 77, 80, 81, 19], ⟨356, true, (138811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [58, 72, 73, 75, 23, 22, 18], ⟨237, true, (333087/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [59, 73, 74, 76, 88, 32, 34], ⟨267, true, (128701/1000000)⟩⟩, ⟨.polynomial 66, [46, 70], ⟨48, true, (111551/500000)⟩⟩]
def state28 : List Endpoint := [⟨48, true, (111551/500000)⟩, ⟨267, true, (128701/1000000)⟩, ⟨237, true, (333087/1000000)⟩, ⟨356, true, (138811/1000000)⟩, ⟨146, false, (18991/40000)⟩, ⟨346, true, (116299/1000000)⟩, ⟨236, true, (102819/1000000)⟩, ⟨17, true, (4953/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨48, true, (111551/500000)⟩, ⟨267, true, (128701/1000000)⟩, ⟨237, true, (333087/1000000)⟩, ⟨356, true, (138811/1000000)⟩, ⟨146, false, (18991/40000)⟩, ⟨346, true, (116299/1000000)⟩, ⟨236, true, (102819/1000000)⟩, ⟨17, true, (4953/50000)⟩, ⟨27, true, (26237/125000)⟩, ⟨26, true, (125149/1000000)⟩, ⟨347, true, (96333/500000)⟩, ⟨468, true, (13629/100000)⟩, ⟨56, true, (370881/1000000)⟩, ⟨167, true, (153057/1000000)⟩, ⟨169, true, (112207/500000)⟩, ⟨456, true, (36803/250000)⟩, ⟨137, false, (289887/500000)⟩, ⟨357, true, (30069/200000)⟩, ⟨135, false, (874119/1000000)⟩, ⟨123, true, (77787/250000)⟩, ⟨138, true, (18591/62500)⟩, ⟨568, true, (186001/1000000)⟩, ⟨256, true, (180521/1000000)⟩, ⟨13, true, (62233/500000)⟩, ⟨345, true, (125881/1000000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 29, 34, 38, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 0, [8, 63, 57], ⟨25, true, (49487/125000)⟩⟩, ⟨.polynomial 40, [7, 23, 4], ⟨235, true, (422151/1000000)⟩⟩, ⟨.polynomial 41, [60, 58, 13], ⟨248, true, (32229/100000)⟩⟩, ⟨.polynomial 42, [20, 51, 44], ⟨359, true, (67269/200000)⟩⟩, ⟨.polynomial 43, [56, 55, 17], ⟨137, true, (339057/1000000)⟩⟩, ⟨.polynomial 44, [57, 54, 19], ⟨139, true, (205207/500000)⟩⟩, ⟨.polynomial 68, [70, 58, 29, 9, 24], ⟨36, true, (93601/1000000)⟩⟩, ⟨.polynomial 46, [26, 58, 9, 59, 23], ⟨236, true, (5167/50000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (5167/50000)⟩, ⟨36, true, (93601/1000000)⟩, ⟨139, true, (205207/500000)⟩, ⟨137, true, (339057/1000000)⟩, ⟨359, true, (67269/200000)⟩, ⟨248, true, (32229/100000)⟩, ⟨235, true, (422151/1000000)⟩, ⟨25, true, (49487/125000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [32, 28, 62, 61, 35], ⟨358, true, (2829/20000)⟩⟩, ⟨.polynomial 6, [62, 58, 5, 61, 39], ⟨356, true, (17359/125000)⟩⟩, ⟨.polynomial 50, [69, 25, 68, 57, 14], ⟨245, true, (109859/500000)⟩⟩, ⟨.polynomial 9, [75, 68, 74, 9, 51], ⟨357, true, (150437/1000000)⟩⟩, ⟨.polynomial 51, [65, 57, 3, 59, 40], ⟨345, true, (126029/1000000)⟩⟩, ⟨.polynomial 67, [78, 7, 75, 32, 45], ⟨13, true, (25217/200000)⟩⟩, ⟨.polynomial 11, [0, 56, 76, 67, 44], ⟨15, true, (110533/1000000)⟩⟩, ⟨.polynomial 54, [34, 27, 67, 14, 7, 0, 53], ⟨126, true, (186749/1000000)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (186749/1000000)⟩, ⟨15, true, (110533/1000000)⟩, ⟨13, true, (25217/200000)⟩, ⟨345, true, (126029/1000000)⟩, ⟨357, true, (150437/1000000)⟩, ⟨245, true, (109859/500000)⟩, ⟨356, true, (17359/125000)⟩, ⟨358, true, (2829/20000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [35, 79, 11, 15, 18, 1, 54], ⟨127, true, (228227/1000000)⟩⟩, ⟨.polynomial 57, [6, 69, 32, 36, 75, 70, 44], ⟨256, true, (181387/1000000)⟩⟩, ⟨.polynomial 60, [82, 62, 3, 28, 4, 64, 36], ⟨47, true, (111613/1000000)⟩⟩, ⟨.polynomial 61, [64, 14, 10, 63, 73, 62, 45], ⟨178, true, (174301/1000000)⟩⟩, ⟨.polynomial 63, [73, 81, 5, 70, 6, 41, 58], ⟨168, true, (14019/125000)⟩⟩, ⟨.polynomial 64, [8, 0, 68, 71, 74, 32, 48], ⟨568, true, (186777/1000000)⟩⟩, ⟨.polynomial 25, [3, 85, 68], ⟨45, true, (297613/1000000)⟩⟩, ⟨.polynomial 27, [15, 81, 28], ⟨234, true, (312639/1000000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (312639/1000000)⟩, ⟨45, true, (297613/1000000)⟩, ⟨568, true, (186777/1000000)⟩, ⟨168, true, (14019/125000)⟩, ⟨178, true, (174301/1000000)⟩, ⟨47, true, (111613/1000000)⟩, ⟨256, true, (181387/1000000)⟩, ⟨127, true, (228227/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 28, [16, 6, 14], ⟨235, true, (423599/1000000)⟩⟩, ⟨.polynomial 29, [82, 8, 68], ⟨125, true, (414227/1000000)⟩⟩, ⟨.polynomial 31, [14, 74, 67], ⟨359, true, (336437/1000000)⟩⟩, ⟨.polynomial 33, [79, 77, 6], ⟨138, true, (37269/125000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (312639/1000000)⟩⟩, ⟨.polynomial 38, [16], ⟨135, false, (873971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 87, 93, 38, 94, 5], ⟨357, true, (18829/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [71, 88, 94, 39, 17, 2, 1], ⟨137, false, (579247/1000000)⟩⟩]
def state32 : List Endpoint := [⟨137, false, (579247/1000000)⟩, ⟨357, true, (18829/125000)⟩, ⟨135, false, (873971/1000000)⟩, ⟨123, true, (312639/1000000)⟩, ⟨138, true, (37269/125000)⟩, ⟨359, true, (336437/1000000)⟩, ⟨125, true, (414227/1000000)⟩, ⟨235, true, (423599/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [72, 89, 95, 40, 32, 29, 77], ⟨478, true, (141439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [72, 89, 94, 42, 10, 22, 78], ⟨456, true, (147381/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 24, 46, 27, 96, 28, 76], ⟨169, true, (56837/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 85, 96, 28, 42, 30, 15], ⟨167, true, (153691/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 41, 94, 28, 35, 100, 13], ⟨56, true, (185641/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [73, 42, 95, 29, 11, 90, 84], ⟨156, true, (45233/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [63, 89, 39, 30, 35, 92, 5], ⟨468, true, (34133/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [73, 82, 22, 96, 15, 26, 94], ⟨347, true, (192949/1000000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (192949/1000000)⟩, ⟨468, true, (34133/250000)⟩, ⟨156, true, (45233/125000)⟩, ⟨56, true, (185641/500000)⟩, ⟨167, true, (153691/1000000)⟩, ⟨169, true, (56837/250000)⟩, ⟨456, true, (147381/1000000)⟩, ⟨478, true, (141439/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨347, true, (192949/1000000)⟩, ⟨468, true, (34133/250000)⟩, ⟨156, true, (45233/125000)⟩, ⟨56, true, (185641/500000)⟩, ⟨167, true, (153691/1000000)⟩, ⟨169, true, (56837/250000)⟩, ⟨456, true, (147381/1000000)⟩, ⟨137, false, (579247/1000000)⟩, ⟨357, true, (18829/125000)⟩, ⟨135, false, (873971/1000000)⟩, ⟨123, true, (312639/1000000)⟩, ⟨138, true, (37269/125000)⟩, ⟨359, true, (336437/1000000)⟩, ⟨235, true, (423599/1000000)⟩, ⟨234, true, (312639/1000000)⟩, ⟨568, true, (186777/1000000)⟩, ⟨256, true, (181387/1000000)⟩, ⟨126, true, (186749/1000000)⟩, ⟨15, true, (110533/1000000)⟩, ⟨13, true, (25217/200000)⟩, ⟨345, true, (126029/1000000)⟩, ⟨356, true, (17359/125000)⟩, ⟨137, true, (339057/1000000)⟩, ⟨248, true, (32229/100000)⟩, ⟨25, true, (49487/125000)⟩, ⟨237, true, (333087/1000000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 22, 24, 25, 26, 27, 30, 35, 37, 39, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 2, 53, 21, 67, 24, 66], ⟨26, true, (125231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 45, 23, 9, 68, 25, 67], ⟨27, true, (52627/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [34, 44, 51, 10, 21, 20, 65], ⟨17, true, (12411/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [10, 7, 55, 56, 13, 28], ⟨236, true, (103673/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 8, 56, 57, 60, 4], ⟨346, true, (2329/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 9, 57, 58, 33, 50], ⟨146, false, (474551/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [37, 11, 56, 59, 60, 18], ⟨356, true, (34721/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [37, 51, 52, 54, 21, 20, 17], ⟨237, true, (66941/200000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (66941/200000)⟩, ⟨356, true, (34721/250000)⟩, ⟨146, false, (474551/1000000)⟩, ⟨346, true, (2329/20000)⟩, ⟨236, true, (103673/1000000)⟩, ⟨17, true, (12411/125000)⟩, ⟨27, true, (52627/250000)⟩, ⟨26, true, (125231/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [38, 52, 53, 55, 67, 24, 25], ⟨267, true, (129221/1000000)⟩⟩, ⟨.polynomial 66, [32, 49], ⟨48, true, (223557/1000000)⟩⟩, ⟨.polynomial 0, [8, 74, 68], ⟨25, true, (99127/250000)⟩⟩, ⟨.polynomial 40, [7, 27, 4], ⟨235, true, (52993/125000)⟩⟩, ⟨.polynomial 41, [71, 69, 13], ⟨248, true, (80633/250000)⟩⟩, ⟨.polynomial 42, [21, 62, 55], ⟨359, true, (42079/125000)⟩⟩, ⟨.polynomial 43, [67, 66, 18], ⟨137, true, (339691/1000000)⟩⟩, ⟨.polynomial 44, [68, 65, 20], ⟨139, true, (103337/250000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (103337/250000)⟩, ⟨137, true, (339691/1000000)⟩, ⟨359, true, (42079/125000)⟩, ⟨248, true, (80633/250000)⟩, ⟨235, true, (52993/125000)⟩, ⟨25, true, (99127/250000)⟩, ⟨48, true, (223557/1000000)⟩, ⟨267, true, (129221/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 68, [81, 69, 35, 9, 25], ⟨36, true, (18777/200000)⟩⟩, ⟨.polynomial 46, [27, 69, 9, 70, 24], ⟨236, true, (103933/1000000)⟩⟩, ⟨.polynomial 47, [38, 29, 73, 72, 46], ⟨358, true, (141633/1000000)⟩⟩, ⟨.polynomial 6, [73, 69, 5, 72, 50], ⟨356, true, (138911/1000000)⟩⟩, ⟨.polynomial 50, [80, 26, 79, 68, 14], ⟨245, true, (220011/1000000)⟩⟩, ⟨.polynomial 9, [86, 79, 85, 9, 62], ⟨357, true, (150679/1000000)⟩⟩, ⟨.polynomial 51, [76, 68, 3, 70, 51], ⟨345, true, (126091/1000000)⟩⟩, ⟨.polynomial 67, [89, 7, 86, 33, 56], ⟨13, true, (63429/500000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (63429/500000)⟩, ⟨345, true, (126091/1000000)⟩, ⟨357, true, (150679/1000000)⟩, ⟨245, true, (220011/1000000)⟩, ⟨356, true, (138911/1000000)⟩, ⟨358, true, (141633/1000000)⟩, ⟨236, true, (103933/1000000)⟩, ⟨36, true, (18777/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 11, [0, 67, 87, 78, 55], ⟨15, true, (110637/1000000)⟩⟩, ⟨.polynomial 54, [35, 28, 78, 14, 7, 0, 64], ⟨126, true, (7507/40000)⟩⟩, ⟨.polynomial 55, [36, 90, 11, 15, 18, 1, 65], ⟨127, true, (229153/1000000)⟩⟩, ⟨.polynomial 57, [6, 80, 33, 37, 86, 81, 55], ⟨256, true, (181803/1000000)⟩⟩, ⟨.polynomial 60, [93, 73, 3, 28, 4, 75, 37], ⟨47, true, (111773/1000000)⟩⟩, ⟨.polynomial 61, [75, 14, 10, 74, 84, 73, 56], ⟨178, true, (174549/1000000)⟩⟩, ⟨.polynomial 63, [84, 92, 5, 81, 6, 45, 69], ⟨168, true, (112439/1000000)⟩⟩, ⟨.polynomial 64, [8, 0, 79, 82, 85, 32, 59], ⟨568, true, (18707/100000)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (18707/100000)⟩, ⟨168, true, (112439/1000000)⟩, ⟨178, true, (174549/1000000)⟩, ⟨47, true, (111773/1000000)⟩, ⟨256, true, (181803/1000000)⟩, ⟨127, true, (229153/1000000)⟩, ⟨126, true, (7507/40000)⟩, ⟨15, true, (110637/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [3, 96, 79], ⟨45, true, (297773/1000000)⟩⟩, ⟨.polynomial 27, [15, 92, 28], ⟨234, true, (313383/1000000)⟩⟩, ⟨.polynomial 28, [16, 6, 14], ⟨235, true, (424647/1000000)⟩⟩, ⟨.polynomial 29, [93, 8, 79], ⟨125, true, (415153/1000000)⟩⟩, ⟨.polynomial 31, [14, 85, 78], ⟨359, true, (336679/1000000)⟩⟩, ⟨.polynomial 33, [90, 88, 6], ⟨138, true, (298439/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨123, true, (313383/1000000)⟩⟩, ⟨.polynomial 38, [16], ⟨135, false, (873909/1000000)⟩⟩]
def state38 : List Endpoint := [⟨135, false, (873909/1000000)⟩, ⟨123, true, (313383/1000000)⟩, ⟨138, true, (298439/1000000)⟩, ⟨359, true, (336679/1000000)⟩, ⟨125, true, (415153/1000000)⟩, ⟨235, true, (424647/1000000)⟩, ⟨234, true, (313383/1000000)⟩, ⟨45, true, (297773/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨135, false, (873909/1000000)⟩, ⟨123, true, (313383/1000000)⟩, ⟨138, true, (298439/1000000)⟩, ⟨359, true, (336679/1000000)⟩, ⟨125, true, (415153/1000000)⟩, ⟨235, true, (424647/1000000)⟩, ⟨234, true, (313383/1000000)⟩, ⟨45, true, (297773/1000000)⟩, ⟨568, true, (18707/100000)⟩, ⟨178, true, (174549/1000000)⟩, ⟨256, true, (181803/1000000)⟩, ⟨127, true, (229153/1000000)⟩, ⟨126, true, (7507/40000)⟩, ⟨15, true, (110637/1000000)⟩, ⟨13, true, (63429/500000)⟩, ⟨345, true, (126091/1000000)⟩, ⟨245, true, (220011/1000000)⟩, ⟨356, true, (138911/1000000)⟩, ⟨236, true, (103933/1000000)⟩, ⟨36, true, (18777/200000)⟩, ⟨139, true, (103337/250000)⟩, ⟨137, true, (339691/1000000)⟩, ⟨248, true, (80633/250000)⟩, ⟨25, true, (99127/250000)⟩, ⟨48, true, (223557/1000000)⟩, ⟨267, true, (129221/1000000)⟩, ⟨237, true, (66941/200000)⟩, ⟨346, true, (2329/20000)⟩, ⟨17, true, (12411/125000)⟩, ⟨27, true, (52627/250000)⟩, ⟨26, true, (125231/1000000)⟩, ⟨56, true, (185641/500000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 29, 30, 31, 32, 35, 37, 38, 39, 43, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [47, 64, 70, 29, 71, 5], ⟨357, true, (75387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [48, 65, 71, 30, 15, 2, 1], ⟨137, false, (578997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [49, 66, 72, 31, 26, 24, 54], ⟨478, true, (141533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [49, 66, 71, 33, 10, 19, 55], ⟨456, true, (2304/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 21, 35, 23, 73, 24, 53], ⟨169, true, (3574/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 62, 73, 24, 33, 26, 14], ⟨167, true, (9627/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 33, 71, 24, 29, 77, 13], ⟨56, true, (371523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [50, 34, 72, 25, 11, 67, 61], ⟨156, true, (18103/50000)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (18103/50000)⟩, ⟨56, true, (371523/1000000)⟩, ⟨167, true, (9627/62500)⟩, ⟨169, true, (3574/15625)⟩, ⟨456, true, (2304/15625)⟩, ⟨478, true, (141533/1000000)⟩, ⟨137, false, (578997/1000000)⟩, ⟨357, true, (75387/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [40, 66, 33, 26, 30, 69, 5], ⟨468, true, (136633/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 59, 20, 73, 15, 24, 71], ⟨347, true, (193081/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 69, 27, 83, 33, 82], ⟨26, true, (62649/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 61, 32, 10, 84, 34, 83], ⟨27, true, (105487/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 60, 67, 11, 26, 25, 81], ⟨17, true, (99397/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 71, 72, 14, 39], ⟨236, true, (104097/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 72, 73, 76, 4], ⟨346, true, (58261/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 73, 74, 49, 66], ⟨146, false, (94889/200000)⟩⟩]
def state40 : List Endpoint := [⟨146, false, (94889/200000)⟩, ⟨346, true, (58261/500000)⟩, ⟨236, true, (104097/1000000)⟩, ⟨17, true, (99397/1000000)⟩, ⟨27, true, (105487/500000)⟩, ⟨26, true, (62649/500000)⟩, ⟨347, true, (193081/1000000)⟩, ⟨468, true, (136633/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [53, 11, 72, 75, 76, 19], ⟨356, true, (138917/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 67, 68, 70, 23, 22, 18], ⟨237, true, (33551/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [54, 68, 69, 71, 83, 28, 30], ⟨267, true, (8093/62500)⟩⟩, ⟨.polynomial 66, [41, 65], ⟨48, true, (8949/40000)⟩⟩, ⟨.polynomial 0, [8, 90, 84], ⟨25, true, (198487/500000)⟩⟩, ⟨.polynomial 40, [7, 31, 4], ⟨235, true, (424817/1000000)⟩⟩, ⟨.polynomial 41, [87, 85, 13], ⟨248, true, (322633/1000000)⟩⟩, ⟨.polynomial 42, [22, 78, 71], ⟨359, true, (168387/500000)⟩⟩]
def state41 : List Endpoint := [⟨359, true, (168387/500000)⟩, ⟨248, true, (322633/1000000)⟩, ⟨235, true, (424817/1000000)⟩, ⟨25, true, (198487/500000)⟩, ⟨48, true, (8949/40000)⟩, ⟨267, true, (8093/62500)⟩, ⟨237, true, (33551/100000)⟩, ⟨356, true, (138917/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 43, [83, 82, 18], ⟨137, true, (5313/15625)⟩⟩, ⟨.polynomial 44, [84, 81, 20], ⟨139, true, (25921/62500)⟩⟩, ⟨.polynomial 68, [97, 85, 40, 9, 26], ⟨36, true, (94019/1000000)⟩⟩, ⟨.polynomial 46, [28, 85, 9, 86, 25], ⟨236, true, (52113/500000)⟩⟩, ⟨.polynomial 47, [43, 30, 89, 88, 62], ⟨358, true, (141709/1000000)⟩⟩, ⟨.polynomial 6, [89, 85, 5, 88, 66], ⟨356, true, (13893/100000)⟩⟩, ⟨.polynomial 50, [96, 26, 95, 84, 14], ⟨245, true, (13759/62500)⟩⟩, ⟨.polynomial 9, [102, 95, 101, 9, 78], ⟨357, true, (150797/1000000)⟩⟩]
def state42 : List Endpoint := [⟨357, true, (150797/1000000)⟩, ⟨245, true, (13759/62500)⟩, ⟨356, true, (13893/100000)⟩, ⟨358, true, (141709/1000000)⟩, ⟨236, true, (52113/500000)⟩, ⟨36, true, (94019/1000000)⟩, ⟨139, true, (25921/62500)⟩, ⟨137, true, (5313/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨357, true, (150797/1000000)⟩, ⟨245, true, (13759/62500)⟩, ⟨356, true, (13893/100000)⟩, ⟨358, true, (141709/1000000)⟩, ⟨236, true, (52113/500000)⟩, ⟨36, true, (94019/1000000)⟩, ⟨139, true, (25921/62500)⟩, ⟨137, true, (5313/15625)⟩, ⟨248, true, (322633/1000000)⟩, ⟨25, true, (198487/500000)⟩, ⟨48, true, (8949/40000)⟩, ⟨267, true, (8093/62500)⟩, ⟨237, true, (33551/100000)⟩, ⟨346, true, (58261/500000)⟩, ⟨17, true, (99397/1000000)⟩, ⟨27, true, (105487/500000)⟩, ⟨26, true, (62649/500000)⟩, ⟨347, true, (193081/1000000)⟩, ⟨468, true, (136633/1000000)⟩, ⟨56, true, (371523/1000000)⟩, ⟨456, true, (2304/15625)⟩, ⟨135, false, (873909/1000000)⟩, ⟨123, true, (313383/1000000)⟩, ⟨568, true, (18707/100000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 25, 28, 32, 33, 40, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [52, 44, 3, 46, 27], ⟨345, true, (31529/250000)⟩⟩, ⟨.polynomial 67, [65, 7, 62, 23, 32], ⟨13, true, (127231/1000000)⟩⟩, ⟨.polynomial 11, [0, 43, 63, 54, 31], ⟨15, true, (110687/1000000)⟩⟩, ⟨.polynomial 54, [25, 22, 54, 12, 7, 0, 40], ⟨126, true, (188169/1000000)⟩⟩, ⟨.polynomial 55, [26, 66, 11, 13, 16, 1, 41], ⟨127, true, (28711/125000)⟩⟩, ⟨.polynomial 57, [6, 56, 25, 27, 62, 57, 31], ⟨256, true, (45501/250000)⟩⟩, ⟨.polynomial 60, [69, 49, 3, 23, 4, 51, 27], ⟨47, true, (111849/1000000)⟩⟩, ⟨.polynomial 61, [51, 14, 10, 50, 60, 49, 32], ⟨178, true, (43669/250000)⟩⟩]
def state43 : List Endpoint := [⟨178, true, (43669/250000)⟩, ⟨47, true, (111849/1000000)⟩, ⟨256, true, (45501/250000)⟩, ⟨127, true, (28711/125000)⟩, ⟨126, true, (188169/1000000)⟩, ⟨15, true, (110687/1000000)⟩, ⟨13, true, (127231/1000000)⟩, ⟨345, true, (31529/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 63, [60, 68, 5, 57, 6, 31, 45], ⟨168, true, (56283/500000)⟩⟩, ⟨.polynomial 64, [8, 0, 55, 58, 61, 27, 35], ⟨568, true, (187193/1000000)⟩⟩, ⟨.polynomial 25, [3, 72, 55], ⟨45, true, (297849/1000000)⟩⟩, ⟨.polynomial 27, [15, 68, 24], ⟨234, true, (78437/250000)⟩⟩, ⟨.polynomial 28, [16, 6, 14], ⟨235, true, (10629/25000)⟩⟩, ⟨.polynomial 29, [69, 8, 55], ⟨125, true, (51961/125000)⟩⟩, ⟨.polynomial 31, [14, 61, 54], ⟨359, true, (336797/1000000)⟩⟩, ⟨.polynomial 33, [66, 64, 6], ⟨138, true, (149283/500000)⟩⟩]
def state44 : List Endpoint := [⟨138, true, (149283/500000)⟩, ⟨359, true, (336797/1000000)⟩, ⟨125, true, (51961/125000)⟩, ⟨235, true, (10629/25000)⟩, ⟨234, true, (78437/250000)⟩, ⟨45, true, (297849/1000000)⟩, ⟨568, true, (187193/1000000)⟩, ⟨168, true, (56283/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [4], ⟨123, true, (78437/250000)⟩⟩, ⟨.polynomial 38, [16], ⟨135, false, (218471/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [57, 74, 80, 33, 81, 5], ⟨357, true, (150843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [58, 75, 81, 34, 17, 2, 1], ⟨137, false, (578879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 76, 82, 35, 30, 28, 64], ⟨478, true, (141569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 76, 81, 37, 10, 22, 65], ⟨456, true, (14749/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 24, 41, 27, 83, 28, 63], ⟨169, true, (229413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 72, 83, 28, 37, 30, 15], ⟨167, true, (154203/1000000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (154203/1000000)⟩, ⟨169, true, (229413/1000000)⟩, ⟨456, true, (14749/100000)⟩, ⟨478, true, (141569/1000000)⟩, ⟨137, false, (578879/1000000)⟩, ⟨357, true, (150843/1000000)⟩, ⟨135, false, (218471/250000)⟩, ⟨123, true, (78437/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 37, 81, 28, 33, 87, 13], ⟨56, true, (92917/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 38, 82, 29, 11, 77, 71], ⟨156, true, (36217/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [50, 76, 37, 30, 34, 79, 5], ⟨468, true, (68339/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 69, 22, 83, 15, 26, 81], ⟨347, true, (193141/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 79, 30, 93, 37, 92], ⟨26, true, (125349/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 71, 36, 10, 94, 38, 93], ⟨27, true, (211277/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 70, 77, 11, 28, 27, 91], ⟨17, true, (1989/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 7, 81, 82, 85, 3], ⟨346, true, (23311/200000)⟩⟩]
def state46 : List Endpoint := [⟨346, true, (23311/200000)⟩, ⟨17, true, (1989/20000)⟩, ⟨27, true, (211277/1000000)⟩, ⟨26, true, (125349/1000000)⟩, ⟨347, true, (193141/1000000)⟩, ⟨468, true, (68339/500000)⟩, ⟨156, true, (36217/100000)⟩, ⟨56, true, (92917/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨346, true, (23311/200000)⟩, ⟨17, true, (1989/20000)⟩, ⟨27, true, (211277/1000000)⟩, ⟨26, true, (125349/1000000)⟩, ⟨347, true, (193141/1000000)⟩, ⟨468, true, (68339/500000)⟩, ⟨56, true, (92917/250000)⟩, ⟨167, true, (154203/1000000)⟩, ⟨169, true, (229413/1000000)⟩, ⟨456, true, (14749/100000)⟩, ⟨137, false, (578879/1000000)⟩, ⟨357, true, (150843/1000000)⟩, ⟨135, false, (218471/250000)⟩, ⟨123, true, (78437/250000)⟩, ⟨138, true, (149283/500000)⟩, ⟨359, true, (336797/1000000)⟩, ⟨235, true, (10629/25000)⟩, ⟨234, true, (78437/250000)⟩, ⟨568, true, (187193/1000000)⟩, ⟨256, true, (45501/250000)⟩, ⟨126, true, (188169/1000000)⟩, ⟨13, true, (127231/1000000)⟩, ⟨345, true, (31529/250000)⟩, ⟨248, true, (322633/1000000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 26, 28, 30, 31, 40, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [10, 7, 50, 51, 26, 43], ⟨146, false, (94879/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [30, 9, 49, 52, 53, 16], ⟨356, true, (138933/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 44, 45, 47, 19, 18, 15], ⟨237, true, (10497/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [31, 45, 46, 48, 60, 22, 23], ⟨267, true, (64813/500000)⟩⟩, ⟨.polynomial 66, [27, 42], ⟨48, true, (44759/200000)⟩⟩, ⟨.polynomial 0, [7, 67, 61], ⟨25, true, (397277/1000000)⟩⟩, ⟨.polynomial 41, [63, 61, 11], ⟨248, true, (161339/500000)⟩⟩, ⟨.polynomial 42, [18, 54, 47], ⟨359, true, (336843/1000000)⟩⟩]
def state47 : List Endpoint := [⟨359, true, (336843/1000000)⟩, ⟨248, true, (161339/500000)⟩, ⟨25, true, (397277/1000000)⟩, ⟨48, true, (44759/200000)⟩, ⟨267, true, (64813/500000)⟩, ⟨237, true, (10497/31250)⟩, ⟨356, true, (138933/1000000)⟩, ⟨146, false, (94879/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [59, 58, 15], ⟨137, true, (340203/1000000)⟩⟩, ⟨.polynomial 44, [60, 57, 17], ⟨139, true, (415413/1000000)⟩⟩, ⟨.polynomial 68, [73, 61, 31, 8, 22], ⟨36, true, (23521/250000)⟩⟩, ⟨.polynomial 46, [24, 61, 8, 62, 21], ⟨236, true, (10437/100000)⟩⟩, ⟨.polynomial 47, [34, 26, 65, 64, 38], ⟨358, true, (141741/1000000)⟩⟩, ⟨.polynomial 6, [65, 61, 5, 64, 42], ⟨356, true, (138939/1000000)⟩⟩, ⟨.polynomial 50, [72, 23, 71, 60, 13], ⟨245, true, (110103/500000)⟩⟩, ⟨.polynomial 51, [67, 59, 2, 61, 42], ⟨345, true, (126127/1000000)⟩⟩]
def state48 : List Endpoint := [⟨345, true, (126127/1000000)⟩, ⟨245, true, (110103/500000)⟩, ⟨356, true, (138939/1000000)⟩, ⟨358, true, (141741/1000000)⟩, ⟨236, true, (10437/100000)⟩, ⟨36, true, (23521/250000)⟩, ⟨139, true, (415413/1000000)⟩, ⟨137, true, (340203/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [80, 6, 77, 29, 47], ⟨13, true, (127413/1000000)⟩⟩, ⟨.polynomial 11, [0, 58, 78, 69, 46], ⟨15, true, (13839/125000)⟩⟩, ⟨.polynomial 54, [31, 24, 69, 12, 6, 0, 55], ⟨126, true, (188429/1000000)⟩⟩, ⟨.polynomial 55, [32, 81, 10, 13, 16, 1, 56], ⟨127, true, (229981/1000000)⟩⟩, ⟨.polynomial 57, [5, 71, 29, 33, 77, 72, 46], ⟨256, true, (91051/500000)⟩⟩, ⟨.polynomial 60, [84, 64, 3, 25, 4, 66, 33], ⟨47, true, (27971/250000)⟩⟩, ⟨.polynomial 61, [66, 13, 9, 65, 75, 64, 47], ⟨178, true, (174737/1000000)⟩⟩, ⟨.polynomial 63, [75, 83, 5, 72, 6, 41, 60], ⟨168, true, (56313/500000)⟩⟩]
def state49 : List Endpoint := [⟨168, true, (56313/500000)⟩, ⟨178, true, (174737/1000000)⟩, ⟨47, true, (27971/250000)⟩, ⟨256, true, (91051/500000)⟩, ⟨127, true, (229981/1000000)⟩, ⟨126, true, (188429/1000000)⟩, ⟨15, true, (13839/125000)⟩, ⟨13, true, (127413/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [8, 0, 70, 73, 76, 29, 50], ⟨568, true, (187249/1000000)⟩⟩, ⟨.polynomial 25, [3, 87, 70], ⟨45, true, (74471/250000)⟩⟩, ⟨.polynomial 27, [14, 83, 26], ⟨234, true, (12557/40000)⟩⟩, ⟨.polynomial 28, [15, 6, 13], ⟨235, true, (425411/1000000)⟩⟩, ⟨.polynomial 29, [84, 8, 70], ⟨125, true, (415981/1000000)⟩⟩, ⟨.polynomial 33, [80, 78, 5], ⟨138, true, (149313/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨123, true, (12557/40000)⟩⟩, ⟨.polynomial 38, [15], ⟨135, false, (873873/1000000)⟩⟩]
def state50 : List Endpoint := [⟨135, false, (873873/1000000)⟩, ⟨123, true, (12557/40000)⟩, ⟨138, true, (149313/500000)⟩, ⟨125, true, (415981/1000000)⟩, ⟨235, true, (425411/1000000)⟩, ⟨234, true, (12557/40000)⟩, ⟨45, true, (74471/250000)⟩, ⟨568, true, (187249/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 88, 94, 34, 95, 4], ⟨357, true, (150877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [72, 89, 95, 35, 16, 2, 1], ⟨137, false, (578823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 90, 96, 36, 29, 27, 78], ⟨478, true, (28317/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 90, 95, 38, 9, 20, 79], ⟨456, true, (73753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 22, 42, 25, 97, 26, 77], ⟨169, true, (229753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [73, 86, 97, 26, 38, 28, 14], ⟨167, true, (154287/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 38, 95, 26, 32, 101, 12], ⟨56, true, (371751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [74, 39, 96, 27, 10, 91, 85], ⟨156, true, (362229/1000000)⟩⟩]
def state51 : List Endpoint := [⟨156, true, (362229/1000000)⟩, ⟨56, true, (371751/1000000)⟩, ⟨167, true, (154287/1000000)⟩, ⟨169, true, (229753/1000000)⟩, ⟨456, true, (73753/500000)⟩, ⟨478, true, (28317/200000)⟩, ⟨137, false, (578823/1000000)⟩, ⟨357, true, (150877/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨156, true, (362229/1000000)⟩, ⟨56, true, (371751/1000000)⟩, ⟨167, true, (154287/1000000)⟩, ⟨169, true, (229753/1000000)⟩, ⟨456, true, (73753/500000)⟩, ⟨478, true, (28317/200000)⟩, ⟨137, false, (578823/1000000)⟩, ⟨357, true, (150877/1000000)⟩, ⟨135, false, (873873/1000000)⟩, ⟨123, true, (12557/40000)⟩, ⟨138, true, (149313/500000)⟩, ⟨235, true, (425411/1000000)⟩, ⟨234, true, (12557/40000)⟩, ⟨568, true, (187249/1000000)⟩, ⟨256, true, (91051/500000)⟩, ⟨127, true, (229981/1000000)⟩, ⟨126, true, (188429/1000000)⟩, ⟨15, true, (13839/125000)⟩, ⟨13, true, (127413/1000000)⟩, ⟨345, true, (126127/1000000)⟩, ⟨356, true, (138939/1000000)⟩, ⟨236, true, (10437/100000)⟩, ⟨137, true, (340203/1000000)⟩, ⟨248, true, (161339/500000)⟩, ⟨25, true, (397277/1000000)⟩, ⟨267, true, (64813/500000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨258, false, (102729746573/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 19, 20, 21, 22, 23, 24, 26, 28, 31, 33, 34, 36, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [26, 52, 25, 21, 23, 55, 5], ⟨468, true, (1367/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [36, 45, 16, 59, 13, 20, 57], ⟨347, true, (19317/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 55, 22, 69, 26, 68], ⟨26, true, (62691/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 3, 56, 23, 68, 21], ⟨36, true, (18823/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 48, 26, 11, 71, 28, 70], ⟨27, true, (3304/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [37, 47, 54, 12, 23, 22, 68], ⟨17, true, (24869/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 58, 59, 62, 4], ⟨346, true, (116571/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 59, 60, 35, 52], ⟨146, false, (474371/1000000)⟩⟩]
def state52 : List Endpoint := [⟨146, false, (474371/1000000)⟩, ⟨346, true, (116571/1000000)⟩, ⟨17, true, (24869/250000)⟩, ⟨27, true, (3304/15625)⟩, ⟨36, true, (18823/200000)⟩, ⟨26, true, (62691/500000)⟩, ⟨347, true, (19317/100000)⟩, ⟨468, true, (1367/10000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 52, 53, 55, 20, 19, 17], ⟨237, true, (10503/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [39, 53, 54, 56, 68, 23, 25], ⟨267, true, (129697/1000000)⟩⟩, ⟨.polynomial 66, [33, 50], ⟨48, true, (111913/500000)⟩⟩, ⟨.polynomial 0, [6, 75, 69], ⟨25, true, (24841/62500)⟩⟩, ⟨.polynomial 41, [71, 69, 11], ⟨248, true, (3227/10000)⟩⟩, ⟨.polynomial 42, [20, 62, 55], ⟨359, true, (336877/1000000)⟩⟩, ⟨.polynomial 43, [67, 66, 16], ⟨137, true, (340287/1000000)⟩⟩, ⟨.polynomial 44, [68, 65, 18], ⟨139, true, (415753/1000000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (415753/1000000)⟩, ⟨137, true, (340287/1000000)⟩, ⟨359, true, (336877/1000000)⟩, ⟨248, true, (3227/10000)⟩, ⟨25, true, (24841/62500)⟩, ⟨48, true, (111913/500000)⟩, ⟨267, true, (129697/1000000)⟩, ⟨237, true, (10503/31250)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 46, [25, 68, 7, 69, 22], ⟨236, true, (104439/1000000)⟩⟩, ⟨.polynomial 47, [36, 27, 72, 71, 45], ⟨358, true, (141757/1000000)⟩⟩, ⟨.polynomial 6, [72, 68, 4, 71, 49], ⟨356, true, (2171/15625)⟩⟩, ⟨.polynomial 50, [79, 23, 78, 67, 11], ⟨245, true, (44047/200000)⟩⟩, ⟨.polynomial 51, [74, 66, 2, 68, 49], ⟨345, true, (31533/250000)⟩⟩, ⟨.polynomial 67, [87, 5, 84, 30, 54], ⟨13, true, (127503/1000000)⟩⟩, ⟨.polynomial 11, [0, 65, 85, 76, 53], ⟨15, true, (27681/250000)⟩⟩, ⟨.polynomial 55, [32, 87, 8, 11, 14, 0, 62], ⟨127, true, (230137/1000000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (230137/1000000)⟩, ⟨15, true, (27681/250000)⟩, ⟨13, true, (127503/1000000)⟩, ⟨345, true, (31533/250000)⟩, ⟨245, true, (44047/200000)⟩, ⟨356, true, (2171/15625)⟩, ⟨358, true, (141757/1000000)⟩, ⟨236, true, (104439/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 69, [4, 86, 70, 21, 11, 25, 58], ⟨46, true, (4627/25000)⟩⟩, ⟨.polynomial 57, [5, 78, 29, 34, 84, 79, 53], ⟨256, true, (182149/1000000)⟩⟩, ⟨.polynomial 60, [91, 71, 3, 24, 4, 73, 34], ⟨47, true, (55951/500000)⟩⟩, ⟨.polynomial 61, [73, 12, 9, 72, 82, 71, 54], ⟨178, true, (10923/62500)⟩⟩, ⟨.polynomial 63, [82, 90, 5, 79, 6, 41, 67], ⟨168, true, (56327/500000)⟩⟩, ⟨.polynomial 25, [2, 93, 76], ⟨45, true, (148951/500000)⟩⟩, ⟨.polynomial 27, [13, 89, 23], ⟨234, true, (31401/100000)⟩⟩, ⟨.polynomial 28, [14, 5, 12], ⟨235, true, (106383/250000)⟩⟩]
def state55 : List Endpoint := [⟨235, true, (106383/250000)⟩, ⟨234, true, (31401/100000)⟩, ⟨45, true, (148951/500000)⟩, ⟨168, true, (56327/500000)⟩, ⟨178, true, (10923/62500)⟩, ⟨47, true, (55951/500000)⟩, ⟨256, true, (182149/1000000)⟩, ⟨46, true, (4627/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨235, true, (106383/250000)⟩, ⟨234, true, (31401/100000)⟩, ⟨45, true, (148951/500000)⟩, ⟨168, true, (56327/500000)⟩, ⟨178, true, (10923/62500)⟩, ⟨256, true, (182149/1000000)⟩, ⟨46, true, (4627/25000)⟩, ⟨127, true, (230137/1000000)⟩, ⟨15, true, (27681/250000)⟩, ⟨13, true, (127503/1000000)⟩, ⟨345, true, (31533/250000)⟩, ⟨245, true, (44047/200000)⟩, ⟨356, true, (2171/15625)⟩, ⟨236, true, (104439/1000000)⟩, ⟨139, true, (415753/1000000)⟩, ⟨137, true, (340287/1000000)⟩, ⟨248, true, (3227/10000)⟩, ⟨25, true, (24841/62500)⟩, ⟨48, true, (111913/500000)⟩, ⟨267, true, (129697/1000000)⟩, ⟨237, true, (10503/31250)⟩, ⟨346, true, (116571/1000000)⟩, ⟨17, true, (24869/250000)⟩, ⟨27, true, (3304/15625)⟩, ⟨36, true, (18823/200000)⟩, ⟨26, true, (62691/500000)⟩, ⟨56, true, (371751/1000000)⟩, ⟨237, false, (24193/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨145, false, (467641/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (748547/1000000)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨125, false, (412009743663/500000000000)⟩, ⟨235, false, (748547/1000000)⟩, ⟨234, false, (327774508907/500000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨28, false, (22664702953/40000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 33, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 29, [58, 7, 44], ⟨125, true, (416137/1000000)⟩⟩, ⟨.polynomial 33, [54, 52, 4], ⟨138, true, (149327/500000)⟩⟩, ⟨.polynomial 35, [3], ⟨123, true, (31401/100000)⟩⟩, ⟨.polynomial 38, [13], ⟨135, false, (218467/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [45, 62, 68, 27, 69, 4], ⟨357, true, (150893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [46, 63, 69, 28, 14, 2, 1], ⟨137, false, (144699/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [47, 64, 70, 29, 24, 22, 52], ⟨478, true, (17699/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [47, 64, 69, 32, 9, 18, 53], ⟨456, true, (73757/500000)⟩⟩]
def state56 : List Endpoint := [⟨456, true, (73757/500000)⟩, ⟨478, true, (17699/125000)⟩, ⟨137, false, (144699/250000)⟩, ⟨357, true, (150893/1000000)⟩, ⟨135, false, (218467/250000)⟩, ⟨123, true, (31401/100000)⟩, ⟨138, true, (149327/500000)⟩, ⟨125, true, (416137/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 20, 34, 32, 71, 22, 51], ⟨169, true, (28741/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 60, 71, 33, 31, 24, 13], ⟨167, true, (19291/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 31, 69, 23, 27, 75, 12], ⟨56, true, (371797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 32, 70, 24, 10, 65, 59], ⟨156, true, (18113/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [48, 24, 17, 25, 78, 21, 20], ⟨16, true, (25967/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [40, 65, 32, 26, 29, 68, 6], ⟨468, true, (13671/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 58, 21, 72, 15, 24, 70], ⟨347, true, (193183/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 3, 68, 27, 82, 32, 81], ⟨26, true, (125401/1000000)⟩⟩]
def state57 : List Endpoint := [⟨26, true, (125401/1000000)⟩, ⟨347, true, (193183/1000000)⟩, ⟨468, true, (13671/100000)⟩, ⟨16, true, (25967/250000)⟩, ⟨156, true, (18113/50000)⟩, ⟨56, true, (371797/1000000)⟩, ⟨167, true, (19291/125000)⟩, ⟨169, true, (28741/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 4, 69, 28, 81, 25], ⟨36, true, (9413/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 61, 32, 12, 84, 34, 83], ⟨27, true, (52889/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 60, 67, 13, 27, 26, 81], ⟨17, true, (3109/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 9, 71, 72, 16, 39], ⟨236, true, (104457/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 10, 72, 73, 76, 5], ⟨346, true, (58289/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 11, 73, 74, 50, 66], ⟨146, false, (474359/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 66, 67, 69, 28, 11, 9], ⟨67, true, (173301/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [54, 67, 68, 70, 24, 23, 20], ⟨237, true, (84047/250000)⟩⟩]
def state58 : List Endpoint := [⟨237, true, (84047/250000)⟩, ⟨67, true, (173301/1000000)⟩, ⟨146, false, (474359/1000000)⟩, ⟨346, true, (58289/500000)⟩, ⟨236, true, (104457/1000000)⟩, ⟨17, true, (3109/31250)⟩, ⟨27, true, (52889/250000)⟩, ⟨36, true, (9413/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨237, true, (84047/250000)⟩, ⟨67, true, (173301/1000000)⟩, ⟨146, false, (474359/1000000)⟩, ⟨346, true, (58289/500000)⟩, ⟨236, true, (104457/1000000)⟩, ⟨17, true, (3109/31250)⟩, ⟨27, true, (52889/250000)⟩, ⟨36, true, (9413/100000)⟩, ⟨26, true, (125401/1000000)⟩, ⟨468, true, (13671/100000)⟩, ⟨167, true, (19291/125000)⟩, ⟨169, true, (28741/125000)⟩, ⟨456, true, (73757/500000)⟩, ⟨137, false, (144699/250000)⟩, ⟨357, true, (150893/1000000)⟩, ⟨135, false, (218467/250000)⟩, ⟨123, true, (31401/100000)⟩, ⟨138, true, (149327/500000)⟩, ⟨256, true, (182149/1000000)⟩, ⟨345, true, (31533/250000)⟩, ⟨356, true, (2171/15625)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (206314460623/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (66527495967/125000000000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (532359/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (532359/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 18, 19, 20, 21, 22, 29, 34, 36, 52, 53, 54, 56, 58, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 70, [8, 48, 43], ⟨28, true, (311401/1000000)⟩⟩, ⟨.polynomial 71, [8, 2, 39], ⟨37, true, (360431/1000000)⟩⟩, ⟨.polynomial 40, [6, 20, 22], ⟨235, true, (8511/20000)⟩⟩, ⟨.polynomial 41, [48, 46, 12], ⟨248, true, (32271/100000)⟩⟩, ⟨.polynomial 42, [18, 39, 33], ⟨359, true, (336893/1000000)⟩⟩, ⟨.polynomial 43, [44, 43, 15], ⟨137, true, (42541/125000)⟩⟩, ⟨.polynomial 44, [45, 42, 17], ⟨139, true, (51991/125000)⟩⟩, ⟨.polynomial 46, [23, 45, 7, 46, 20], ⟨236, true, (13059/125000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (13059/125000)⟩, ⟨139, true, (51991/125000)⟩, ⟨137, true, (42541/125000)⟩, ⟨359, true, (336893/1000000)⟩, ⟨248, true, (32271/100000)⟩, ⟨235, true, (8511/20000)⟩, ⟨37, true, (360431/1000000)⟩, ⟨28, true, (311401/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 47, [27, 25, 49, 48, 30], ⟨358, true, (141763/1000000)⟩⟩, ⟨.polynomial 6, [49, 45, 4, 48, 33], ⟨356, true, (69473/500000)⟩⟩, ⟨.polynomial 50, [56, 22, 55, 44, 12], ⟨245, true, (220249/1000000)⟩⟩, ⟨.polynomial 9, [62, 55, 61, 8, 39], ⟨357, true, (30179/200000)⟩⟩, ⟨.polynomial 51, [52, 45, 3, 46, 35], ⟨345, true, (63067/500000)⟩⟩, ⟨.polynomial 67, [65, 6, 62, 29, 38], ⟨13, true, (127549/1000000)⟩⟩, ⟨.polynomial 13, [56, 44, 7, 48, 29], ⟨149, true, (23681/125000)⟩⟩, ⟨.polynomial 57, [4, 54, 27, 31, 60, 55, 37], ⟨256, true, (45543/250000)⟩⟩]
def state60 : List Endpoint := [⟨256, true, (45543/250000)⟩, ⟨149, true, (23681/125000)⟩, ⟨13, true, (127549/1000000)⟩, ⟨345, true, (63067/500000)⟩, ⟨357, true, (30179/200000)⟩, ⟨245, true, (220249/1000000)⟩, ⟨356, true, (69473/500000)⟩, ⟨358, true, (141763/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 61, [49, 10, 7, 48, 57, 47, 37], ⟨178, true, (87391/500000)⟩⟩, ⟨.polynomial 27, [9, 62, 20], ⟨234, true, (6281/20000)⟩⟩, ⟨.polynomial 28, [10, 2, 8], ⟨235, true, (42559/100000)⟩⟩, ⟨.polynomial 31, [7, 54, 48], ⟨359, true, (67379/200000)⟩⟩, ⟨.polynomial 35, [2], ⟨123, true, (6281/20000)⟩⟩, ⟨.polynomial 38, [8], ⟨135, false, (436933/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 66, 72, 28, 73, 3], ⟨357, true, (150901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [51, 67, 73, 29, 9, 2, 1], ⟨137, false, (578783/1000000)⟩⟩]
def state61 : List Endpoint := [⟨137, false, (578783/1000000)⟩, ⟨357, true, (150901/1000000)⟩, ⟨135, false, (436933/500000)⟩, ⟨123, true, (6281/20000)⟩, ⟨359, true, (67379/200000)⟩, ⟨235, true, (42559/100000)⟩, ⟨234, true, (6281/20000)⟩, ⟨178, true, (87391/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨137, false, (578783/1000000)⟩, ⟨357, true, (150901/1000000)⟩, ⟨123, true, (6281/20000)⟩, ⟨359, true, (67379/200000)⟩, ⟨235, true, (42559/100000)⟩, ⟨178, true, (87391/500000)⟩, ⟨149, true, (23681/125000)⟩, ⟨356, true, (69473/500000)⟩, ⟨139, true, (51991/125000)⟩, ⟨137, true, (42541/125000)⟩, ⟨248, true, (32271/100000)⟩, ⟨37, true, (360431/1000000)⟩, ⟨28, true, (311401/1000000)⟩, ⟨237, true, (84047/250000)⟩, ⟨17, true, (3109/31250)⟩, ⟨36, true, (9413/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨38, false, (53746657443/100000000000)⟩, ⟨35, false, (219063/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 3, 4, 5, 7, 9, 14, 17, 18, 20, 22, 23, 24, 29, 31, 45, 46, 50, 51, 54, 56, 60, 61, 62, 63, 65, 69, 71, 72, 73, 74, 76] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [19, 1, 31, 11, 30, 8, 20], ⟨179, true, (127273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [19, 24, 30, 16, 15, 10, 6], ⟨167, true, (38587/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 0, 26, 27, 4, 15], ⟨236, true, (104481/1000000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (104481/1000000)⟩, ⟨167, true, (38587/250000)⟩, ⟨179, true, (127273/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-311401/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-42559/100000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-32271/100000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-67379/200000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-23681/125000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-104481/1000000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-127273/1000000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-69473/500000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-150901/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (311401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((311401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (42559/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((42559/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (32271/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((32271/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (67379/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((67379/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (23681/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((23681/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (104481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((104481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (127273/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((127273/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (69473/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((69473/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (150901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((150901/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((38637/250000),(28757/50000)), ((129007/1000000),(450119/1000000)), ((554579/1000000),(437791/500000)), ((266647/500000),(436011/500000)), ((106957/200000),(437791/500000)), ((266647/500000),(175087/200000)), ((187699/500000),(183889/250000)), ((139923/1000000),(454843/1000000)), ((282837/1000000),(362403/500000)), ((39123/62500),(220/251)), ((362357/500000),1), ((1946/15625),(62773/125000)), ((129007/1000000),(269407/500000)), ((362501/500000),1)]

def box0 : Box := [((74139/500000),(35967/62500)), ((127837/1000000),(225331/500000)), ((553427/1000000),(219063/250000)), ((532359/1000000),(437881/500000)), ((533837/1000000),(219063/250000)), ((532359/1000000),(437881/500000)), ((74353/200000),(370477/500000)), ((17303/125000),(114179/250000)), ((281693/1000000),(36303/50000)), ((25011/40000),(220/251)), ((90373/125000),1), ((62131/500000),(505751/1000000)), ((127837/1000000),(543057/1000000)), ((176643/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(74139/500000)⟩, ⟨1,1,true,(127837/1000000)⟩, ⟨2,12,true,(127837/1000000)⟩, ⟨3,11,true,(62131/500000)⟩, ⟨4,1,false,(225331/500000)⟩, ⟨4,2,true,(553427/1000000)⟩, ⟨5,11,false,(505751/1000000)⟩, ⟨6,10,true,(90373/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmpmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((74139/500000),(35967/62500)), ((127837/1000000),(225331/500000)), ((553427/1000000),(219063/250000)), ((532359/1000000),(873219/1000000)), ((33369/62500),(219063/250000)), ((532359/1000000),(437869/500000)), ((74353/200000),(368653/500000)), ((139603/1000000),(114179/250000)), ((281693/1000000),(36303/50000)), ((25011/40000),(220/251)), ((90373/125000),1), ((62131/500000),(505751/1000000)), ((127837/1000000),(539357/1000000)), ((724011/1000000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(33369/62500)⟩, ⟨8,3,false,(873219/1000000)⟩, ⟨9,12,false,(539357/1000000)⟩, ⟨10,13,true,(721807/1000000)⟩, ⟨11,5,false,(437869/500000)⟩, ⟨12,7,true,(139603/1000000)⟩, ⟨13,13,true,(724011/1000000)⟩, ⟨14,6,false,(368653/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((74139/500000),(35967/62500)), ((127837/1000000),(225331/500000)), ((553427/1000000),(218957/250000)), ((532359/1000000),(873219/1000000)), ((33369/62500),(218957/250000)), ((532359/1000000),(437869/500000)), ((373773/1000000),(736221/1000000)), ((139603/1000000),(456553/1000000)), ((140903/500000),(725351/1000000)), ((625359/1000000),(220/251)), ((90373/125000),1), ((62131/500000),(505751/1000000)), ((127837/1000000),(539357/1000000)), ((724011/1000000),1)]
def cutGroup2 : List Cut := [⟨15,8,false,(725351/1000000)⟩, ⟨16,9,true,(625359/1000000)⟩, ⟨17,8,true,(140903/500000)⟩, ⟨18,7,false,(456553/1000000)⟩, ⟨19,6,true,(373773/1000000)⟩, ⟨20,6,false,(736221/1000000)⟩, ⟨21,2,false,(218957/250000)⟩, ⟨22,4,false,(218957/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((151961/1000000),(28763/50000)), ((25701/200000),(225331/500000)), ((553427/1000000),(218957/250000)), ((532513/1000000),(873219/1000000)), ((33369/62500),(218957/250000)), ((532513/1000000),(875667/1000000)), ((373773/1000000),(736221/1000000)), ((139603/1000000),(456553/1000000)), ((140903/500000),(725351/1000000)), ((625359/1000000),(220/251)), ((90373/125000),1), ((62131/500000),(505751/1000000)), ((63927/500000),(539357/1000000)), ((724011/1000000),1)]
def cutGroup3 : List Cut := [⟨23,5,false,(875667/1000000)⟩, ⟨24,12,true,(63927/500000)⟩, ⟨25,1,true,(63927/500000)⟩, ⟨26,0,false,(28763/50000)⟩, ⟨27,3,true,(532513/1000000)⟩, ⟨28,5,true,(532513/1000000)⟩, ⟨0,0,true,(151961/1000000)⟩, ⟨1,1,true,(25701/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((151961/1000000),(28763/50000)), ((25701/200000),(225119/500000)), ((110819/200000),(437899/500000)), ((532513/1000000),(873219/1000000)), ((534401/1000000),(218957/250000)), ((532513/1000000),(875667/1000000)), ((373773/1000000),(736221/1000000)), ((139603/1000000),(456553/1000000)), ((140903/500000),(725351/1000000)), ((625359/1000000),(220/251)), ((45259/62500),1), ((31111/250000),(20117/40000)), ((25701/200000),(539357/1000000)), ((724011/1000000),1)]
def cutGroup4 : List Cut := [⟨2,12,true,(25701/200000)⟩, ⟨3,11,true,(31111/250000)⟩, ⟨4,1,false,(225119/500000)⟩, ⟨4,2,true,(110819/200000)⟩, ⟨5,11,false,(20117/40000)⟩, ⟨6,2,false,(437899/500000)⟩, ⟨6,10,true,(45259/62500)⟩, ⟨7,4,true,(534401/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((151961/1000000),(28763/50000)), ((25701/200000),(225119/500000)), ((110819/200000),(437899/500000)), ((532513/1000000),(218171/250000)), ((534401/1000000),(218957/250000)), ((532513/1000000),(218889/250000)), ((373773/1000000),(736221/1000000)), ((34953/250000),(456553/1000000)), ((35273/125000),(181231/250000)), ((625513/1000000),(220/251)), ((45259/62500),1), ((31111/250000),(20117/40000)), ((25701/200000),(538933/1000000)), ((28977/40000),1)]
def cutGroup5 : List Cut := [⟨8,3,false,(218171/250000)⟩, ⟨9,12,false,(538933/1000000)⟩, ⟨11,5,false,(218889/250000)⟩, ⟨12,7,true,(34953/250000)⟩, ⟨13,13,true,(28977/40000)⟩, ⟨15,8,false,(181231/250000)⟩, ⟨16,9,true,(625513/1000000)⟩, ⟨17,8,true,(35273/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((151961/1000000),(28763/50000)), ((25701/200000),(225119/500000)), ((110819/200000),(875709/1000000)), ((532513/1000000),(218171/250000)), ((534401/1000000),(875709/1000000)), ((532513/1000000),(54721/62500)), ((187347/500000),(735701/1000000)), ((34953/250000),(56903/125000)), ((35273/125000),(181231/250000)), ((625513/1000000),(220/251)), ((45259/62500),1), ((31111/250000),(20117/40000)), ((8033/62500),(538933/1000000)), ((28977/40000),1)]
def cutGroup6 : List Cut := [⟨18,7,false,(56903/125000)⟩, ⟨19,6,true,(187347/500000)⟩, ⟨20,6,false,(735701/1000000)⟩, ⟨29,4,false,(437899/500000)⟩, ⟨21,2,false,(875709/1000000)⟩, ⟨22,4,false,(875709/1000000)⟩, ⟨23,5,false,(54721/62500)⟩, ⟨24,12,true,(8033/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((38637/250000),(287601/500000)), ((128989/1000000),(225119/500000)), ((110819/200000),(875709/1000000)), ((66621/125000),(218171/250000)), ((534401/1000000),(875709/1000000)), ((66621/125000),(54721/62500)), ((187347/500000),(735701/1000000)), ((34953/250000),(56903/125000)), ((35273/125000),(181231/250000)), ((625513/1000000),(220/251)), ((45259/62500),1), ((1946/15625),(20117/40000)), ((128989/1000000),(538933/1000000)), ((28977/40000),1)]
def cutGroup7 : List Cut := [⟨25,1,true,(8033/62500)⟩, ⟨26,0,false,(287601/500000)⟩, ⟨27,3,true,(66621/125000)⟩, ⟨28,5,true,(66621/125000)⟩, ⟨0,0,true,(38637/250000)⟩, ⟨1,1,true,(128989/1000000)⟩, ⟨2,12,true,(128989/1000000)⟩, ⟨3,11,true,(1946/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((38637/250000),(287601/500000)), ((128989/1000000),(450119/1000000)), ((554579/1000000),(218923/250000)), ((66621/125000),(436011/500000)), ((106957/200000),(875709/1000000)), ((66621/125000),(54721/62500)), ((187347/500000),(735701/1000000)), ((34953/250000),(56903/125000)), ((35273/125000),(181231/250000)), ((625513/1000000),(220/251)), ((362357/500000),1), ((1946/15625),(62773/125000)), ((128989/1000000),(269407/500000)), ((28977/40000),1)]
def cutGroup8 : List Cut := [⟨4,1,false,(450119/1000000)⟩, ⟨4,2,true,(554579/1000000)⟩, ⟨5,11,false,(62773/125000)⟩, ⟨6,2,false,(218923/250000)⟩, ⟨6,10,true,(362357/500000)⟩, ⟨7,4,true,(106957/200000)⟩, ⟨8,3,false,(436011/500000)⟩, ⟨9,12,false,(269407/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((38637/250000),(287601/500000)), ((128989/1000000),(450119/1000000)), ((554579/1000000),(218923/250000)), ((66621/125000),(436011/500000)), ((106957/200000),(875709/1000000)), ((66621/125000),(13679/15625)), ((187699/500000),(735701/1000000)), ((139923/1000000),(454843/1000000)), ((282837/1000000),(362403/500000)), ((39123/62500),(220/251)), ((362357/500000),1), ((1946/15625),(62773/125000)), ((128989/1000000),(269407/500000)), ((362501/500000),1)]
def cutGroup9 : List Cut := [⟨11,5,false,(13679/15625)⟩, ⟨12,7,true,(139923/1000000)⟩, ⟨13,13,true,(362501/500000)⟩, ⟨15,8,false,(362403/500000)⟩, ⟨16,9,true,(39123/62500)⟩, ⟨17,8,true,(282837/1000000)⟩, ⟨18,7,false,(454843/1000000)⟩, ⟨19,6,true,(187699/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((38637/250000),(28757/50000)), ((129007/1000000),(450119/1000000)), ((554579/1000000),(437791/500000)), ((66621/125000),(436011/500000)), ((106957/200000),(437791/500000)), ((66621/125000),(175087/200000)), ((187699/500000),(183889/250000)), ((139923/1000000),(454843/1000000)), ((282837/1000000),(362403/500000)), ((39123/62500),(220/251)), ((362357/500000),1), ((1946/15625),(62773/125000)), ((129007/1000000),(269407/500000)), ((362501/500000),1)]
def cutGroup10 : List Cut := [⟨20,6,false,(183889/250000)⟩, ⟨29,4,false,(218923/250000)⟩, ⟨21,2,false,(437791/500000)⟩, ⟨22,4,false,(437791/500000)⟩, ⟨23,5,false,(175087/200000)⟩, ⟨24,12,true,(129007/1000000)⟩, ⟨25,1,true,(129007/1000000)⟩, ⟨26,0,false,(28757/50000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨27,3,true,(266647/500000)⟩, ⟨28,5,true,(266647/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state62, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  exact coordinate_bounds p hbox hs hstate62


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23857376699/125000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-26172070281/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-14367604841/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-12831955323/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((1215688899/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-67657786261/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4243033319/125000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-43438266619/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((72225052723/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨135, false, (437791/500000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨128, false, (827283008243/1000000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨248, false, (325524052827/500000000000)⟩, ⟨245, false, (163648506817/250000000000)⟩, ⟨239, false, (29863/40000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨45, false, (64290432039/100000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨34, false, (208771133831/250000000000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (858770291/2000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (67449913157/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨345, true, (62209/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (86351493183/250000000000)⟩, ⟨249, true, (8565967101/31250000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨245, true, (89433951907/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (182296288967/500000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (13066046577/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (329840057/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((329840057/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (233353/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((233353/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (29863/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((29863/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437791/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437791/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (21110628293/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((21110628293/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (827283008243/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((827283008243/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (12819621637/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((12819621637/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (164516840281/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((164516840281/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (325524052827/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((325524052827/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (163648506817/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((163648506817/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (29863/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((29863/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (29863/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((29863/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (13020596493/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((13020596493/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (64290432039/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((64290432039/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (133670033619/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((133670033619/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437791/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437791/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (208771133831/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((208771133831/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (141432041327/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((141432041327/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (858770291/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((858770291/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (67449913157/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-67449913157/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (266647/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-266647/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62209/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62209/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86351493183/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86351493183/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (8565967101/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-8565967101/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (266647/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-266647/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (89433951907/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-89433951907/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (182296288967/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-182296288967/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (13066046577/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-13066046577/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 1 2 3 7 9
def clause : Clause := [[(-1,[237, 159]), (-1,[379, 125]), (1,[279, 135]), (-1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 64, 47], ⟨25, true, (9079/31250)⟩⟩, ⟨.polynomial 1, [77, 67, 76, 71, 20], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [77, 52, 74, 54, 8], ⟨24, true, (13201/62500)⟩⟩, ⟨.polynomial 3, [55, 48, 54, 49, 12], ⟨126, true, (116033/1000000)⟩⟩, ⟨.polynomial 4, [74, 46, 72, 48, 21], ⟨358, true, (23771/200000)⟩⟩, ⟨.polynomial 5, [48, 38, 46, 43, 7], ⟨346, true, (108243/1000000)⟩⟩, ⟨.polynomial 6, [46, 39, 45, 44, 8], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [4, 36, 74, 57, 17], ⟨48, true, (74461/500000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (74461/500000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨346, true, (108243/1000000)⟩, ⟨358, true, (23771/200000)⟩, ⟨126, true, (116033/1000000)⟩, ⟨24, true, (13201/62500)⟩, ⟨13, true, (106073/1000000)⟩, ⟨25, true, (9079/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 35, 60, 38, 9], ⟨247, true, (141911/1000000)⟩⟩, ⟨.polynomial 9, [79, 56, 73, 67, 28], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [85, 36, 70, 62, 15], ⟨14, true, (55181/500000)⟩⟩, ⟨.polynomial 11, [9, 35, 71, 51, 13], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 12, [64, 37, 60, 39, 13], ⟨127, true, (175097/1000000)⟩⟩, ⟨.polynomial 13, [56, 37, 49, 44, 17], ⟨149, true, (29109/200000)⟩⟩, ⟨.polynomial 14, [52, 5, 49, 66, 51, 65, 27], ⟨167, true, (34077/250000)⟩⟩, ⟨.polynomial 15, [53, 64, 48, 67, 51, 66, 28], ⟨169, true, (155193/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (155193/1000000)⟩, ⟨167, true, (34077/250000)⟩, ⟨149, true, (29109/200000)⟩, ⟨127, true, (175097/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (55181/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨247, true, (141911/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 90, 83, 73, 86, 67, 33], ⟨256, true, (24443/200000)⟩⟩, ⟨.polynomial 17, [6, 7, 44, 87, 79, 61, 21], ⟨47, true, (51729/500000)⟩⟩, ⟨.polynomial 18, [81, 13, 77, 58, 79, 11, 34], ⟨168, true, (50133/500000)⟩⟩, ⟨.polynomial 19, [71, 12, 15, 63, 70, 59, 31], ⟨146, true, (99733/500000)⟩⟩, ⟨.polynomial 20, [19, 47, 67, 9, 84, 72, 21], ⟨27, true, (186153/1000000)⟩⟩, ⟨.polynomial 21, [86, 48, 44, 10, 85, 1, 22], ⟨67, true, (23467/200000)⟩⟩, ⟨.polynomial 22, [78, 46, 54, 70, 76, 47, 26], ⟨279, true, (19191/200000)⟩⟩, ⟨.polynomial 23, [2, 87, 70], ⟨25, true, (372153/1000000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (372153/1000000)⟩, ⟨279, true, (19191/200000)⟩, ⟨67, true, (23467/200000)⟩, ⟨27, true, (186153/1000000)⟩, ⟨146, true, (99733/500000)⟩, ⟨168, true, (50133/500000)⟩, ⟨47, true, (51729/500000)⟩, ⟨256, true, (24443/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 88, 54], ⟨45, true, (144729/500000)⟩⟩, ⟨.polynomial 25, [89, 3, 48], ⟨56, true, (60667/200000)⟩⟩, ⟨.polynomial 26, [83, 77, 20], ⟨234, true, (294243/1000000)⟩⟩, ⟨.polynomial 27, [84, 10, 20], ⟨235, true, (173179/500000)⟩⟩, ⟨.polynomial 28, [75, 15, 53], ⟨125, true, (361097/1000000)⟩⟩, ⟨.polynomial 29, [76, 6, 51], ⟨259, true, (56391/200000)⟩⟩, ⟨.polynomial 30, [20, 62, 52], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 31, [69, 66, 16], ⟨137, true, (80577/250000)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (80577/250000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨259, true, (56391/200000)⟩, ⟨125, true, (361097/1000000)⟩, ⟨235, true, (173179/500000)⟩, ⟨234, true, (294243/1000000)⟩, ⟨56, true, (60667/200000)⟩, ⟨45, true, (144729/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨137, true, (80577/250000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨259, true, (56391/200000)⟩, ⟨125, true, (361097/1000000)⟩, ⟨235, true, (173179/500000)⟩, ⟨234, true, (294243/1000000)⟩, ⟨56, true, (60667/200000)⟩, ⟨45, true, (144729/500000)⟩, ⟨25, true, (372153/1000000)⟩, ⟨27, true, (186153/1000000)⟩, ⟨168, true, (50133/500000)⟩, ⟨47, true, (51729/500000)⟩, ⟨256, true, (24443/200000)⟩, ⟨169, true, (155193/1000000)⟩, ⟨149, true, (29109/200000)⟩, ⟨127, true, (175097/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨48, true, (74461/500000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨346, true, (108243/1000000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨135, false, (437791/500000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨239, false, (29863/40000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨45, false, (64290432039/100000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨34, false, (208771133831/250000000000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (858770291/2000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨345, true, (62209/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨245, true, (89433951907/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (182296288967/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 18, 19, 20, 24, 25, 26, 32, 33, 34, 35, 36, 37, 39, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 72, 74, 75, 76, 77, 79, 82, 83, 84, 85, 87, 89, 91, 92, 96, 101, 102, 103, 106, 107, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [51, 49, 10], ⟨138, true, (143133/500000)⟩⟩, ⟨.polynomial 33, [52, 49, 14], ⟨139, true, (341193/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨123, true, (294243/1000000)⟩⟩, ⟨.polynomial 35, [19], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 36, [50], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 37, [57], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [42, 63, 72, 15, 43, 35], ⟨237, false, (301599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [43, 64, 73, 16, 76, 12, 62], ⟨347, true, (89839/500000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (89839/500000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (294243/1000000)⟩, ⟨139, true, (341193/1000000)⟩, ⟨138, true, (143133/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [44, 65, 74, 17, 76, 12], ⟨357, true, (70111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [45, 66, 75, 18, 5, 6, 33], ⟨137, false, (585363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [46, 67, 76, 19, 27, 68, 54], ⟨478, true, (62803/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [46, 67, 75, 81, 18, 72, 55], ⟨456, true, (139411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 30, 18, 79, 77, 10, 52], ⟨169, true, (178983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [45, 62, 77, 80, 24, 5, 2], ⟨467, true, (120567/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [45, 59, 80, 25, 84, 73, 26], ⟨267, true, (97701/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 34, 74, 78, 23, 83, 22], ⟨56, true, (90249/250000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (90249/250000)⟩, ⟨267, true, (97701/1000000)⟩, ⟨467, true, (120567/1000000)⟩, ⟨169, true, (178983/1000000)⟩, ⟨456, true, (139411/1000000)⟩, ⟨478, true, (62803/500000)⟩, ⟨137, false, (585363/1000000)⟩, ⟨357, true, (70111/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 35, 75, 79, 19, 68, 62], ⟨156, true, (87983/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 36, 76, 80, 74, 8, 62], ⟨567, true, (19949/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [48, 37, 77, 81, 33, 18, 60], ⟨167, true, (69703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [12, 69, 4, 82, 77, 72, 8], ⟨468, true, (7919/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [47, 61, 35, 77, 25, 75, 74], ⟨347, true, (47461/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [45, 4, 72, 39, 93, 29, 92], ⟨26, true, (2453/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [46, 63, 22, 13, 94, 30, 93], ⟨27, true, (97879/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 62, 70, 14, 19, 39, 88], ⟨17, true, (19339/200000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (19339/200000)⟩, ⟨27, true, (97879/500000)⟩, ⟨26, true, (2453/20000)⟩, ⟨347, true, (47461/250000)⟩, ⟨468, true, (7919/62500)⟩, ⟨167, true, (69703/500000)⟩, ⟨567, true, (19949/200000)⟩, ⟨156, true, (87983/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [14, 5, 74, 75, 78, 3], ⟨346, true, (114889/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 6, 75, 76, 20, 67], ⟨146, false, (238563/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 13, 74, 77, 78, 27], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 68, 69, 72, 32, 31, 24], ⟨237, true, (304627/1000000)⟩⟩, ⟨.polynomial 0, [5, 94, 85], ⟨25, true, (190879/500000)⟩⟩, ⟨.polynomial 38, [92, 88, 4], ⟨234, true, (300889/1000000)⟩⟩, ⟨.polynomial 39, [93, 42, 3], ⟨235, true, (351499/1000000)⟩⟩, ⟨.polynomial 40, [90, 87, 11], ⟨248, true, (4886/15625)⟩⟩]
def state7 : List Endpoint := [⟨248, true, (4886/15625)⟩, ⟨235, true, (351499/1000000)⟩, ⟨234, true, (300889/1000000)⟩, ⟨25, true, (190879/500000)⟩, ⟨237, true, (304627/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨146, false, (238563/500000)⟩, ⟨346, true, (114889/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [23, 79, 71], ⟨359, true, (163111/500000)⟩⟩, ⟨.polynomial 42, [84, 83, 14], ⟨137, true, (162703/500000)⟩⟩, ⟨.polynomial 43, [85, 82, 21], ⟨139, true, (364983/1000000)⟩⟩, ⟨.polynomial 44, [17, 74, 73], ⟨569, true, (57149/200000)⟩⟩, ⟨.polynomial 45, [33, 86, 8, 87, 26], ⟨236, true, (19029/200000)⟩⟩, ⟨.polynomial 46, [92, 36, 90, 89, 32], ⟨358, true, (34729/250000)⟩⟩, ⟨.polynomial 6, [90, 86, 5, 89, 60], ⟨356, true, (34377/250000)⟩⟩, ⟨.polynomial 47, [108, 83, 46, 92, 33], ⟨48, true, (9939/50000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (9939/50000)⟩, ⟨356, true, (34377/250000)⟩, ⟨358, true, (34729/250000)⟩, ⟨236, true, (19029/200000)⟩, ⟨569, true, (57149/200000)⟩, ⟨139, true, (364983/1000000)⟩, ⟨137, true, (162703/500000)⟩, ⟨359, true, (163111/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨48, true, (9939/50000)⟩, ⟨356, true, (34377/250000)⟩, ⟨358, true, (34729/250000)⟩, ⟨236, true, (19029/200000)⟩, ⟨569, true, (57149/200000)⟩, ⟨139, true, (364983/1000000)⟩, ⟨137, true, (162703/500000)⟩, ⟨359, true, (163111/500000)⟩, ⟨248, true, (4886/15625)⟩, ⟨235, true, (351499/1000000)⟩, ⟨234, true, (300889/1000000)⟩, ⟨25, true, (190879/500000)⟩, ⟨237, true, (304627/1000000)⟩, ⟨146, false, (238563/500000)⟩, ⟨346, true, (114889/1000000)⟩, ⟨17, true, (19339/200000)⟩, ⟨26, true, (2453/20000)⟩, ⟨347, true, (47461/250000)⟩, ⟨468, true, (7919/62500)⟩, ⟨56, true, (90249/250000)⟩, ⟨467, true, (120567/1000000)⟩, ⟨456, true, (139411/1000000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (294243/1000000)⟩, ⟨259, true, (56391/200000)⟩, ⟨45, true, (144729/500000)⟩, ⟨149, true, (29109/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨135, false, (437791/500000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨239, false, (29863/40000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨34, false, (208771133831/250000000000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 24, 26, 28, 33, 34, 35, 37, 42, 47, 54, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 102, 104, 105, 106, 107, 108, 111, 112] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [10, 49, 65, 17, 24], ⟨247, true, (17923/100000)⟩⟩, ⟨.polynomial 49, [66, 22, 65, 54, 14], ⟨245, true, (52551/250000)⟩⟩, ⟨.polynomial 9, [73, 65, 71, 11, 47], ⟨357, true, (28183/200000)⟩⟩, ⟨.polynomial 50, [62, 54, 5, 56, 33], ⟨345, true, (15659/125000)⟩⟩, ⟨.polynomial 51, [6, 54, 11, 55, 27], ⟨589, true, (28273/200000)⟩⟩, ⟨.polynomial 52, [77, 64, 34, 30, 42], ⟨13, true, (23407/200000)⟩⟩, ⟨.polynomial 10, [78, 34, 74, 71, 41], ⟨14, true, (119621/1000000)⟩⟩, ⟨.polynomial 11, [1, 54, 75, 66, 39], ⟨15, true, (109313/1000000)⟩⟩]
def state9 : List Endpoint := [⟨15, true, (109313/1000000)⟩, ⟨14, true, (119621/1000000)⟩, ⟨13, true, (23407/200000)⟩, ⟨589, true, (28273/200000)⟩, ⟨345, true, (15659/125000)⟩, ⟨357, true, (28183/200000)⟩, ⟨245, true, (52551/250000)⟩, ⟨247, true, (17923/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [69, 55, 13, 61, 42], ⟨149, true, (172943/1000000)⟩⟩, ⟨.polynomial 53, [34, 28, 67, 20, 12, 1, 51], ⟨126, true, (173741/1000000)⟩⟩, ⟨.polynomial 54, [35, 79, 16, 21, 22, 2, 52], ⟨127, true, (211163/1000000)⟩⟩, ⟨.polynomial 14, [69, 10, 68, 76, 17, 75, 51], ⟨167, true, (37067/250000)⟩⟩, ⟨.polynomial 55, [8, 1, 65, 24, 73, 75, 46], ⟨247, true, (183923/1000000)⟩⟩, ⟨.polynomial 56, [11, 71, 34, 38, 77, 72, 37], ⟨256, true, (6941/40000)⟩⟩, ⟨.polynomial 57, [78, 20, 34, 39, 1, 72, 38], ⟨267, true, (1149/10000)⟩⟩, ⟨.polynomial 58, [1, 20, 19, 40, 41, 73, 49], ⟨269, true, (99153/500000)⟩⟩]
def state10 : List Endpoint := [⟨269, true, (99153/500000)⟩, ⟨267, true, (1149/10000)⟩, ⟨256, true, (6941/40000)⟩, ⟨247, true, (183923/1000000)⟩, ⟨167, true, (37067/250000)⟩, ⟨127, true, (211163/1000000)⟩, ⟨126, true, (173741/1000000)⟩, ⟨149, true, (172943/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [27, 65, 79, 9, 85, 81, 47], ⟨27, true, (103089/500000)⟩⟩, ⟨.polynomial 59, [88, 66, 9, 34, 11, 69, 51], ⟨47, true, (21969/200000)⟩⟩, ⟨.polynomial 60, [69, 24, 20, 67, 78, 66, 41], ⟨178, true, (84691/500000)⟩⟩, ⟨.polynomial 61, [15, 86, 46, 75, 90, 37, 62], ⟨568, true, (37871/250000)⟩⟩, ⟨.polynomial 62, [79, 87, 12, 76, 14, 0, 62], ⟨168, true, (26393/250000)⟩⟩, ⟨.polynomial 63, [17, 0, 74, 77, 80, 39, 45], ⟨568, true, (176289/1000000)⟩⟩, ⟨.polynomial 23, [5, 91, 85], ⟨25, true, (196089/500000)⟩⟩, ⟨.polynomial 24, [5, 92, 75], ⟨45, true, (59169/200000)⟩⟩]
def state11 : List Endpoint := [⟨45, true, (59169/200000)⟩, ⟨25, true, (196089/500000)⟩, ⟨568, true, (176289/1000000)⟩, ⟨168, true, (26393/250000)⟩, ⟨568, true, (37871/250000)⟩, ⟨178, true, (84691/500000)⟩, ⟨47, true, (21969/200000)⟩, ⟨27, true, (103089/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [27, 88, 38], ⟨234, true, (151517/500000)⟩⟩, ⟨.polynomial 27, [28, 11, 26], ⟨235, true, (203089/500000)⟩⟩, ⟨.polynomial 28, [89, 15, 74], ⟨125, true, (397163/1000000)⟩⟩, ⟨.polynomial 64, [13, 89, 5], ⟨258, true, (221407/500000)⟩⟩, ⟨.polynomial 30, [25, 82, 74], ⟨359, true, (65383/200000)⟩⟩, ⟨.polynomial 31, [87, 86, 17], ⟨137, true, (83567/250000)⟩⟩, ⟨.polynomial 32, [88, 86, 9], ⟨138, true, (72893/250000)⟩⟩, ⟨.polynomial 34, [6], ⟨123, true, (151517/500000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (151517/500000)⟩, ⟨138, true, (72893/250000)⟩, ⟨137, true, (83567/250000)⟩, ⟨359, true, (65383/200000)⟩, ⟨258, true, (221407/500000)⟩, ⟨125, true, (397163/1000000)⟩, ⟨235, true, (203089/500000)⟩, ⟨234, true, (151517/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [28], ⟨135, false, (109341/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [78, 96, 102, 16, 104, 7], ⟨357, true, (37071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [79, 97, 103, 17, 28, 2, 1], ⟨137, false, (291157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 98, 104, 18, 35, 43, 86], ⟨478, true, (136869/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [80, 98, 103, 52, 12, 34, 87], ⟨456, true, (36403/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 38, 56, 107, 105, 42, 84], ⟨169, true, (12821/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [79, 94, 105, 108, 53, 8, 19], ⟨167, true, (7533/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [79, 53, 103, 42, 16, 110, 15], ⟨56, true, (369721/1000000)⟩⟩]
def state13 : List Endpoint := [⟨56, true, (369721/1000000)⟩, ⟨167, true, (7533/50000)⟩, ⟨169, true, (12821/62500)⟩, ⟨456, true, (36403/250000)⟩, ⟨478, true, (136869/1000000)⟩, ⟨137, false, (291157/500000)⟩, ⟨357, true, (37071/250000)⟩, ⟨135, false, (109341/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨56, true, (369721/1000000)⟩, ⟨167, true, (7533/50000)⟩, ⟨169, true, (12821/62500)⟩, ⟨456, true, (36403/250000)⟩, ⟨478, true, (136869/1000000)⟩, ⟨137, false, (291157/500000)⟩, ⟨357, true, (37071/250000)⟩, ⟨135, false, (109341/125000)⟩, ⟨123, true, (151517/500000)⟩, ⟨138, true, (72893/250000)⟩, ⟨137, true, (83567/250000)⟩, ⟨359, true, (65383/200000)⟩, ⟨258, true, (221407/500000)⟩, ⟨125, true, (397163/1000000)⟩, ⟨235, true, (203089/500000)⟩, ⟨234, true, (151517/500000)⟩, ⟨25, true, (196089/500000)⟩, ⟨269, true, (99153/500000)⟩, ⟨267, true, (1149/10000)⟩, ⟨256, true, (6941/40000)⟩, ⟨127, true, (211163/1000000)⟩, ⟨126, true, (173741/1000000)⟩, ⟨149, true, (172943/1000000)⟩, ⟨15, true, (109313/1000000)⟩, ⟨13, true, (23407/200000)⟩, ⟨589, true, (28273/200000)⟩, ⟨345, true, (15659/125000)⟩, ⟨356, true, (34377/250000)⟩, ⟨358, true, (34729/250000)⟩, ⟨236, true, (19029/200000)⟩, ⟨248, true, (4886/15625)⟩, ⟨237, true, (304627/1000000)⟩, ⟨346, true, (114889/1000000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨239, false, (29863/40000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 24, 25, 26, 29, 30, 31, 32, 34, 35, 36, 41, 42, 43, 48, 52, 54, 62, 63, 64, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [45, 32, 67, 29, 13, 62, 56], ⟨156, true, (71827/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [34, 61, 19, 30, 31, 64, 5], ⟨468, true, (133793/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [45, 60, 19, 31, 14, 30, 27], ⟨568, true, (44271/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [45, 55, 23, 69, 18, 29, 67], ⟨347, true, (191499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 3, 65, 31, 80, 20, 79], ⟨26, true, (15601/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 57, 15, 11, 81, 21, 80], ⟨27, true, (207327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 56, 63, 12, 30, 29, 77], ⟨17, true, (49013/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [12, 8, 67, 68, 15, 38], ⟨236, true, (12131/125000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (12131/125000)⟩, ⟨17, true, (49013/500000)⟩, ⟨27, true, (207327/1000000)⟩, ⟨26, true, (15601/125000)⟩, ⟨347, true, (191499/1000000)⟩, ⟨568, true, (44271/250000)⟩, ⟨468, true, (133793/1000000)⟩, ⟨156, true, (71827/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 9, 68, 69, 72, 4], ⟨346, true, (57877/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 10, 69, 70, 44, 62], ⟨146, false, (475849/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 12, 68, 71, 72, 21], ⟨356, true, (137601/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 63, 64, 66, 26, 25, 19], ⟨237, true, (323587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [49, 64, 65, 67, 79, 31, 33], ⟨267, true, (25027/200000)⟩⟩, ⟨.polynomial 65, [43, 61], ⟨48, true, (108529/500000)⟩⟩, ⟨.polynomial 0, [8, 86, 80], ⟨25, true, (393327/1000000)⟩⟩, ⟨.polynomial 39, [7, 34, 4], ⟨235, true, (204087/500000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (204087/500000)⟩, ⟨25, true, (393327/1000000)⟩, ⟨48, true, (108529/500000)⟩, ⟨267, true, (25027/200000)⟩, ⟨237, true, (323587/1000000)⟩, ⟨356, true, (137601/1000000)⟩, ⟨146, false, (475849/1000000)⟩, ⟨346, true, (57877/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [83, 81, 14], ⟨248, true, (319793/1000000)⟩⟩, ⟨.polynomial 41, [23, 74, 67], ⟨359, true, (83571/250000)⟩⟩, ⟨.polynomial 42, [79, 78, 19], ⟨137, true, (16833/50000)⟩⟩, ⟨.polynomial 43, [80, 77, 21], ⟨139, true, (12223/31250)⟩⟩, ⟨.polynomial 45, [28, 80, 8, 81, 25], ⟨236, true, (25019/250000)⟩⟩, ⟨.polynomial 46, [47, 30, 84, 83, 56], ⟨358, true, (140177/1000000)⟩⟩, ⟨.polynomial 6, [84, 80, 4, 83, 60], ⟨356, true, (69297/500000)⟩⟩, ⟨.polynomial 49, [91, 26, 90, 79, 13], ⟨245, true, (108859/500000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (108859/500000)⟩, ⟨356, true, (69297/500000)⟩, ⟨358, true, (140177/1000000)⟩, ⟨236, true, (25019/250000)⟩, ⟨139, true, (12223/31250)⟩, ⟨137, true, (16833/50000)⟩, ⟨359, true, (83571/250000)⟩, ⟨248, true, (319793/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨245, true, (108859/500000)⟩, ⟨356, true, (69297/500000)⟩, ⟨358, true, (140177/1000000)⟩, ⟨236, true, (25019/250000)⟩, ⟨139, true, (12223/31250)⟩, ⟨137, true, (16833/50000)⟩, ⟨248, true, (319793/1000000)⟩, ⟨235, true, (204087/500000)⟩, ⟨25, true, (393327/1000000)⟩, ⟨48, true, (108529/500000)⟩, ⟨267, true, (25027/200000)⟩, ⟨237, true, (323587/1000000)⟩, ⟨346, true, (57877/500000)⟩, ⟨17, true, (49013/500000)⟩, ⟨26, true, (15601/125000)⟩, ⟨347, true, (191499/1000000)⟩, ⟨568, true, (44271/250000)⟩, ⟨468, true, (133793/1000000)⟩, ⟨56, true, (369721/1000000)⟩, ⟨456, true, (36403/250000)⟩, ⟨135, false, (109341/125000)⟩, ⟨123, true, (151517/500000)⟩, ⟨149, true, (172943/1000000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 17, 19, 20, 21, 22, 24, 27, 31, 32, 46, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [63, 55, 61, 7, 38], ⟨357, true, (148553/1000000)⟩⟩, ⟨.polynomial 50, [52, 44, 3, 46, 27], ⟨345, true, (62849/500000)⟩⟩, ⟨.polynomial 66, [66, 6, 62, 23, 32], ⟨13, true, (61161/500000)⟩⟩, ⟨.polynomial 10, [67, 25, 63, 60, 33], ⟨14, true, (124449/1000000)⟩⟩, ⟨.polynomial 11, [1, 44, 64, 55, 32], ⟨15, true, (55013/500000)⟩⟩, ⟨.polynomial 13, [58, 45, 9, 50, 25], ⟨149, true, (90727/500000)⟩⟩, ⟨.polynomial 53, [27, 24, 56, 14, 9, 1, 42], ⟨126, true, (182311/1000000)⟩⟩, ⟨.polynomial 54, [28, 68, 12, 15, 18, 2, 43], ⟨127, true, (112041/500000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (112041/500000)⟩, ⟨126, true, (182311/1000000)⟩, ⟨149, true, (90727/500000)⟩, ⟨15, true, (55013/500000)⟩, ⟨14, true, (124449/1000000)⟩, ⟨13, true, (61161/500000)⟩, ⟨345, true, (62849/500000)⟩, ⟨357, true, (148553/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [8, 58, 27, 29, 64, 59, 33], ⟨256, true, (447/2500)⟩⟩, ⟨.polynomial 20, [17, 51, 64, 5, 70, 66, 36], ⟨27, true, (41889/200000)⟩⟩, ⟨.polynomial 59, [73, 52, 5, 25, 7, 54, 30], ⟨47, true, (110877/1000000)⟩⟩, ⟨.polynomial 60, [54, 16, 13, 53, 63, 52, 35], ⟨178, true, (34637/200000)⟩⟩, ⟨.polynomial 62, [63, 71, 7, 60, 9, 28, 48], ⟨168, true, (55069/500000)⟩⟩, ⟨.polynomial 63, [11, 0, 58, 61, 64, 30, 38], ⟨568, true, (183971/1000000)⟩⟩, ⟨.polynomial 23, [4, 75, 69], ⟨25, true, (79089/200000)⟩⟩, ⟨.polynomial 24, [4, 76, 59], ⟨45, true, (296877/1000000)⟩⟩]
def state18 : List Endpoint := [⟨45, true, (296877/1000000)⟩, ⟨25, true, (79089/200000)⟩, ⟨568, true, (183971/1000000)⟩, ⟨168, true, (55069/500000)⟩, ⟨178, true, (34637/200000)⟩, ⟨47, true, (110877/1000000)⟩, ⟨27, true, (41889/200000)⟩, ⟨256, true, (447/2500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [19, 72, 28], ⟨234, true, (30883/100000)⟩⟩, ⟨.polynomial 27, [20, 8, 18], ⟨235, true, (41747/100000)⟩⟩, ⟨.polynomial 28, [73, 10, 59], ⟨125, true, (205041/500000)⟩⟩, ⟨.polynomial 30, [18, 65, 58], ⟨359, true, (334553/1000000)⟩⟩, ⟨.polynomial 32, [70, 68, 7], ⟨138, true, (148069/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (30883/100000)⟩⟩, ⟨.polynomial 37, [20], ⟨135, false, (437151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 78, 84, 13, 86, 5], ⟨357, true, (74903/500000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (74903/500000)⟩, ⟨135, false, (437151/500000)⟩, ⟨123, true, (30883/100000)⟩, ⟨138, true, (148069/500000)⟩, ⟨359, true, (334553/1000000)⟩, ⟨125, true, (205041/500000)⟩, ⟨235, true, (41747/100000)⟩, ⟨234, true, (30883/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [62, 79, 85, 14, 21, 2, 1], ⟨137, false, (580509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [63, 80, 86, 15, 34, 31, 68], ⟨478, true, (2192/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 80, 85, 40, 10, 26, 69], ⟨456, true, (147017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 28, 45, 89, 87, 31, 67], ⟨169, true, (21889/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 76, 87, 90, 41, 33, 16], ⟨167, true, (30521/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [63, 41, 85, 32, 14, 92, 13], ⟨56, true, (371131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [64, 42, 86, 33, 11, 81, 75], ⟨156, true, (361589/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [54, 80, 41, 34, 37, 83, 5], ⟨468, true, (33953/250000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (33953/250000)⟩, ⟨156, true, (361589/1000000)⟩, ⟨56, true, (371131/1000000)⟩, ⟨167, true, (30521/200000)⟩, ⟨169, true, (21889/100000)⟩, ⟨456, true, (147017/1000000)⟩, ⟨478, true, (2192/15625)⟩, ⟨137, false, (580509/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 73, 24, 87, 15, 30, 85], ⟨347, true, (48121/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 83, 34, 98, 18, 97], ⟨26, true, (125171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 75, 39, 10, 99, 19, 98], ⟨27, true, (209459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 74, 81, 11, 32, 30, 95], ⟨17, true, (98773/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 85, 86, 14, 47], ⟨236, true, (20263/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 86, 87, 90, 4], ⟨346, true, (7267/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 87, 88, 63, 80], ⟨146, false, (475087/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [67, 11, 86, 89, 90, 19], ⟨356, true, (138631/1000000)⟩⟩]
def state21 : List Endpoint := [⟨356, true, (138631/1000000)⟩, ⟨146, false, (475087/1000000)⟩, ⟨346, true, (7267/62500)⟩, ⟨236, true, (20263/200000)⟩, ⟨17, true, (98773/1000000)⟩, ⟨27, true, (209459/1000000)⟩, ⟨26, true, (125171/1000000)⟩, ⟨347, true, (48121/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨356, true, (138631/1000000)⟩, ⟨146, false, (475087/1000000)⟩, ⟨346, true, (7267/62500)⟩, ⟨236, true, (20263/200000)⟩, ⟨17, true, (98773/1000000)⟩, ⟨27, true, (209459/1000000)⟩, ⟨26, true, (125171/1000000)⟩, ⟨347, true, (48121/250000)⟩, ⟨468, true, (33953/250000)⟩, ⟨56, true, (371131/1000000)⟩, ⟨167, true, (30521/200000)⟩, ⟨169, true, (21889/100000)⟩, ⟨456, true, (147017/1000000)⟩, ⟨137, false, (580509/1000000)⟩, ⟨357, true, (74903/500000)⟩, ⟨135, false, (437151/500000)⟩, ⟨123, true, (30883/100000)⟩, ⟨138, true, (148069/500000)⟩, ⟨235, true, (41747/100000)⟩, ⟨234, true, (30883/100000)⟩, ⟨568, true, (183971/1000000)⟩, ⟨256, true, (447/2500)⟩, ⟨126, true, (182311/1000000)⟩, ⟨149, true, (90727/500000)⟩, ⟨13, true, (61161/500000)⟩, ⟨345, true, (62849/500000)⟩, ⟨248, true, (319793/1000000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 26, 31, 33, 34, 37, 38, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [31, 45, 46, 48, 19, 18, 16], ⟨237, true, (165239/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [32, 46, 47, 49, 61, 22, 23], ⟨267, true, (63947/500000)⟩⟩, ⟨.polynomial 65, [28, 43], ⟨48, true, (221979/1000000)⟩⟩, ⟨.polynomial 0, [8, 68, 62], ⟨25, true, (395459/1000000)⟩⟩, ⟨.polynomial 39, [7, 25, 4], ⟨235, true, (209373/500000)⟩⟩, ⟨.polynomial 40, [65, 63, 13], ⟨248, true, (80453/250000)⟩⟩, ⟨.polynomial 41, [20, 56, 49], ⟨359, true, (167903/500000)⟩⟩, ⟨.polynomial 42, [61, 60, 17], ⟨137, true, (67721/200000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (67721/200000)⟩, ⟨359, true, (167903/500000)⟩, ⟨248, true, (80453/250000)⟩, ⟨235, true, (209373/500000)⟩, ⟨25, true, (395459/1000000)⟩, ⟨48, true, (221979/1000000)⟩, ⟨267, true, (63947/500000)⟩, ⟨237, true, (165239/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 43, [62, 59, 19], ⟨139, true, (40489/100000)⟩⟩, ⟨.polynomial 67, [75, 63, 33, 9, 24], ⟨36, true, (2913/31250)⟩⟩, ⟨.polynomial 45, [26, 63, 9, 64, 23], ⟨236, true, (102419/1000000)⟩⟩, ⟨.polynomial 46, [36, 28, 67, 66, 40], ⟨358, true, (28229/200000)⟩⟩, ⟨.polynomial 6, [67, 63, 5, 66, 44], ⟨356, true, (138799/1000000)⟩⟩, ⟨.polynomial 49, [74, 25, 73, 62, 14], ⟨245, true, (54911/250000)⟩⟩, ⟨.polynomial 9, [80, 73, 79, 9, 56], ⟨357, true, (74989/500000)⟩⟩, ⟨.polynomial 50, [70, 62, 3, 64, 45], ⟨345, true, (63013/500000)⟩⟩]
def state23 : List Endpoint := [⟨345, true, (63013/500000)⟩, ⟨357, true, (74989/500000)⟩, ⟨245, true, (54911/250000)⟩, ⟨356, true, (138799/1000000)⟩, ⟨358, true, (28229/200000)⟩, ⟨236, true, (102419/1000000)⟩, ⟨36, true, (2913/31250)⟩, ⟨139, true, (40489/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [83, 7, 80, 32, 50], ⟨13, true, (125767/1000000)⟩⟩, ⟨.polynomial 10, [84, 40, 81, 78, 51], ⟨14, true, (125949/1000000)⟩⟩, ⟨.polynomial 11, [1, 62, 82, 73, 50], ⟨15, true, (11049/100000)⟩⟩, ⟨.polynomial 13, [76, 63, 10, 68, 34], ⟨149, true, (185931/1000000)⟩⟩, ⟨.polynomial 53, [36, 29, 74, 16, 9, 1, 60], ⟨126, true, (185831/1000000)⟩⟩, ⟨.polynomial 54, [37, 86, 13, 17, 20, 2, 61], ⟨127, true, (227437/1000000)⟩⟩, ⟨.polynomial 56, [8, 76, 34, 38, 82, 77, 51], ⟨256, true, (180821/1000000)⟩⟩, ⟨.polynomial 20, [19, 69, 82, 5, 88, 84, 54], ⟨27, true, (210169/1000000)⟩⟩]
def state24 : List Endpoint := [⟨27, true, (210169/1000000)⟩, ⟨256, true, (180821/1000000)⟩, ⟨127, true, (227437/1000000)⟩, ⟨126, true, (185831/1000000)⟩, ⟨149, true, (185931/1000000)⟩, ⟨15, true, (11049/100000)⟩, ⟨14, true, (125949/1000000)⟩, ⟨13, true, (125767/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [90, 70, 5, 31, 7, 72, 39], ⟨47, true, (27881/250000)⟩⟩, ⟨.polynomial 60, [72, 17, 13, 71, 81, 70, 53], ⟨178, true, (174071/1000000)⟩⟩, ⟨.polynomial 62, [81, 89, 7, 78, 9, 46, 66], ⟨168, true, (55937/500000)⟩⟩, ⟨.polynomial 63, [11, 0, 76, 79, 82, 35, 56], ⟨568, true, (46567/250000)⟩⟩, ⟨.polynomial 23, [4, 93, 87], ⟨25, true, (396169/1000000)⟩⟩, ⟨.polynomial 24, [4, 94, 77], ⟨45, true, (74381/250000)⟩⟩, ⟨.polynomial 26, [19, 90, 32], ⟨234, true, (311691/1000000)⟩⟩, ⟨.polynomial 27, [20, 8, 18], ⟨235, true, (422039/1000000)⟩⟩]
def state25 : List Endpoint := [⟨235, true, (422039/1000000)⟩, ⟨234, true, (311691/1000000)⟩, ⟨45, true, (74381/250000)⟩, ⟨25, true, (396169/1000000)⟩, ⟨568, true, (46567/250000)⟩, ⟨168, true, (55937/500000)⟩, ⟨178, true, (174071/1000000)⟩, ⟨47, true, (27881/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [91, 10, 77], ⟨125, true, (413437/1000000)⟩⟩, ⟨.polynomial 30, [18, 83, 76], ⟨359, true, (167989/500000)⟩⟩, ⟨.polynomial 32, [88, 86, 7], ⟨138, true, (148937/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (311691/1000000)⟩⟩, ⟨.polynomial 37, [20], ⟨135, false, (436987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [79, 96, 102, 13, 103, 5], ⟨357, true, (75211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [80, 97, 103, 14, 21, 2, 1], ⟨137, false, (28971/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 98, 104, 15, 36, 33, 86], ⟨478, true, (17653/125000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (17653/125000)⟩, ⟨137, false, (28971/50000)⟩, ⟨357, true, (75211/500000)⟩, ⟨135, false, (436987/500000)⟩, ⟨123, true, (311691/1000000)⟩, ⟨138, true, (148937/500000)⟩, ⟨359, true, (167989/500000)⟩, ⟨125, true, (413437/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨478, true, (17653/125000)⟩, ⟨137, false, (28971/50000)⟩, ⟨357, true, (75211/500000)⟩, ⟨135, false, (436987/500000)⟩, ⟨123, true, (311691/1000000)⟩, ⟨138, true, (148937/500000)⟩, ⟨359, true, (167989/500000)⟩, ⟨125, true, (413437/1000000)⟩, ⟨235, true, (422039/1000000)⟩, ⟨234, true, (311691/1000000)⟩, ⟨45, true, (74381/250000)⟩, ⟨25, true, (396169/1000000)⟩, ⟨568, true, (46567/250000)⟩, ⟨178, true, (174071/1000000)⟩, ⟨256, true, (180821/1000000)⟩, ⟨127, true, (227437/1000000)⟩, ⟨126, true, (185831/1000000)⟩, ⟨149, true, (185931/1000000)⟩, ⟨15, true, (11049/100000)⟩, ⟨13, true, (125767/1000000)⟩, ⟨345, true, (63013/500000)⟩, ⟨245, true, (54911/250000)⟩, ⟨356, true, (138799/1000000)⟩, ⟨236, true, (102419/1000000)⟩, ⟨36, true, (2913/31250)⟩, ⟨139, true, (40489/100000)⟩, ⟨137, true, (67721/200000)⟩, ⟨248, true, (80453/250000)⟩, ⟨267, true, (63947/500000)⟩, ⟨237, true, (165239/500000)⟩, ⟨346, true, (7267/62500)⟩, ⟨17, true, (98773/1000000)⟩, ⟨26, true, (125171/1000000)⟩, ⟨56, true, (371131/1000000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 30, 31, 32, 34, 38, 39, 42, 44, 46, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [48, 65, 70, 32, 10, 21, 54], ⟨456, true, (1843/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 23, 34, 25, 72, 26, 52], ⟨169, true, (563/2500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [48, 61, 72, 26, 33, 28, 15], ⟨167, true, (30723/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 33, 70, 26, 14, 76, 13], ⟨56, true, (185889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 34, 71, 27, 11, 66, 60], ⟨156, true, (362293/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [39, 65, 33, 28, 32, 68, 5], ⟨468, true, (27293/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 58, 21, 72, 15, 26, 70], ⟨347, true, (96531/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 68, 29, 82, 18, 81], ⟨26, true, (6263/50000)⟩⟩]
def state27 : List Endpoint := [⟨26, true, (6263/50000)⟩, ⟨347, true, (96531/500000)⟩, ⟨468, true, (27293/200000)⟩, ⟨156, true, (362293/1000000)⟩, ⟨56, true, (185889/500000)⟩, ⟨167, true, (30723/200000)⟩, ⟨169, true, (563/2500)⟩, ⟨456, true, (1843/12500)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 60, 34, 10, 83, 19, 82], ⟨27, true, (210457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 59, 66, 11, 28, 27, 80], ⟨17, true, (4963/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 70, 71, 14, 39], ⟨236, true, (103071/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 71, 72, 75, 4], ⟨346, true, (14573/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 72, 73, 48, 65], ⟨146, false, (3797/8000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [52, 11, 71, 74, 75, 19], ⟨356, true, (138823/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 66, 67, 69, 23, 22, 18], ⟨237, true, (333679/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [53, 67, 68, 70, 82, 29, 31], ⟨267, true, (64499/500000)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (64499/500000)⟩, ⟨237, true, (333679/1000000)⟩, ⟨356, true, (138823/1000000)⟩, ⟨146, false, (3797/8000)⟩, ⟨346, true, (14573/125000)⟩, ⟨236, true, (103071/1000000)⟩, ⟨17, true, (4963/50000)⟩, ⟨27, true, (210457/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 65, [43, 64], ⟨48, true, (11169/50000)⟩⟩, ⟨.polynomial 0, [8, 89, 83], ⟨25, true, (396457/1000000)⟩⟩, ⟨.polynomial 39, [7, 32, 4], ⟨235, true, (84543/200000)⟩⟩, ⟨.polynomial 40, [86, 84, 13], ⟨248, true, (64493/200000)⟩⟩, ⟨.polynomial 41, [22, 77, 70], ⟨359, true, (168211/500000)⟩⟩, ⟨.polynomial 42, [82, 81, 18], ⟨137, true, (67923/200000)⟩⟩, ⟨.polynomial 43, [83, 80, 20], ⟨139, true, (257/625)⟩⟩, ⟨.polynomial 67, [96, 84, 42, 9, 26], ⟨36, true, (3753/40000)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (3753/40000)⟩, ⟨139, true, (257/625)⟩, ⟨137, true, (67923/200000)⟩, ⟨359, true, (168211/500000)⟩, ⟨248, true, (64493/200000)⟩, ⟨235, true, (84543/200000)⟩, ⟨25, true, (396457/1000000)⟩, ⟨48, true, (11169/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨36, true, (3753/40000)⟩, ⟨139, true, (257/625)⟩, ⟨137, true, (67923/200000)⟩, ⟨359, true, (168211/500000)⟩, ⟨248, true, (64493/200000)⟩, ⟨235, true, (84543/200000)⟩, ⟨25, true, (396457/1000000)⟩, ⟨48, true, (11169/50000)⟩, ⟨267, true, (64499/500000)⟩, ⟨237, true, (333679/1000000)⟩, ⟨146, false, (3797/8000)⟩, ⟨346, true, (14573/125000)⟩, ⟨17, true, (4963/50000)⟩, ⟨26, true, (6263/50000)⟩, ⟨347, true, (96531/500000)⟩, ⟨468, true, (27293/200000)⟩, ⟨56, true, (185889/500000)⟩, ⟨456, true, (1843/12500)⟩, ⟨137, false, (28971/50000)⟩, ⟨135, false, (436987/500000)⟩, ⟨123, true, (311691/1000000)⟩, ⟨138, true, (148937/500000)⟩, ⟨568, true, (46567/250000)⟩, ⟨149, true, (185931/1000000)⟩, ⟨345, true, (63013/500000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 20, 23, 25, 27, 28, 29, 36, 41, 44, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [20, 51, 9, 52, 18], ⟨236, true, (20717/200000)⟩⟩, ⟨.polynomial 46, [25, 22, 55, 54, 28], ⟨358, true, (141583/1000000)⟩⟩, ⟨.polynomial 6, [55, 51, 5, 54, 32], ⟨356, true, (69441/500000)⟩⟩, ⟨.polynomial 49, [62, 20, 61, 50, 13], ⟨245, true, (220333/1000000)⟩⟩, ⟨.polynomial 9, [68, 61, 67, 9, 44], ⟨357, true, (150513/1000000)⟩⟩, ⟨.polynomial 50, [58, 50, 3, 52, 33], ⟨345, true, (63087/500000)⟩⟩, ⟨.polynomial 66, [71, 7, 68, 26, 38], ⟨13, true, (127383/1000000)⟩⟩, ⟨.polynomial 10, [72, 30, 69, 66, 39], ⟨14, true, (126737/1000000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (126737/1000000)⟩, ⟨13, true, (127383/1000000)⟩, ⟨345, true, (63087/500000)⟩, ⟨357, true, (150513/1000000)⟩, ⟨245, true, (220333/1000000)⟩, ⟨356, true, (69441/500000)⟩, ⟨358, true, (141583/1000000)⟩, ⟨236, true, (20717/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [1, 50, 70, 61, 38], ⟨15, true, (27677/250000)⟩⟩, ⟨.polynomial 53, [29, 25, 61, 15, 8, 0, 47], ⟨126, true, (187553/1000000)⟩⟩, ⟨.polynomial 54, [30, 73, 12, 16, 19, 1, 48], ⟨127, true, (229071/1000000)⟩⟩, ⟨.polynomial 56, [7, 63, 28, 31, 69, 64, 38], ⟨256, true, (45419/250000)⟩⟩, ⟨.polynomial 20, [18, 56, 69, 4, 75, 71, 41], ⟨27, true, (8421/40000)⟩⟩, ⟨.polynomial 59, [77, 57, 4, 27, 6, 59, 32], ⟨47, true, (111859/1000000)⟩⟩, ⟨.polynomial 60, [59, 16, 12, 58, 68, 57, 40], ⟨178, true, (174511/1000000)⟩⟩, ⟨.polynomial 62, [68, 76, 6, 65, 8, 37, 53], ⟨168, true, (112571/1000000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (112571/1000000)⟩, ⟨178, true, (174511/1000000)⟩, ⟨47, true, (111859/1000000)⟩, ⟨27, true, (8421/40000)⟩, ⟨256, true, (45419/250000)⟩, ⟨127, true, (229071/1000000)⟩, ⟨126, true, (187553/1000000)⟩, ⟨15, true, (27677/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [10, 0, 63, 66, 69, 31, 43], ⟨568, true, (187041/1000000)⟩⟩, ⟨.polynomial 23, [4, 80, 74], ⟨25, true, (15861/40000)⟩⟩, ⟨.polynomial 24, [4, 81, 64], ⟨45, true, (297859/1000000)⟩⟩, ⟨.polynomial 26, [18, 77, 30], ⟨234, true, (313169/1000000)⟩⟩, ⟨.polynomial 27, [19, 8, 17], ⟨235, true, (424143/1000000)⟩⟩, ⟨.polynomial 28, [78, 10, 64], ⟨125, true, (415071/1000000)⟩⟩, ⟨.polynomial 30, [17, 70, 63], ⟨359, true, (336513/1000000)⟩⟩, ⟨.polynomial 32, [75, 73, 7], ⟨138, true, (298571/1000000)⟩⟩]
def state32 : List Endpoint := [⟨138, true, (298571/1000000)⟩, ⟨359, true, (336513/1000000)⟩, ⟨125, true, (415071/1000000)⟩, ⟨235, true, (424143/1000000)⟩, ⟨234, true, (313169/1000000)⟩, ⟨45, true, (297859/1000000)⟩, ⟨25, true, (15861/40000)⟩, ⟨568, true, (187041/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 34, [4], ⟨123, true, (313169/1000000)⟩⟩, ⟨.polynomial 37, [19], ⟨135, false, (436913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 83, 89, 13, 90, 5], ⟨357, true, (75353/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [67, 84, 90, 14, 20, 2, 1], ⟨137, false, (115779/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 85, 91, 15, 35, 32, 73], ⟨478, true, (283/2000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 85, 90, 42, 10, 25, 74], ⟨456, true, (147609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 27, 46, 30, 92, 31, 72], ⟨169, true, (228109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 81, 92, 31, 43, 33, 16], ⟨167, true, (154271/1000000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (154271/1000000)⟩, ⟨169, true, (228109/1000000)⟩, ⟨456, true, (147609/1000000)⟩, ⟨478, true, (283/2000)⟩, ⟨137, false, (115779/200000)⟩, ⟨357, true, (75353/500000)⟩, ⟨135, false, (436913/500000)⟩, ⟨123, true, (313169/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 43, 90, 31, 14, 96, 13], ⟨56, true, (93029/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [69, 44, 91, 32, 11, 86, 80], ⟨156, true, (7253/20000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [59, 85, 42, 33, 38, 88, 5], ⟨468, true, (136707/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [69, 78, 24, 92, 15, 29, 90], ⟨347, true, (193343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 88, 33, 102, 18, 101], ⟨26, true, (125303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 80, 39, 10, 103, 19, 102], ⟨27, true, (42193/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [69, 79, 86, 11, 31, 29, 100], ⟨17, true, (3109/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 90, 91, 14, 48], ⟨236, true, (25979/250000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (25979/250000)⟩, ⟨17, true, (3109/31250)⟩, ⟨27, true, (42193/200000)⟩, ⟨26, true, (125303/1000000)⟩, ⟨347, true, (193343/1000000)⟩, ⟨468, true, (136707/1000000)⟩, ⟨156, true, (7253/20000)⟩, ⟨56, true, (93029/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨236, true, (25979/250000)⟩, ⟨17, true, (3109/31250)⟩, ⟨27, true, (42193/200000)⟩, ⟨26, true, (125303/1000000)⟩, ⟨347, true, (193343/1000000)⟩, ⟨468, true, (136707/1000000)⟩, ⟨56, true, (93029/250000)⟩, ⟨167, true, (154271/1000000)⟩, ⟨169, true, (228109/1000000)⟩, ⟨456, true, (147609/1000000)⟩, ⟨137, false, (115779/200000)⟩, ⟨357, true, (75353/500000)⟩, ⟨135, false, (436913/500000)⟩, ⟨123, true, (313169/1000000)⟩, ⟨138, true, (298571/1000000)⟩, ⟨359, true, (336513/1000000)⟩, ⟨235, true, (424143/1000000)⟩, ⟨234, true, (313169/1000000)⟩, ⟨568, true, (187041/1000000)⟩, ⟨256, true, (45419/250000)⟩, ⟨126, true, (187553/1000000)⟩, ⟨13, true, (127383/1000000)⟩, ⟨345, true, (63087/500000)⟩, ⟨248, true, (64493/200000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 23, 28, 30, 33, 34, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 7, 50, 51, 54, 4], ⟨346, true, (58367/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [11, 8, 51, 52, 27, 44], ⟨146, false, (474401/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [31, 10, 50, 53, 54, 17], ⟨356, true, (27779/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [31, 45, 46, 48, 20, 19, 16], ⟨237, true, (167641/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [32, 46, 47, 49, 61, 23, 24], ⟨267, true, (129511/1000000)⟩⟩, ⟨.polynomial 65, [28, 43], ⟨48, true, (111917/500000)⟩⟩, ⟨.polynomial 0, [8, 68, 62], ⟨25, true, (79393/200000)⟩⟩, ⟨.polynomial 39, [7, 26, 4], ⟨235, true, (424487/1000000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (424487/1000000)⟩, ⟨25, true, (79393/200000)⟩, ⟨48, true, (111917/500000)⟩, ⟨267, true, (129511/1000000)⟩, ⟨237, true, (167641/500000)⟩, ⟨356, true, (27779/200000)⟩, ⟨146, false, (474401/1000000)⟩, ⟨346, true, (58367/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [65, 63, 13], ⟨248, true, (322707/1000000)⟩⟩, ⟨.polynomial 41, [20, 56, 49], ⟨359, true, (168353/500000)⟩⟩, ⟨.polynomial 42, [61, 60, 17], ⟨137, true, (340271/1000000)⟩⟩, ⟨.polynomial 43, [62, 59, 19], ⟨139, true, (414109/1000000)⟩⟩, ⟨.polynomial 67, [75, 63, 33, 9, 24], ⟨36, true, (23527/250000)⟩⟩, ⟨.polynomial 45, [26, 63, 9, 64, 23], ⟨236, true, (52087/500000)⟩⟩, ⟨.polynomial 46, [36, 28, 67, 66, 40], ⟨358, true, (70883/500000)⟩⟩, ⟨.polynomial 6, [67, 63, 5, 66, 44], ⟨356, true, (138921/1000000)⟩⟩]
def state36 : List Endpoint := [⟨356, true, (138921/1000000)⟩, ⟨358, true, (70883/500000)⟩, ⟨236, true, (52087/500000)⟩, ⟨36, true, (23527/250000)⟩, ⟨139, true, (414109/1000000)⟩, ⟨137, true, (340271/1000000)⟩, ⟨359, true, (168353/500000)⟩, ⟨248, true, (322707/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [74, 25, 73, 62, 14], ⟨245, true, (220627/1000000)⟩⟩, ⟨.polynomial 9, [80, 73, 79, 9, 56], ⟨357, true, (4711/31250)⟩⟩, ⟨.polynomial 50, [70, 62, 3, 64, 45], ⟨345, true, (31559/250000)⟩⟩, ⟨.polynomial 66, [83, 7, 80, 32, 50], ⟨13, true, (32039/250000)⟩⟩, ⟨.polynomial 11, [0, 61, 81, 72, 49], ⟨15, true, (27703/250000)⟩⟩, ⟨.polynomial 53, [34, 27, 72, 14, 7, 0, 58], ⟨126, true, (94221/500000)⟩⟩, ⟨.polynomial 54, [35, 84, 11, 15, 18, 1, 59], ⟨127, true, (45993/200000)⟩⟩, ⟨.polynomial 56, [6, 74, 32, 36, 80, 75, 49], ⟨256, true, (182089/1000000)⟩⟩]
def state37 : List Endpoint := [⟨256, true, (182089/1000000)⟩, ⟨127, true, (45993/200000)⟩, ⟨126, true, (94221/500000)⟩, ⟨15, true, (27703/250000)⟩, ⟨13, true, (32039/250000)⟩, ⟨345, true, (31559/250000)⟩, ⟨357, true, (4711/31250)⟩, ⟨245, true, (220627/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [87, 67, 3, 28, 4, 69, 36], ⟨47, true, (112019/1000000)⟩⟩, ⟨.polynomial 60, [69, 14, 10, 68, 78, 67, 50], ⟨178, true, (87383/500000)⟩⟩, ⟨.polynomial 62, [78, 86, 5, 75, 6, 44, 63], ⟨168, true, (112859/1000000)⟩⟩, ⟨.polynomial 63, [8, 0, 73, 76, 79, 32, 53], ⟨568, true, (93667/500000)⟩⟩, ⟨.polynomial 24, [3, 90, 73], ⟨45, true, (298019/1000000)⟩⟩, ⟨.polynomial 26, [15, 86, 28], ⟨234, true, (78477/250000)⟩⟩, ⟨.polynomial 27, [16, 6, 14], ⟨235, true, (13287/31250)⟩⟩, ⟨.polynomial 28, [87, 8, 73], ⟨125, true, (83193/200000)⟩⟩]
def state38 : List Endpoint := [⟨125, true, (83193/200000)⟩, ⟨235, true, (13287/31250)⟩, ⟨234, true, (78477/250000)⟩, ⟨45, true, (298019/1000000)⟩, ⟨568, true, (93667/500000)⟩, ⟨168, true, (112859/1000000)⟩, ⟨178, true, (87383/500000)⟩, ⟨47, true, (112019/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [14, 79, 72], ⟨359, true, (21047/62500)⟩⟩, ⟨.polynomial 32, [84, 82, 6], ⟨138, true, (298859/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (78477/250000)⟩⟩, ⟨.polynomial 37, [16], ⟨135, false, (218441/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 92, 98, 38, 99, 5], ⟨357, true, (75423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [76, 93, 99, 39, 17, 2, 1], ⟨137, false, (289323/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [77, 94, 100, 40, 32, 29, 82], ⟨478, true, (70797/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 94, 99, 42, 10, 22, 83], ⟨456, true, (147683/1000000)⟩⟩]
def state39 : List Endpoint := [⟨456, true, (147683/1000000)⟩, ⟨478, true, (70797/500000)⟩, ⟨137, false, (289323/500000)⟩, ⟨357, true, (75423/500000)⟩, ⟨135, false, (218441/250000)⟩, ⟨123, true, (78477/250000)⟩, ⟨138, true, (298859/1000000)⟩, ⟨359, true, (21047/62500)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨456, true, (147683/1000000)⟩, ⟨478, true, (70797/500000)⟩, ⟨137, false, (289323/500000)⟩, ⟨357, true, (75423/500000)⟩, ⟨135, false, (218441/250000)⟩, ⟨123, true, (78477/250000)⟩, ⟨138, true, (298859/1000000)⟩, ⟨359, true, (21047/62500)⟩, ⟨125, true, (83193/200000)⟩, ⟨235, true, (13287/31250)⟩, ⟨234, true, (78477/250000)⟩, ⟨45, true, (298019/1000000)⟩, ⟨568, true, (93667/500000)⟩, ⟨178, true, (87383/500000)⟩, ⟨256, true, (182089/1000000)⟩, ⟨127, true, (45993/200000)⟩, ⟨126, true, (94221/500000)⟩, ⟨15, true, (27703/250000)⟩, ⟨13, true, (32039/250000)⟩, ⟨345, true, (31559/250000)⟩, ⟨356, true, (138921/1000000)⟩, ⟨236, true, (52087/500000)⟩, ⟨36, true, (23527/250000)⟩, ⟨139, true, (414109/1000000)⟩, ⟨137, true, (340271/1000000)⟩, ⟨248, true, (322707/1000000)⟩, ⟨25, true, (79393/200000)⟩, ⟨267, true, (129511/1000000)⟩, ⟨237, true, (167641/500000)⟩, ⟨346, true, (58367/500000)⟩, ⟨17, true, (3109/31250)⟩, ⟨56, true, (93029/250000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 31, 33, 35, 36, 39, 41, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 20, 31, 22, 69, 23, 49], ⟨169, true, (57367/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 58, 69, 23, 31, 25, 14], ⟨167, true, (77309/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 31, 67, 23, 28, 73, 13], ⟨56, true, (186163/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 32, 68, 24, 11, 63, 57], ⟨156, true, (362841/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [36, 62, 31, 25, 29, 65, 5], ⟨468, true, (17101/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [46, 55, 20, 69, 15, 24, 67], ⟨347, true, (7739/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 65, 26, 79, 32, 78], ⟨26, true, (15669/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 57, 31, 10, 80, 33, 79], ⟨27, true, (211373/1000000)⟩⟩]
def state40 : List Endpoint := [⟨27, true, (211373/1000000)⟩, ⟨26, true, (15669/125000)⟩, ⟨347, true, (7739/40000)⟩, ⟨468, true, (17101/125000)⟩, ⟨156, true, (362841/1000000)⟩, ⟨56, true, (186163/500000)⟩, ⟨167, true, (77309/500000)⟩, ⟨169, true, (57367/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 56, 63, 11, 26, 25, 77], ⟨17, true, (49799/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 67, 68, 14, 37], ⟨236, true, (104337/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 68, 69, 72, 4], ⟨346, true, (58403/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 69, 70, 45, 62], ⟨146, false, (94859/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [49, 11, 68, 71, 72, 19], ⟨356, true, (138927/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [49, 63, 64, 66, 23, 22, 18], ⟨237, true, (336081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [50, 64, 65, 67, 79, 28, 30], ⟨267, true, (129771/1000000)⟩⟩, ⟨.polynomial 65, [40, 61], ⟨48, true, (112001/500000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (112001/500000)⟩, ⟨267, true, (129771/1000000)⟩, ⟨237, true, (336081/1000000)⟩, ⟨356, true, (138927/1000000)⟩, ⟨146, false, (94859/200000)⟩, ⟨346, true, (58403/500000)⟩, ⟨236, true, (104337/1000000)⟩, ⟨17, true, (49799/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 0, [8, 86, 80], ⟨25, true, (397373/1000000)⟩⟩, ⟨.polynomial 39, [7, 31, 4], ⟨235, true, (425353/1000000)⟩⟩, ⟨.polynomial 40, [83, 81, 13], ⟨248, true, (40351/125000)⟩⟩, ⟨.polynomial 41, [22, 74, 67], ⟨359, true, (168423/500000)⟩⟩, ⟨.polynomial 42, [79, 78, 18], ⟨137, true, (170309/500000)⟩⟩, ⟨.polynomial 43, [80, 77, 20], ⟨139, true, (103867/250000)⟩⟩, ⟨.polynomial 67, [93, 81, 40, 9, 26], ⟨36, true, (94243/1000000)⟩⟩, ⟨.polynomial 45, [28, 81, 9, 82, 25], ⟨236, true, (52233/500000)⟩⟩]
def state42 : List Endpoint := [⟨236, true, (52233/500000)⟩, ⟨36, true, (94243/1000000)⟩, ⟨139, true, (103867/250000)⟩, ⟨137, true, (170309/500000)⟩, ⟨359, true, (168423/500000)⟩, ⟨248, true, (40351/125000)⟩, ⟨235, true, (425353/1000000)⟩, ⟨25, true, (397373/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [43, 30, 85, 84, 58], ⟨358, true, (70921/500000)⟩⟩, ⟨.polynomial 6, [85, 81, 5, 84, 62], ⟨356, true, (6947/50000)⟩⟩, ⟨.polynomial 49, [92, 26, 91, 80, 14], ⟨245, true, (5519/25000)⟩⟩, ⟨.polynomial 9, [98, 91, 97, 9, 74], ⟨357, true, (150869/1000000)⟩⟩, ⟨.polynomial 50, [88, 80, 3, 82, 63], ⟨345, true, (63131/500000)⟩⟩, ⟨.polynomial 66, [101, 7, 98, 34, 68], ⟨13, true, (64263/500000)⟩⟩, ⟨.polynomial 11, [0, 79, 99, 90, 67], ⟨15, true, (55431/500000)⟩⟩, ⟨.polynomial 53, [36, 28, 90, 14, 7, 0, 76], ⟨126, true, (188917/1000000)⟩⟩]
def state43 : List Endpoint := [⟨126, true, (188917/1000000)⟩, ⟨15, true, (55431/500000)⟩, ⟨13, true, (64263/500000)⟩, ⟨345, true, (63131/500000)⟩, ⟨357, true, (150869/1000000)⟩, ⟨245, true, (5519/25000)⟩, ⟨356, true, (6947/50000)⟩, ⟨358, true, (70921/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨126, true, (188917/1000000)⟩, ⟨15, true, (55431/500000)⟩, ⟨13, true, (64263/500000)⟩, ⟨345, true, (63131/500000)⟩, ⟨357, true, (150869/1000000)⟩, ⟨245, true, (5519/25000)⟩, ⟨356, true, (6947/50000)⟩, ⟨358, true, (70921/500000)⟩, ⟨236, true, (52233/500000)⟩, ⟨36, true, (94243/1000000)⟩, ⟨139, true, (103867/250000)⟩, ⟨137, true, (170309/500000)⟩, ⟨248, true, (40351/125000)⟩, ⟨25, true, (397373/1000000)⟩, ⟨48, true, (112001/500000)⟩, ⟨267, true, (129771/1000000)⟩, ⟨237, true, (336081/1000000)⟩, ⟨346, true, (58403/500000)⟩, ⟨17, true, (49799/500000)⟩, ⟨27, true, (211373/1000000)⟩, ⟨26, true, (15669/125000)⟩, ⟨347, true, (7739/40000)⟩, ⟨468, true, (17101/125000)⟩, ⟨56, true, (186163/500000)⟩, ⟨456, true, (147683/1000000)⟩, ⟨135, false, (218441/250000)⟩, ⟨123, true, (78477/250000)⟩, ⟨568, true, (93667/500000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24, 25, 26, 27, 29, 32, 36, 37, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [26, 66, 11, 13, 16, 1, 41], ⟨127, true, (2881/12500)⟩⟩, ⟨.polynomial 56, [6, 56, 25, 27, 62, 57, 31], ⟨256, true, (18229/100000)⟩⟩, ⟨.polynomial 59, [69, 49, 3, 23, 4, 51, 27], ⟨47, true, (56047/500000)⟩⟩, ⟨.polynomial 60, [51, 14, 10, 50, 60, 49, 32], ⟨178, true, (87447/500000)⟩⟩, ⟨.polynomial 62, [60, 68, 5, 57, 6, 31, 45], ⟨168, true, (112987/1000000)⟩⟩, ⟨.polynomial 63, [8, 0, 55, 58, 61, 27, 35], ⟨568, true, (93729/500000)⟩⟩, ⟨.polynomial 24, [3, 72, 55], ⟨45, true, (149047/500000)⟩⟩, ⟨.polynomial 26, [15, 68, 24], ⟨234, true, (9821/31250)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (9821/31250)⟩, ⟨45, true, (149047/500000)⟩, ⟨568, true, (93729/500000)⟩, ⟨168, true, (112987/1000000)⟩, ⟨178, true, (87447/500000)⟩, ⟨47, true, (56047/500000)⟩, ⟨256, true, (18229/100000)⟩, ⟨127, true, (2881/12500)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 27, [16, 6, 14], ⟨235, true, (13303/31250)⟩⟩, ⟨.polynomial 28, [69, 8, 55], ⟨125, true, (2603/6250)⟩⟩, ⟨.polynomial 30, [14, 61, 54], ⟨359, true, (336869/1000000)⟩⟩, ⟨.polynomial 32, [66, 64, 6], ⟨138, true, (298987/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (9821/31250)⟩⟩, ⟨.polynomial 37, [16], ⟨135, false, (436869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [57, 74, 80, 33, 81, 5], ⟨357, true, (30183/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [58, 75, 81, 34, 17, 2, 1], ⟨137, false, (18079/31250)⟩⟩]
def state45 : List Endpoint := [⟨137, false, (18079/31250)⟩, ⟨357, true, (30183/200000)⟩, ⟨135, false, (436869/500000)⟩, ⟨123, true, (9821/31250)⟩, ⟨138, true, (298987/1000000)⟩, ⟨359, true, (336869/1000000)⟩, ⟨125, true, (2603/6250)⟩, ⟨235, true, (13303/31250)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 76, 82, 35, 30, 28, 64], ⟨478, true, (14163/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 76, 81, 37, 10, 22, 65], ⟨456, true, (147717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 24, 41, 27, 83, 28, 63], ⟨169, true, (230123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 72, 83, 28, 37, 30, 15], ⟨167, true, (154791/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 37, 81, 28, 33, 87, 13], ⟨56, true, (372461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 38, 82, 29, 11, 77, 71], ⟨156, true, (362949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [50, 76, 37, 30, 34, 79, 5], ⟨468, true, (136853/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 69, 22, 83, 15, 26, 81], ⟨347, true, (3024/15625)⟩⟩]
def state46 : List Endpoint := [⟨347, true, (3024/15625)⟩, ⟨468, true, (136853/1000000)⟩, ⟨156, true, (362949/1000000)⟩, ⟨56, true, (372461/1000000)⟩, ⟨167, true, (154791/1000000)⟩, ⟨169, true, (230123/1000000)⟩, ⟨456, true, (147717/1000000)⟩, ⟨478, true, (14163/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 79, 30, 93, 37, 92], ⟨26, true, (125397/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 71, 36, 10, 94, 38, 93], ⟨27, true, (26457/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 70, 77, 11, 28, 27, 91], ⟨17, true, (1993/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 81, 82, 14, 43], ⟨236, true, (52273/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 82, 83, 86, 4], ⟨346, true, (116839/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 83, 84, 59, 76], ⟨146, false, (94849/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 11, 82, 85, 86, 19], ⟨356, true, (138943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 77, 78, 80, 23, 22, 18], ⟨237, true, (13459/40000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (13459/40000)⟩, ⟨356, true, (138943/1000000)⟩, ⟨146, false, (94849/200000)⟩, ⟨346, true, (116839/1000000)⟩, ⟨236, true, (52273/500000)⟩, ⟨17, true, (1993/20000)⟩, ⟨27, true, (26457/125000)⟩, ⟨26, true, (125397/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨237, true, (13459/40000)⟩, ⟨356, true, (138943/1000000)⟩, ⟨146, false, (94849/200000)⟩, ⟨346, true, (116839/1000000)⟩, ⟨236, true, (52273/500000)⟩, ⟨17, true, (1993/20000)⟩, ⟨27, true, (26457/125000)⟩, ⟨26, true, (125397/1000000)⟩, ⟨347, true, (3024/15625)⟩, ⟨468, true, (136853/1000000)⟩, ⟨56, true, (372461/1000000)⟩, ⟨167, true, (154791/1000000)⟩, ⟨169, true, (230123/1000000)⟩, ⟨456, true, (147717/1000000)⟩, ⟨137, false, (18079/31250)⟩, ⟨357, true, (30183/200000)⟩, ⟨135, false, (436869/500000)⟩, ⟨123, true, (9821/31250)⟩, ⟨138, true, (298987/1000000)⟩, ⟨568, true, (93729/500000)⟩, ⟨256, true, (18229/100000)⟩, ⟨126, true, (188917/1000000)⟩, ⟨13, true, (64263/500000)⟩, ⟨345, true, (63131/500000)⟩, ⟨248, true, (40351/125000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 26, 30, 32, 34, 35, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [29, 43, 44, 46, 58, 20, 21], ⟨267, true, (25981/200000)⟩⟩, ⟨.polynomial 65, [25, 40], ⟨48, true, (28009/125000)⟩⟩, ⟨.polynomial 0, [8, 65, 59], ⟨25, true, (49707/125000)⟩⟩, ⟨.polynomial 39, [7, 23, 4], ⟨235, true, (425779/1000000)⟩⟩, ⟨.polynomial 40, [62, 60, 13], ⟨248, true, (322853/1000000)⟩⟩, ⟨.polynomial 41, [20, 53, 46], ⟨359, true, (67383/200000)⟩⟩, ⟨.polynomial 42, [58, 57, 17], ⟨137, true, (340791/1000000)⟩⟩, ⟨.polynomial 43, [59, 56, 19], ⟨139, true, (416123/1000000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (416123/1000000)⟩, ⟨137, true, (340791/1000000)⟩, ⟨359, true, (67383/200000)⟩, ⟨248, true, (322853/1000000)⟩, ⟨235, true, (425779/1000000)⟩, ⟨25, true, (49707/125000)⟩, ⟨48, true, (28009/125000)⟩, ⟨267, true, (25981/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [72, 60, 30, 9, 24], ⟨36, true, (94307/1000000)⟩⟩, ⟨.polynomial 45, [26, 60, 9, 61, 23], ⟨236, true, (104609/1000000)⟩⟩, ⟨.polynomial 46, [33, 28, 64, 63, 37], ⟨358, true, (35469/250000)⟩⟩, ⟨.polynomial 6, [64, 60, 5, 63, 41], ⟨356, true, (138949/1000000)⟩⟩, ⟨.polynomial 49, [71, 25, 70, 59, 14], ⟨245, true, (220821/1000000)⟩⟩, ⟨.polynomial 9, [77, 70, 76, 9, 53], ⟨357, true, (75463/500000)⟩⟩, ⟨.polynomial 50, [67, 59, 3, 61, 42], ⟨345, true, (126273/1000000)⟩⟩, ⟨.polynomial 66, [80, 7, 77, 32, 47], ⟨13, true, (64353/500000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (64353/500000)⟩, ⟨345, true, (126273/1000000)⟩, ⟨357, true, (75463/500000)⟩, ⟨245, true, (220821/1000000)⟩, ⟨356, true, (138949/1000000)⟩, ⟨358, true, (35469/250000)⟩, ⟨236, true, (104609/1000000)⟩, ⟨36, true, (94307/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 11, [0, 58, 78, 69, 46], ⟨15, true, (55443/500000)⟩⟩, ⟨.polynomial 53, [34, 27, 69, 14, 7, 0, 55], ⟨126, true, (47293/250000)⟩⟩, ⟨.polynomial 54, [35, 81, 11, 15, 18, 1, 56], ⟨127, true, (115383/500000)⟩⟩, ⟨.polynomial 56, [6, 71, 32, 36, 77, 72, 46], ⟨256, true, (182387/1000000)⟩⟩, ⟨.polynomial 59, [84, 64, 3, 28, 4, 66, 36], ⟨47, true, (112129/1000000)⟩⟩, ⟨.polynomial 60, [66, 14, 10, 65, 75, 64, 47], ⟨178, true, (174957/1000000)⟩⟩, ⟨.polynomial 62, [75, 83, 5, 72, 6, 41, 60], ⟨168, true, (56523/500000)⟩⟩, ⟨.polynomial 63, [8, 0, 70, 73, 76, 32, 50], ⟨568, true, (93757/500000)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (93757/500000)⟩, ⟨168, true, (56523/500000)⟩, ⟨178, true, (174957/1000000)⟩, ⟨47, true, (112129/1000000)⟩, ⟨256, true, (182387/1000000)⟩, ⟨127, true, (115383/500000)⟩, ⟨126, true, (47293/250000)⟩, ⟨15, true, (55443/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 24, [3, 87, 70], ⟨45, true, (298129/1000000)⟩⟩, ⟨.polynomial 26, [15, 83, 28], ⟨234, true, (19653/62500)⟩⟩, ⟨.polynomial 27, [16, 6, 14], ⟨235, true, (85189/200000)⟩⟩, ⟨.polynomial 28, [84, 8, 70], ⟨125, true, (208383/500000)⟩⟩, ⟨.polynomial 30, [14, 76, 69], ⟨359, true, (168463/500000)⟩⟩, ⟨.polynomial 32, [81, 79, 6], ⟨138, true, (149523/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (19653/62500)⟩⟩, ⟨.polynomial 37, [16], ⟨135, false, (873727/1000000)⟩⟩]
def state51 : List Endpoint := [⟨135, false, (873727/1000000)⟩, ⟨123, true, (19653/62500)⟩, ⟨138, true, (149523/500000)⟩, ⟨359, true, (168463/500000)⟩, ⟨125, true, (208383/500000)⟩, ⟨235, true, (85189/200000)⟩, ⟨234, true, (19653/62500)⟩, ⟨45, true, (298129/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 89, 95, 38, 96, 5], ⟨357, true, (150949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [73, 90, 96, 39, 17, 2, 1], ⟨137, false, (72309/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 91, 97, 40, 32, 29, 79], ⟨478, true, (70823/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 91, 96, 42, 10, 22, 80], ⟨456, true, (147733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 24, 46, 27, 98, 28, 78], ⟨169, true, (57613/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 87, 98, 28, 42, 30, 15], ⟨167, true, (1239/8000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 41, 96, 28, 35, 102, 13], ⟨56, true, (372541/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [75, 42, 97, 29, 11, 92, 86], ⟨156, true, (363007/1000000)⟩⟩]
def state52 : List Endpoint := [⟨156, true, (363007/1000000)⟩, ⟨56, true, (372541/1000000)⟩, ⟨167, true, (1239/8000)⟩, ⟨169, true, (57613/250000)⟩, ⟨456, true, (147733/1000000)⟩, ⟨478, true, (70823/500000)⟩, ⟨137, false, (72309/125000)⟩, ⟨357, true, (150949/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨156, true, (363007/1000000)⟩, ⟨56, true, (372541/1000000)⟩, ⟨167, true, (1239/8000)⟩, ⟨169, true, (57613/250000)⟩, ⟨456, true, (147733/1000000)⟩, ⟨478, true, (70823/500000)⟩, ⟨137, false, (72309/125000)⟩, ⟨357, true, (150949/1000000)⟩, ⟨135, false, (873727/1000000)⟩, ⟨123, true, (19653/62500)⟩, ⟨138, true, (149523/500000)⟩, ⟨359, true, (168463/500000)⟩, ⟨235, true, (85189/200000)⟩, ⟨234, true, (19653/62500)⟩, ⟨568, true, (93757/500000)⟩, ⟨256, true, (182387/1000000)⟩, ⟨127, true, (115383/500000)⟩, ⟨126, true, (47293/250000)⟩, ⟨15, true, (55443/500000)⟩, ⟨13, true, (64353/500000)⟩, ⟨345, true, (126273/1000000)⟩, ⟨356, true, (138949/1000000)⟩, ⟨236, true, (104609/1000000)⟩, ⟨137, true, (340791/1000000)⟩, ⟨248, true, (322853/1000000)⟩, ⟨25, true, (49707/125000)⟩, ⟨267, true, (25981/200000)⟩, ⟨237, true, (13459/40000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨258, false, (12819621637/15625000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 20, 21, 22, 23, 24, 25, 28, 30, 33, 35, 37, 39, 40, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [28, 54, 26, 22, 24, 57, 5], ⟨468, true, (68437/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [38, 47, 17, 61, 14, 21, 59], ⟨347, true, (48391/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 2, 57, 23, 71, 27, 70], ⟨26, true, (125427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 49, 26, 10, 72, 28, 71], ⟨27, true, (52957/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 48, 55, 11, 23, 22, 69], ⟨17, true, (3987/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 7, 59, 60, 14, 32], ⟨236, true, (104647/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 8, 60, 61, 64, 4], ⟨346, true, (23371/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 9, 61, 62, 37, 54], ⟨146, false, (474221/1000000)⟩⟩]
def state53 : List Endpoint := [⟨146, false, (474221/1000000)⟩, ⟨346, true, (23371/200000)⟩, ⟨236, true, (104647/1000000)⟩, ⟨17, true, (3987/40000)⟩, ⟨27, true, (52957/250000)⟩, ⟨26, true, (125427/1000000)⟩, ⟨347, true, (48391/250000)⟩, ⟨468, true, (68437/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [41, 11, 60, 63, 64, 19], ⟨356, true, (2779/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [41, 55, 56, 58, 22, 21, 18], ⟨237, true, (67333/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [42, 56, 57, 59, 71, 25, 27], ⟨267, true, (16247/125000)⟩⟩, ⟨.polynomial 65, [35, 53], ⟨48, true, (224103/1000000)⟩⟩, ⟨.polynomial 0, [8, 78, 72], ⟨25, true, (99457/250000)⟩⟩, ⟨.polynomial 39, [7, 28, 4], ⟨235, true, (6656/15625)⟩⟩, ⟨.polynomial 40, [75, 73, 13], ⟨248, true, (161437/500000)⟩⟩, ⟨.polynomial 41, [22, 66, 59], ⟨359, true, (336949/1000000)⟩⟩]
def state54 : List Endpoint := [⟨359, true, (336949/1000000)⟩, ⟨248, true, (161437/500000)⟩, ⟨235, true, (6656/15625)⟩, ⟨25, true, (99457/250000)⟩, ⟨48, true, (224103/1000000)⟩, ⟨267, true, (16247/125000)⟩, ⟨237, true, (67333/200000)⟩, ⟨356, true, (2779/20000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 42, [71, 70, 18], ⟨137, true, (2727/8000)⟩⟩, ⟨.polynomial 43, [72, 69, 20], ⟨139, true, (104113/250000)⟩⟩, ⟨.polynomial 67, [85, 73, 37, 9, 26], ⟨36, true, (47169/500000)⟩⟩, ⟨.polynomial 45, [28, 73, 9, 74, 25], ⟨236, true, (52339/500000)⟩⟩, ⟨.polynomial 46, [40, 30, 77, 76, 50], ⟨358, true, (141891/1000000)⟩⟩, ⟨.polynomial 6, [77, 73, 5, 76, 54], ⟨356, true, (138953/1000000)⟩⟩, ⟨.polynomial 49, [84, 26, 83, 72, 14], ⟨245, true, (4417/20000)⟩⟩, ⟨.polynomial 9, [90, 83, 89, 9, 66], ⟨357, true, (75477/500000)⟩⟩]
def state55 : List Endpoint := [⟨357, true, (75477/500000)⟩, ⟨245, true, (4417/20000)⟩, ⟨356, true, (138953/1000000)⟩, ⟨358, true, (141891/1000000)⟩, ⟨236, true, (52339/500000)⟩, ⟨36, true, (47169/500000)⟩, ⟨139, true, (104113/250000)⟩, ⟨137, true, (2727/8000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 50, [80, 72, 3, 74, 55], ⟨345, true, (63139/500000)⟩⟩, ⟨.polynomial 66, [93, 7, 90, 34, 60], ⟨13, true, (25759/200000)⟩⟩, ⟨.polynomial 11, [0, 71, 91, 82, 59], ⟨15, true, (55449/500000)⟩⟩, ⟨.polynomial 54, [36, 93, 10, 14, 17, 0, 68], ⟨127, true, (230919/1000000)⟩⟩, ⟨.polynomial 68, [5, 92, 76, 25, 13, 29, 64], ⟨46, true, (185857/1000000)⟩⟩, ⟨.polynomial 56, [6, 84, 33, 38, 90, 85, 59], ⟨256, true, (91217/500000)⟩⟩, ⟨.polynomial 59, [97, 77, 3, 28, 4, 79, 38], ⟨47, true, (56073/500000)⟩⟩, ⟨.polynomial 60, [79, 14, 10, 78, 88, 77, 60], ⟨178, true, (174987/1000000)⟩⟩]
def state56 : List Endpoint := [⟨178, true, (174987/1000000)⟩, ⟨47, true, (56073/500000)⟩, ⟨256, true, (91217/500000)⟩, ⟨46, true, (185857/1000000)⟩, ⟨127, true, (230919/1000000)⟩, ⟨15, true, (55449/500000)⟩, ⟨13, true, (25759/200000)⟩, ⟨345, true, (63139/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨178, true, (174987/1000000)⟩, ⟨47, true, (56073/500000)⟩, ⟨256, true, (91217/500000)⟩, ⟨46, true, (185857/1000000)⟩, ⟨127, true, (230919/1000000)⟩, ⟨15, true, (55449/500000)⟩, ⟨13, true, (25759/200000)⟩, ⟨345, true, (63139/500000)⟩, ⟨357, true, (75477/500000)⟩, ⟨245, true, (4417/20000)⟩, ⟨356, true, (138953/1000000)⟩, ⟨236, true, (52339/500000)⟩, ⟨36, true, (47169/500000)⟩, ⟨139, true, (104113/250000)⟩, ⟨137, true, (2727/8000)⟩, ⟨248, true, (161437/500000)⟩, ⟨25, true, (99457/250000)⟩, ⟨48, true, (224103/1000000)⟩, ⟨267, true, (16247/125000)⟩, ⟨237, true, (67333/200000)⟩, ⟨346, true, (23371/200000)⟩, ⟨17, true, (3987/40000)⟩, ⟨27, true, (52957/250000)⟩, ⟨26, true, (125427/1000000)⟩, ⟨56, true, (372541/1000000)⟩, ⟨568, true, (93757/500000)⟩, ⟨237, false, (301599/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (29863/40000)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨125, false, (164516840281/200000000000)⟩, ⟨235, false, (29863/40000)⟩, ⟨234, false, (13020596493/20000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨28, false, (141432041327/250000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 22, 25, 27, 28, 29, 33, 46, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 62, [53, 61, 5, 50, 6, 25, 38], ⟨168, true, (56537/500000)⟩⟩, ⟨.polynomial 24, [2, 64, 47], ⟨45, true, (149073/500000)⟩⟩, ⟨.polynomial 26, [13, 60, 22], ⟨234, true, (314533/1000000)⟩⟩, ⟨.polynomial 27, [14, 5, 13], ⟨235, true, (85213/200000)⟩⟩, ⟨.polynomial 28, [61, 8, 47], ⟨125, true, (416919/1000000)⟩⟩, ⟨.polynomial 30, [13, 53, 46], ⟨359, true, (168477/500000)⟩⟩, ⟨.polynomial 32, [58, 56, 5], ⟨138, true, (149537/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (314533/1000000)⟩⟩]
def state57 : List Endpoint := [⟨123, true, (314533/1000000)⟩, ⟨138, true, (149537/500000)⟩, ⟨359, true, (168477/500000)⟩, ⟨125, true, (416919/1000000)⟩, ⟨235, true, (85213/200000)⟩, ⟨234, true, (314533/1000000)⟩, ⟨45, true, (149073/500000)⟩, ⟨168, true, (56537/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 37, [15], ⟨135, false, (436861/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [49, 66, 72, 31, 73, 5], ⟨357, true, (30193/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [50, 67, 73, 32, 16, 2, 1], ⟨137, false, (115689/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 68, 74, 33, 28, 26, 56], ⟨478, true, (141653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [51, 68, 73, 35, 10, 21, 57], ⟨456, true, (147741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 23, 37, 25, 75, 26, 55], ⟨169, true, (230621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [51, 64, 75, 26, 35, 28, 14], ⟨167, true, (38729/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 35, 73, 26, 31, 79, 13], ⟨56, true, (186293/500000)⟩⟩]
def state58 : List Endpoint := [⟨56, true, (186293/500000)⟩, ⟨167, true, (38729/250000)⟩, ⟨169, true, (230621/1000000)⟩, ⟨456, true, (147741/1000000)⟩, ⟨478, true, (141653/1000000)⟩, ⟨137, false, (115689/200000)⟩, ⟨357, true, (30193/200000)⟩, ⟨135, false, (436861/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [52, 36, 74, 27, 11, 69, 63], ⟨156, true, (181519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [52, 27, 19, 28, 82, 23, 22], ⟨16, true, (1629/15625)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [44, 69, 36, 29, 33, 72, 6], ⟨468, true, (34221/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [53, 62, 23, 76, 16, 26, 74], ⟨347, true, (96789/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [11, 3, 72, 30, 86, 36, 85], ⟨26, true, (62723/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 4, 73, 31, 85, 27], ⟨36, true, (94353/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 65, 36, 12, 88, 38, 87], ⟨27, true, (8477/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 64, 71, 13, 29, 28, 85], ⟨17, true, (12461/125000)⟩⟩]
def state59 : List Endpoint := [⟨17, true, (12461/125000)⟩, ⟨27, true, (8477/40000)⟩, ⟨36, true, (94353/1000000)⟩, ⟨26, true, (62723/500000)⟩, ⟨347, true, (96789/500000)⟩, ⟨468, true, (34221/250000)⟩, ⟨16, true, (1629/15625)⟩, ⟨156, true, (181519/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨17, true, (12461/125000)⟩, ⟨27, true, (8477/40000)⟩, ⟨36, true, (94353/1000000)⟩, ⟨26, true, (62723/500000)⟩, ⟨347, true, (96789/500000)⟩, ⟨468, true, (34221/250000)⟩, ⟨16, true, (1629/15625)⟩, ⟨56, true, (186293/500000)⟩, ⟨167, true, (38729/250000)⟩, ⟨169, true, (230621/1000000)⟩, ⟨456, true, (147741/1000000)⟩, ⟨137, false, (115689/200000)⟩, ⟨357, true, (30193/200000)⟩, ⟨123, true, (314533/1000000)⟩, ⟨138, true, (149537/500000)⟩, ⟨359, true, (168477/500000)⟩, ⟨235, true, (85213/200000)⟩, ⟨234, true, (314533/1000000)⟩, ⟨256, true, (91217/500000)⟩, ⟨46, true, (185857/1000000)⟩, ⟨345, true, (63139/500000)⟩, ⟨237, true, (67333/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (329840057/400000000)⟩, ⟨145, false, (233353/500000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (21110628293/40000000000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (266647/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (266647/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 26, 27, 31, 43, 51, 52, 53, 54, 55, 57, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 8, 41, 42, 13, 21], ⟨236, true, (13087/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 9, 42, 43, 46, 5], ⟨346, true, (116863/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 10, 43, 44, 25, 36], ⟨146, false, (47421/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [29, 12, 42, 45, 46, 18], ⟨356, true, (69477/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 37, 38, 40, 23, 11, 10], ⟨67, true, (86993/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 38, 39, 41, 22, 21, 18], ⟨237, true, (336757/1000000)⟩⟩, ⟨.polynomial 69, [9, 57, 52], ⟨28, true, (155723/500000)⟩⟩, ⟨.polynomial 70, [9, 2, 48], ⟨37, true, (361339/1000000)⟩⟩]
def state60 : List Endpoint := [⟨37, true, (361339/1000000)⟩, ⟨28, true, (155723/500000)⟩, ⟨237, true, (336757/1000000)⟩, ⟨67, true, (86993/500000)⟩, ⟨356, true, (69477/500000)⟩, ⟨146, false, (47421/100000)⟩, ⟨346, true, (116863/1000000)⟩, ⟨236, true, (13087/125000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 39, [7, 26, 4], ⟨235, true, (106521/250000)⟩⟩, ⟨.polynomial 40, [57, 55, 14], ⟨248, true, (80721/250000)⟩⟩, ⟨.polynomial 41, [22, 48, 41], ⟨359, true, (67393/200000)⟩⟩, ⟨.polynomial 42, [53, 52, 19], ⟨137, true, (85229/250000)⟩⟩, ⟨.polynomial 43, [54, 51, 21], ⟨139, true, (416621/1000000)⟩⟩, ⟨.polynomial 45, [26, 54, 7, 55, 24], ⟨236, true, (104711/1000000)⟩⟩, ⟨.polynomial 46, [34, 28, 58, 57, 37], ⟨358, true, (70949/500000)⟩⟩, ⟨.polynomial 6, [58, 54, 4, 57, 41], ⟨356, true, (34739/250000)⟩⟩]
def state61 : List Endpoint := [⟨356, true, (34739/250000)⟩, ⟨358, true, (70949/500000)⟩, ⟨236, true, (104711/1000000)⟩, ⟨139, true, (416621/1000000)⟩, ⟨137, true, (85229/250000)⟩, ⟨359, true, (67393/200000)⟩, ⟨248, true, (80721/250000)⟩, ⟨235, true, (106521/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 49, [65, 26, 64, 53, 13], ⟨245, true, (3451/15625)⟩⟩, ⟨.polynomial 9, [71, 64, 70, 8, 47], ⟨357, true, (150967/1000000)⟩⟩, ⟨.polynomial 50, [61, 53, 3, 55, 42], ⟨345, true, (126281/1000000)⟩⟩, ⟨.polynomial 66, [74, 6, 71, 32, 46], ⟨13, true, (128839/1000000)⟩⟩, ⟨.polynomial 56, [3, 62, 30, 33, 68, 63, 43], ⟨256, true, (182457/1000000)⟩⟩, ⟨.polynomial 60, [56, 9, 6, 55, 65, 54, 43], ⟨178, true, (87501/500000)⟩⟩, ⟨.polynomial 26, [8, 70, 20], ⟨234, true, (157287/500000)⟩⟩, ⟨.polynomial 27, [9, 2, 7], ⟨235, true, (106531/250000)⟩⟩]
def state62 : List Endpoint := [⟨235, true, (106531/250000)⟩, ⟨234, true, (157287/500000)⟩, ⟨178, true, (87501/500000)⟩, ⟨256, true, (182457/1000000)⟩, ⟨13, true, (128839/1000000)⟩, ⟨345, true, (126281/1000000)⟩, ⟨357, true, (150967/1000000)⟩, ⟨245, true, (3451/15625)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨235, true, (106531/250000)⟩, ⟨234, true, (157287/500000)⟩, ⟨178, true, (87501/500000)⟩, ⟨13, true, (128839/1000000)⟩, ⟨345, true, (126281/1000000)⟩, ⟨357, true, (150967/1000000)⟩, ⟨139, true, (416621/1000000)⟩, ⟨137, true, (85229/250000)⟩, ⟨248, true, (80721/250000)⟩, ⟨37, true, (361339/1000000)⟩, ⟨28, true, (155723/500000)⟩, ⟨237, true, (336757/1000000)⟩, ⟨17, true, (12461/125000)⟩, ⟨27, true, (8477/40000)⟩, ⟨36, true, (94353/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨38, false, (133670033619/250000000000)⟩, ⟨35, false, (437791/500000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 4, 5, 6, 11, 12, 14, 16, 17, 18, 24, 25, 26, 46, 47, 52, 53, 54, 55, 56, 58, 62, 63, 64, 65, 66, 68, 71, 72, 74, 75, 76, 77, 78, 79] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 30, [5, 23, 20], ⟨359, true, (336967/1000000)⟩⟩, ⟨.polynomial 34, [2], ⟨123, true, (157287/500000)⟩⟩, ⟨.polynomial 37, [6], ⟨135, false, (873719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [22, 32, 37, 16, 38, 3], ⟨357, true, (150973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [23, 33, 38, 17, 7, 2, 1], ⟨137, false, (578431/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [23, 1, 39, 14, 38, 11, 26], ⟨179, true, (127373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [23, 31, 38, 20, 18, 13, 8], ⟨167, true, (19367/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 0, 33, 34, 5, 18], ⟨236, true, (1309/12500)⟩⟩]
def state63 : List Endpoint := [⟨236, true, (1309/12500)⟩, ⟨167, true, (19367/125000)⟩, ⟨179, true, (127373/1000000)⟩, ⟨137, false, (578431/1000000)⟩, ⟨357, true, (150973/1000000)⟩, ⟨135, false, (873719/1000000)⟩, ⟨123, true, (157287/500000)⟩, ⟨359, true, (336967/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-155723/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-106531/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-80721/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-336967/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-1309/12500),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-127373/1000000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-150973/1000000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (155723/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((155723/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (106531/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((106531/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (80721/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((80721/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (336967/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((336967/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨236, true, (1309/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((1309/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (127373/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((127373/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (150973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((150973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((78597/500000),(1797/3125)), ((129497/1000000),(449291/1000000)), ((555621/1000000),(54711/62500)), ((533643/1000000),(21773/25000)), ((2677/5000),(54711/62500)), ((533643/1000000),(437661/500000)), ((376603/1000000),(735109/1000000)), ((14039/100000),(113471/250000)), ((28373/100000),(362221/500000)), ((626551/1000000),(220/251)), ((725981/1000000),1), ((62339/500000),(100041/200000)), ((129497/1000000),(33653/62500)), ((362979/500000),1)]

def box0 : Box := [((9707/62500),(28757/50000)), ((16143/125000),(224729/500000)), ((138817/250000),(437791/500000)), ((266647/500000),(436011/500000)), ((106957/200000),(437791/500000)), ((266647/500000),(175087/200000)), ((187699/500000),(183889/250000)), ((139923/1000000),(454843/1000000)), ((282837/1000000),(362403/500000)), ((39123/62500),(220/251)), ((362729/500000),1), ((124591/1000000),(62657/125000)), ((16143/125000),(269407/500000)), ((362501/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(9707/62500)⟩, ⟨1,1,true,(16143/125000)⟩, ⟨2,12,true,(16143/125000)⟩, ⟨3,11,true,(124591/1000000)⟩, ⟨4,1,false,(224729/500000)⟩, ⟨4,2,true,(138817/250000)⟩, ⟨5,11,false,(62657/125000)⟩, ⟨6,10,true,(362729/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((9707/62500),(28757/50000)), ((16143/125000),(224729/500000)), ((138817/250000),(437791/500000)), ((266647/500000),(43567/50000)), ((53509/100000),(437791/500000)), ((266647/500000),(875409/1000000)), ((187699/500000),(183889/250000)), ((35073/250000),(454843/1000000)), ((282837/1000000),(724609/1000000)), ((313147/500000),(220/251)), ((362729/500000),1), ((124591/1000000),(62657/125000)), ((16143/125000),(107723/200000)), ((36277/50000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(53509/100000)⟩, ⟨8,3,false,(43567/50000)⟩, ⟨9,12,false,(107723/200000)⟩, ⟨10,5,false,(875409/1000000)⟩, ⟨11,7,true,(35073/250000)⟩, ⟨12,13,true,(36277/50000)⟩, ⟨13,8,false,(724609/1000000)⟩, ⟨14,9,true,(313147/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((9707/62500),(287541/500000)), ((16143/125000),(224729/500000)), ((138817/250000),(875461/1000000)), ((266647/500000),(43567/50000)), ((53509/100000),(875461/1000000)), ((266647/500000),(875389/1000000)), ((37609/100000),(735309/1000000)), ((35073/250000),(90881/200000)), ((283321/1000000),(724609/1000000)), ((313147/500000),(220/251)), ((362729/500000),1), ((124591/1000000),(62657/125000)), ((16143/125000),(107723/200000)), ((36277/50000),1)]
def cutGroup2 : List Cut := [⟨15,8,true,(283321/1000000)⟩, ⟨16,7,false,(90881/200000)⟩, ⟨17,6,true,(37609/100000)⟩, ⟨18,6,false,(735309/1000000)⟩, ⟨19,2,false,(875461/1000000)⟩, ⟨20,4,false,(875461/1000000)⟩, ⟨21,5,false,(875389/1000000)⟩, ⟨22,0,false,(287541/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((78243/500000),(287541/500000)), ((129363/1000000),(449337/1000000)), ((555487/1000000),(875461/1000000)), ((266701/500000),(43567/50000)), ((53509/100000),(875461/1000000)), ((266701/500000),(875389/1000000)), ((37609/100000),(735309/1000000)), ((35073/250000),(90881/200000)), ((283321/1000000),(724609/1000000)), ((313147/500000),(220/251)), ((362729/500000),1), ((15581/125000),(62657/125000)), ((129363/1000000),(107723/200000)), ((36277/50000),1)]
def cutGroup3 : List Cut := [⟨23,3,true,(266701/500000)⟩, ⟨24,5,true,(266701/500000)⟩, ⟨0,0,true,(78243/500000)⟩, ⟨1,1,true,(129363/1000000)⟩, ⟨2,12,true,(129363/1000000)⟩, ⟨3,11,true,(15581/125000)⟩, ⟨4,1,false,(449337/1000000)⟩, ⟨4,2,true,(555487/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((78243/500000),(287541/500000)), ((129363/1000000),(449337/1000000)), ((555487/1000000),(875451/1000000)), ((266701/500000),(871121/1000000)), ((267637/500000),(875461/1000000)), ((266701/500000),(109419/125000)), ((37609/100000),(735309/1000000)), ((70179/500000),(90881/200000)), ((283321/1000000),(724609/1000000)), ((313147/500000),(220/251)), ((45363/62500),1), ((15581/125000),(500481/1000000)), ((129363/1000000),(269247/500000)), ((36277/50000),1)]
def cutGroup4 : List Cut := [⟨5,11,false,(500481/1000000)⟩, ⟨6,2,false,(875451/1000000)⟩, ⟨6,10,true,(45363/62500)⟩, ⟨7,4,true,(267637/500000)⟩, ⟨8,3,false,(871121/1000000)⟩, ⟨9,12,false,(269247/500000)⟩, ⟨10,5,false,(109419/125000)⟩, ⟨11,7,true,(70179/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((78243/500000),(287541/500000)), ((129363/1000000),(449337/1000000)), ((555487/1000000),(875451/1000000)), ((266701/500000),(871121/1000000)), ((267637/500000),(875451/1000000)), ((266701/500000),(109419/125000)), ((188201/500000),(735157/1000000)), ((70179/500000),(227013/500000)), ((141757/500000),(724487/1000000)), ((313201/500000),(220/251)), ((45363/62500),1), ((15581/125000),(500481/1000000)), ((129363/1000000),(269247/500000)), ((725767/1000000),1)]
def cutGroup5 : List Cut := [⟨12,13,true,(725767/1000000)⟩, ⟨13,8,false,(724487/1000000)⟩, ⟨14,9,true,(313201/500000)⟩, ⟨15,8,true,(141757/500000)⟩, ⟨16,7,false,(227013/500000)⟩, ⟨17,6,true,(188201/500000)⟩, ⟨18,6,false,(735157/1000000)⟩, ⟨25,4,false,(875451/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((78597/500000),(575059/1000000)), ((129497/1000000),(449337/1000000)), ((555487/1000000),(175083/200000)), ((533551/1000000),(871121/1000000)), ((267637/500000),(175083/200000)), ((533551/1000000),(109419/125000)), ((188201/500000),(735157/1000000)), ((70179/500000),(227013/500000)), ((141757/500000),(724487/1000000)), ((313201/500000),(220/251)), ((45363/62500),1), ((15581/125000),(500481/1000000)), ((129497/1000000),(269247/500000)), ((725767/1000000),1)]
def cutGroup6 : List Cut := [⟨19,2,false,(175083/200000)⟩, ⟨20,4,false,(175083/200000)⟩, ⟨22,0,false,(575059/1000000)⟩, ⟨23,3,true,(533551/1000000)⟩, ⟨24,5,true,(533551/1000000)⟩, ⟨0,0,true,(78597/500000)⟩, ⟨1,1,true,(129497/1000000)⟩, ⟨2,12,true,(129497/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((78597/500000),(575059/1000000)), ((129497/1000000),(449291/1000000)), ((555621/1000000),(175083/200000)), ((533551/1000000),(21773/25000)), ((2677/5000),(175083/200000)), ((533551/1000000),(109419/125000)), ((188201/500000),(735157/1000000)), ((70179/500000),(227013/500000)), ((141757/500000),(724487/1000000)), ((313201/500000),(220/251)), ((725981/1000000),1), ((62339/500000),(100041/200000)), ((129497/1000000),(33653/62500)), ((725767/1000000),1)]
def cutGroup7 : List Cut := [⟨3,11,true,(62339/500000)⟩, ⟨4,1,false,(449291/1000000)⟩, ⟨4,2,true,(555621/1000000)⟩, ⟨5,11,false,(100041/200000)⟩, ⟨6,10,true,(725981/1000000)⟩, ⟨7,4,true,(2677/5000)⟩, ⟨8,3,false,(21773/25000)⟩, ⟨9,12,false,(33653/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((78597/500000),(575059/1000000)), ((129497/1000000),(449291/1000000)), ((555621/1000000),(175083/200000)), ((533551/1000000),(21773/25000)), ((2677/5000),(175083/200000)), ((533551/1000000),(437661/500000)), ((376603/1000000),(735157/1000000)), ((14039/100000),(113471/250000)), ((28373/100000),(362221/500000)), ((626551/1000000),(220/251)), ((725981/1000000),1), ((62339/500000),(100041/200000)), ((129497/1000000),(33653/62500)), ((362979/500000),1)]
def cutGroup8 : List Cut := [⟨10,5,false,(437661/500000)⟩, ⟨11,7,true,(14039/100000)⟩, ⟨12,13,true,(362979/500000)⟩, ⟨13,8,false,(362221/500000)⟩, ⟨14,9,true,(626551/1000000)⟩, ⟨15,8,true,(28373/100000)⟩, ⟨16,7,false,(113471/250000)⟩, ⟨17,6,true,(376603/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨18,6,false,(735109/1000000)⟩, ⟨19,2,false,(54711/62500)⟩, ⟨20,4,false,(54711/62500)⟩, ⟨22,0,false,(1797/3125)⟩, ⟨23,3,true,(533643/1000000)⟩, ⟨24,5,true,(533643/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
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
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact coordinate_bounds p hbox hs hstate63


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmpmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmpmpmm
