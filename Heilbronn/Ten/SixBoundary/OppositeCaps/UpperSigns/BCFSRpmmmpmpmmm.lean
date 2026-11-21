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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmpmpmm

/-! The scalar contradiction of the BC/FS route Rpmmmpmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpmmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-191776692531/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-13611522893/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-58628941841/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27265025753/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((274721023/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-136584539699/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7145698047/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-87755438633/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((35365173951/500000000000))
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

def seeds : List Endpoint := [⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (54711/62500)⟩, ⟨349, false, (5096868213/6250000000)⟩, ⟨134, false, (436438078179/500000000000)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨128, false, (826745473851/1000000000000)⟩, ⟨259, false, (745879/1000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨249, false, (870503/1000000)⟩, ⟨248, false, (324802949863/500000000000)⟩, ⟨245, false, (653895705371/1000000000000)⟩, ⟨239, false, (745879/1000000)⟩, ⟨235, false, (745879/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨45, false, (3206276027/5000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨34, false, (1303197267/1562500000)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (1340344563/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131396521509/1000000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨345, true, (7789/62500)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (346104294629/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨245, true, (898115259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (366356969829/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (105380977049/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (10304439323/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((10304439323/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (466357/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((466357/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (466357/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((466357/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (54711/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((54711/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5096868213/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5096868213/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (436438078179/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((436438078179/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (263666041777/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((263666041777/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (826745473851/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((826745473851/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (745879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((745879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (409947912883/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((409947912883/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82225257437/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82225257437/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (870503/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((870503/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (324802949863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((324802949863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (653895705371/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((653895705371/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (745879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((745879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (745879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((745879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (16240023467/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((16240023467/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (3206276027/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((3206276027/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (106692020493/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((106692020493/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (54711/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((54711/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1303197267/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1303197267/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (113069818401/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((113069818401/200000000000))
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
    cap_seed hs (0,2,3) true (1340344563/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((1340344563/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (131396521509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-131396521509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (533643/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-533643/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (7789/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-7789/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (346104294629/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-346104294629/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (533643/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-533643/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (898115259/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-898115259/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (366356969829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-366356969829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (105380977049/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-105380977049/1000000000000))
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
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (-1,[246, 149]), (1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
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
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [78, 70, 57], ⟨25, true, (14569/50000)⟩⟩, ⟨.polynomial 1, [7, 53, 48], ⟨146, false, (686877/1000000)⟩⟩, ⟨.polynomial 2, [53, 43, 34], ⟨349, true, (79349/250000)⟩⟩, ⟨.polynomial 3, [84, 75, 83, 78, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [84, 63, 81, 65, 12], ⟨24, true, (211471/1000000)⟩⟩, ⟨.polynomial 5, [66, 60, 65, 61, 18], ⟨126, true, (5817/50000)⟩⟩, ⟨.polynomial 6, [59, 48, 3, 53, 9], ⟨346, true, (22941/200000)⟩⟩, ⟨.polynomial 7, [56, 49, 55, 54, 10], ⟨356, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (131143/1000000)⟩, ⟨346, true, (22941/200000)⟩, ⟨126, true, (5817/50000)⟩, ⟨24, true, (211471/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (79349/250000)⟩, ⟨146, false, (686877/1000000)⟩, ⟨25, true, (14569/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 46, 81, 67, 22], ⟨48, true, (74559/500000)⟩⟩, ⟨.polynomial 9, [75, 44, 70, 6, 15], ⟨249, true, (283221/1000000)⟩⟩, ⟨.polynomial 10, [71, 48, 69, 50, 24], ⟨148, true, (194939/1000000)⟩⟩, ⟨.polynomial 11, [72, 44, 71, 46, 23], ⟨146, true, (200841/1000000)⟩⟩, ⟨.polynomial 12, [73, 44, 2, 48, 13], ⟨247, true, (162897/1000000)⟩⟩, ⟨.polynomial 13, [66, 45, 10, 49, 14], ⟨347, true, (10607/62500)⟩⟩, ⟨.polynomial 14, [89, 71, 84, 79, 37], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 15, [95, 50, 83, 76, 22], ⟨14, true, (143317/1000000)⟩⟩]
def state1 : List Endpoint := [⟨14, true, (143317/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (10607/62500)⟩, ⟨247, true, (162897/1000000)⟩, ⟨146, true, (200841/1000000)⟩, ⟨148, true, (194939/1000000)⟩, ⟨249, true, (283221/1000000)⟩, ⟨48, true, (74559/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 46, 84, 65, 19], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 17, [78, 48, 75, 53, 19], ⟨127, true, (175437/1000000)⟩⟩, ⟨.polynomial 18, [65, 5, 62, 79, 64, 78, 35], ⟨167, true, (139663/1000000)⟩⟩, ⟨.polynomial 19, [66, 9, 61, 80, 64, 79, 36], ⟨169, true, (156889/1000000)⟩⟩, ⟨.polynomial 20, [74, 99, 93, 84, 95, 80, 41], ⟨256, true, (12239/100000)⟩⟩, ⟨.polynomial 21, [5, 6, 57, 96, 90, 75, 25], ⟨47, true, (108441/1000000)⟩⟩, ⟨.polynomial 22, [21, 58, 79, 6, 92, 83, 24], ⟨27, true, (12069/62500)⟩⟩, ⟨.polynomial 23, [94, 59, 52, 7, 93, 11, 25], ⟨67, true, (31067/250000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (31067/250000)⟩, ⟨27, true, (12069/62500)⟩, ⟨47, true, (108441/1000000)⟩, ⟨256, true, (12239/100000)⟩, ⟨169, true, (156889/1000000)⟩, ⟨167, true, (139663/1000000)⟩, ⟨127, true, (175437/1000000)⟩, ⟨15, true, (21567/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 5, 64, 68, 77, 53, 28], ⟨467, true, (53109/500000)⟩⟩, ⟨.polynomial 25, [86, 92, 9, 80, 105, 59, 49], ⟨168, true, (103777/1000000)⟩⟩, ⟨.polynomial 26, [87, 52, 20, 58, 86, 53, 24], ⟨279, true, (25149/250000)⟩⟩, ⟨.polynomial 27, [4, 97, 84], ⟨25, true, (11847/31250)⟩⟩, ⟨.polynomial 28, [6, 98, 67], ⟨45, true, (294441/1000000)⟩⟩, ⟨.polynomial 29, [99, 5, 58], ⟨56, true, (77567/250000)⟩⟩, ⟨.polynomial 30, [94, 90, 23], ⟨234, true, (60141/200000)⟩⟩, ⟨.polynomial 31, [95, 10, 23], ⟨235, true, (346533/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (346533/1000000)⟩, ⟨234, true, (60141/200000)⟩, ⟨56, true, (77567/250000)⟩, ⟨45, true, (294441/1000000)⟩, ⟨25, true, (11847/31250)⟩, ⟨279, true, (25149/250000)⟩, ⟨168, true, (103777/1000000)⟩, ⟨467, true, (53109/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨235, true, (346533/1000000)⟩, ⟨234, true, (60141/200000)⟩, ⟨56, true, (77567/250000)⟩, ⟨45, true, (294441/1000000)⟩, ⟨25, true, (11847/31250)⟩, ⟨279, true, (25149/250000)⟩, ⟨168, true, (103777/1000000)⟩, ⟨467, true, (53109/500000)⟩, ⟨27, true, (12069/62500)⟩, ⟨47, true, (108441/1000000)⟩, ⟨256, true, (12239/100000)⟩, ⟨169, true, (156889/1000000)⟩, ⟨167, true, (139663/1000000)⟩, ⟨127, true, (175437/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (143317/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨347, true, (10607/62500)⟩, ⟨148, true, (194939/1000000)⟩, ⟨48, true, (74559/500000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨346, true, (22941/200000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (54711/62500)⟩, ⟨349, false, (5096868213/6250000000)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨259, false, (745879/1000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨249, false, (870503/1000000)⟩, ⟨239, false, (745879/1000000)⟩, ⟨235, false, (745879/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨45, false, (3206276027/5000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (1340344563/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨345, true, (7789/62500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨245, true, (898115259/5000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (366356969829/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 25, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 81, 82, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 99, 100, 102, 106, 107, 108, 111, 112, 113] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [64, 13, 46], ⟨125, true, (361437/1000000)⟩⟩, ⟨.polynomial 33, [18, 55, 48], ⟨349, true, (5558/15625)⟩⟩, ⟨.polynomial 34, [18, 56, 46], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 35, [61, 60, 15], ⟨137, true, (325663/1000000)⟩⟩, ⟨.polynomial 36, [62, 60, 10], ⟨138, true, (289777/1000000)⟩⟩, ⟨.polynomial 37, [63, 60, 16], ⟨139, true, (342889/1000000)⟩⟩, ⟨.polynomial 38, [13, 53, 49], ⟨469, true, (146109/500000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (60141/200000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (60141/200000)⟩, ⟨469, true, (146109/500000)⟩, ⟨139, true, (342889/1000000)⟩, ⟨138, true, (289777/1000000)⟩, ⟨137, true, (325663/1000000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (5558/15625)⟩, ⟨125, true, (361437/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [22], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 41, [62], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 42, [69], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [51, 75, 84, 19, 53, 45], ⟨237, false, (301313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 76, 85, 20, 87, 12], ⟨357, true, (28049/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [53, 77, 86, 21, 4, 5, 39], ⟨137, false, (584341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [54, 78, 87, 22, 33, 79, 65], ⟨478, true, (125633/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [54, 78, 86, 92, 18, 83, 66], ⟨456, true, (70193/500000)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (70193/500000)⟩, ⟨478, true, (125633/1000000)⟩, ⟨137, false, (584341/1000000)⟩, ⟨357, true, (28049/200000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [54, 36, 18, 90, 88, 10, 61], ⟨169, true, (18157/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [54, 73, 88, 91, 32, 78, 35], ⟨146, true, (220363/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [54, 70, 91, 27, 95, 84, 28], ⟨267, true, (9797/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [55, 71, 92, 28, 91, 67, 64], ⟨179, true, (4799/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 41, 86, 90, 24, 95, 23], ⟨56, true, (366593/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 42, 87, 91, 99, 12, 36], ⟨16, true, (102327/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [57, 43, 88, 92, 21, 81, 75], ⟨156, true, (352969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [58, 44, 89, 93, 36, 19, 72], ⟨167, true, (28173/200000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (28173/200000)⟩, ⟨156, true, (352969/1000000)⟩, ⟨16, true, (102327/1000000)⟩, ⟨56, true, (366593/1000000)⟩, ⟨179, true, (4799/40000)⟩, ⟨267, true, (9797/100000)⟩, ⟨146, true, (220363/1000000)⟩, ⟨169, true, (18157/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [12, 81, 5, 94, 89, 84, 9], ⟨468, true, (6337/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 71, 38, 89, 26, 87, 86], ⟨347, true, (190801/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [55, 70, 31, 90, 92, 10, 19], ⟨467, true, (12423/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [17, 9, 85, 48, 54, 50], ⟨469, false, (130953/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [54, 5, 86, 48, 107, 32, 106], ⟨26, true, (24679/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 75, 25, 16, 108, 33, 107], ⟨27, true, (99719/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [16, 6, 87, 88, 20, 79], ⟨146, false, (4767/10000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [56, 14, 86, 89, 92, 29], ⟨346, true, (119869/1000000)⟩⟩]
def state7 : List Endpoint := [⟨346, true, (119869/1000000)⟩, ⟨146, false, (4767/10000)⟩, ⟨27, true, (99719/500000)⟩, ⟨26, true, (24679/200000)⟩, ⟨469, false, (130953/200000)⟩, ⟨467, true, (12423/100000)⟩, ⟨347, true, (190801/1000000)⟩, ⟨468, true, (6337/50000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨346, true, (119869/1000000)⟩, ⟨146, false, (4767/10000)⟩, ⟨27, true, (99719/500000)⟩, ⟨26, true, (24679/200000)⟩, ⟨469, false, (130953/200000)⟩, ⟨467, true, (12423/100000)⟩, ⟨347, true, (190801/1000000)⟩, ⟨468, true, (6337/50000)⟩, ⟨167, true, (28173/200000)⟩, ⟨16, true, (102327/1000000)⟩, ⟨56, true, (366593/1000000)⟩, ⟨179, true, (4799/40000)⟩, ⟨169, true, (18157/100000)⟩, ⟨456, true, (70193/500000)⟩, ⟨357, true, (28049/200000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (60141/200000)⟩, ⟨138, true, (289777/1000000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨235, true, (346533/1000000)⟩, ⟨234, true, (60141/200000)⟩, ⟨45, true, (294441/1000000)⟩, ⟨256, true, (12239/100000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (143317/1000000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (54711/62500)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨259, false, (745879/1000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨249, false, (870503/1000000)⟩, ⟨239, false, (745879/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨45, false, (3206276027/5000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨345, true, (7789/62500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (366356969829/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 19, 20, 21, 22, 24, 27, 29, 32, 33, 35, 42, 46, 47, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [30, 12, 56, 59, 60, 20], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 49, 51, 54, 23, 22, 19], ⟨237, true, (309843/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [30, 13, 51, 52, 19, 32], ⟨137, false, (285519/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 48, 52, 8, 29, 12, 74], ⟨17, true, (101471/1000000)⟩⟩, ⟨.polynomial 0, [6, 76, 69], ⟨25, true, (192719/500000)⟩⟩, ⟨.polynomial 43, [74, 71, 5], ⟨234, true, (305869/1000000)⟩⟩, ⟨.polynomial 44, [75, 30, 5], ⟨235, true, (175837/500000)⟩⟩, ⟨.polynomial 45, [73, 71, 14], ⟨248, true, (15637/50000)⟩⟩]
def state8 : List Endpoint := [⟨248, true, (15637/50000)⟩, ⟨235, true, (175837/500000)⟩, ⟨234, true, (305869/1000000)⟩, ⟨25, true, (192719/500000)⟩, ⟨17, true, (101471/1000000)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, true, (309843/1000000)⟩, ⟨356, true, (34071/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 2, [14, 63, 57], ⟨349, true, (376801/1000000)⟩⟩, ⟨.polynomial 46, [23, 64, 55], ⟨359, true, (65249/200000)⟩⟩, ⟨.polynomial 47, [69, 68, 18], ⟨137, true, (65373/200000)⟩⟩, ⟨.polynomial 48, [70, 67, 23], ⟨139, true, (36757/100000)⟩⟩, ⟨.polynomial 49, [62, 61, 23], ⟨149, true, (12239/40000)⟩⟩, ⟨.polynomial 50, [18, 62, 58], ⟨469, true, (31023/100000)⟩⟩, ⟨.polynomial 51, [32, 72, 12, 73, 11], ⟨236, true, (49717/500000)⟩⟩, ⟨.polynomial 52, [78, 34, 76, 75, 32], ⟨358, true, (34901/250000)⟩⟩]
def state9 : List Endpoint := [⟨358, true, (34901/250000)⟩, ⟨236, true, (49717/500000)⟩, ⟨469, true, (31023/100000)⟩, ⟨149, true, (12239/40000)⟩, ⟨139, true, (36757/100000)⟩, ⟨137, true, (65373/200000)⟩, ⟨359, true, (65249/200000)⟩, ⟨349, true, (376801/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [78, 72, 7, 75, 46], ⟨346, true, (15339/125000)⟩⟩, ⟨.polynomial 7, [77, 73, 7, 76, 47], ⟨356, true, (137511/1000000)⟩⟩, ⟨.polynomial 53, [93, 70, 41, 79, 34], ⟨48, true, (20083/100000)⟩⟩, ⟨.polynomial 9, [13, 6, 86, 10, 36], ⟨249, true, (408689/1000000)⟩⟩, ⟨.polynomial 54, [87, 33, 86, 74, 21], ⟨245, true, (42317/200000)⟩⟩, ⟨.polynomial 12, [88, 70, 1, 71, 49], ⟨247, true, (93959/500000)⟩⟩, ⟨.polynomial 14, [96, 87, 94, 15, 65], ⟨357, true, (70469/500000)⟩⟩, ⟨.polynomial 55, [83, 75, 7, 77, 50], ⟨345, true, (62771/500000)⟩⟩]
def state10 : List Endpoint := [⟨345, true, (62771/500000)⟩, ⟨357, true, (70469/500000)⟩, ⟨247, true, (93959/500000)⟩, ⟨245, true, (42317/200000)⟩, ⟨249, true, (408689/1000000)⟩, ⟨48, true, (20083/100000)⟩, ⟨356, true, (137511/1000000)⟩, ⟨346, true, (15339/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [8, 75, 14, 76, 40], ⟨589, true, (141581/1000000)⟩⟩, ⟨.polynomial 57, [101, 85, 50, 43, 60], ⟨13, true, (11793/100000)⟩⟩, ⟨.polynomial 15, [102, 13, 97, 93, 58], ⟨14, true, (74037/500000)⟩⟩, ⟨.polynomial 16, [1, 74, 98, 87, 57], ⟨15, true, (54717/500000)⟩⟩, ⟨.polynomial 58, [46, 38, 87, 23, 13, 0, 69], ⟨126, true, (179309/1000000)⟩⟩, ⟨.polynomial 59, [47, 101, 18, 24, 27, 1, 70], ⟨127, true, (214603/1000000)⟩⟩, ⟨.polynomial 60, [9, 100, 82, 33, 22, 40, 64], ⟨46, true, (177829/1000000)⟩⟩, ⟨.polynomial 18, [90, 9, 89, 98, 20, 97, 69], ⟨167, true, (150097/1000000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (150097/1000000)⟩, ⟨46, true, (177829/1000000)⟩, ⟨127, true, (214603/1000000)⟩, ⟨126, true, (179309/1000000)⟩, ⟨15, true, (54717/500000)⟩, ⟨14, true, (74037/500000)⟩, ⟨13, true, (11793/100000)⟩, ⟨589, true, (141581/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [91, 12, 88, 99, 20, 98, 70], ⟨169, true, (187531/1000000)⟩⟩, ⟨.polynomial 21, [6, 10, 83, 107, 29, 9, 64], ⟨47, true, (112123/1000000)⟩⟩, ⟨.polynomial 61, [13, 93, 47, 52, 100, 94, 51], ⟨256, true, (175359/1000000)⟩⟩, ⟨.polynomial 62, [101, 24, 40, 53, 13, 94, 52], ⟨267, true, (29553/250000)⟩⟩, ⟨.polynomial 63, [102, 24, 22, 54, 16, 95, 53], ⟨269, true, (114757/500000)⟩⟩, ⟨.polynomial 22, [32, 87, 102, 10, 109, 104, 66], ⟨27, true, (212809/1000000)⟩⟩, ⟨.polynomial 64, [90, 27, 22, 88, 99, 86, 54], ⟨178, true, (85017/500000)⟩⟩, ⟨.polynomial 25, [106, 109, 12, 103, 115, 46, 83], ⟨168, true, (21793/200000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (21793/200000)⟩, ⟨178, true, (85017/500000)⟩, ⟨27, true, (212809/1000000)⟩, ⟨269, true, (114757/500000)⟩, ⟨267, true, (29553/250000)⟩, ⟨256, true, (175359/1000000)⟩, ⟨47, true, (112123/1000000)⟩, ⟨169, true, (187531/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨168, true, (21793/200000)⟩, ⟨178, true, (85017/500000)⟩, ⟨27, true, (212809/1000000)⟩, ⟨269, true, (114757/500000)⟩, ⟨267, true, (29553/250000)⟩, ⟨256, true, (175359/1000000)⟩, ⟨47, true, (112123/1000000)⟩, ⟨169, true, (187531/1000000)⟩, ⟨167, true, (150097/1000000)⟩, ⟨46, true, (177829/1000000)⟩, ⟨127, true, (214603/1000000)⟩, ⟨126, true, (179309/1000000)⟩, ⟨14, true, (74037/500000)⟩, ⟨13, true, (11793/100000)⟩, ⟨589, true, (141581/1000000)⟩, ⟨345, true, (62771/500000)⟩, ⟨357, true, (70469/500000)⟩, ⟨247, true, (93959/500000)⟩, ⟨245, true, (42317/200000)⟩, ⟨48, true, (20083/100000)⟩, ⟨356, true, (137511/1000000)⟩, ⟨346, true, (15339/125000)⟩, ⟨358, true, (34901/250000)⟩, ⟨236, true, (49717/500000)⟩, ⟨469, true, (31023/100000)⟩, ⟨149, true, (12239/40000)⟩, ⟨248, true, (15637/50000)⟩, ⟨17, true, (101471/1000000)⟩, ⟨137, false, (285519/500000)⟩, ⟨146, false, (4767/10000)⟩, ⟨26, true, (24679/200000)⟩, ⟨468, true, (6337/50000)⟩, ⟨56, true, (366593/1000000)⟩, ⟨179, true, (4799/40000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨259, false, (745879/1000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨249, false, (870503/1000000)⟩, ⟨239, false, (745879/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨45, false, (3206276027/5000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 32, 36, 37, 41, 43, 47, 50, 51, 55, 56, 57, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [15, 0, 61, 64, 67, 31, 36], ⟨568, true, (88477/500000)⟩⟩, ⟨.polynomial 26, [74, 54, 12, 58, 73, 34, 30], ⟨279, true, (2539/15625)⟩⟩, ⟨.polynomial 27, [4, 79, 73], ⟨25, true, (398809/1000000)⟩⟩, ⟨.polynomial 28, [9, 80, 63], ⟨45, true, (298123/1000000)⟩⟩, ⟨.polynomial 30, [27, 76, 25], ⟨234, true, (157573/500000)⟩⟩, ⟨.polynomial 31, [28, 10, 25], ⟨235, true, (25769/62500)⟩⟩, ⟨.polynomial 66, [29, 10, 71], ⟨237, true, (155323/500000)⟩⟩, ⟨.polynomial 67, [30, 10, 70], ⟨239, true, (105487/250000)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (105487/250000)⟩, ⟨237, true, (155323/500000)⟩, ⟨235, true, (25769/62500)⟩, ⟨234, true, (157573/500000)⟩, ⟨45, true, (298123/1000000)⟩, ⟨25, true, (398809/1000000)⟩, ⟨279, true, (2539/15625)⟩, ⟨568, true, (88477/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 68, [25, 6, 65], ⟨249, true, (221707/500000)⟩⟩, ⟨.polynomial 32, [80, 19, 65], ⟨125, true, (400603/1000000)⟩⟩, ⟨.polynomial 69, [15, 80, 9], ⟨258, true, (445313/1000000)⟩⟩, ⟨.polynomial 34, [27, 73, 65], ⟨359, true, (163469/500000)⟩⟩, ⟨.polynomial 35, [78, 77, 20], ⟨137, true, (336097/1000000)⟩⟩, ⟨.polynomial 36, [79, 77, 13], ⟨138, true, (58993/200000)⟩⟩, ⟨.polynomial 37, [80, 77, 21], ⟨139, true, (373531/1000000)⟩⟩, ⟨.polynomial 39, [10], ⟨123, true, (157573/500000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (157573/500000)⟩, ⟨139, true, (373531/1000000)⟩, ⟨138, true, (58993/200000)⟩, ⟨137, true, (336097/1000000)⟩, ⟨359, true, (163469/500000)⟩, ⟨258, true, (445313/1000000)⟩, ⟨125, true, (400603/1000000)⟩, ⟨249, true, (221707/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [31], ⟨135, false, (437229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 88, 94, 19, 96, 11], ⟨357, true, (14911/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 89, 95, 20, 37, 44, 77], ⟨478, true, (2743/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 89, 94, 49, 15, 37, 78], ⟨456, true, (117/800)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 40, 52, 98, 96, 5, 75], ⟨169, true, (210481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 85, 96, 99, 48, 8, 22], ⟨167, true, (154327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 82, 99, 28, 98, 47, 77], ⟨179, true, (123887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 44, 95, 46, 20, 102, 19], ⟨56, true, (186909/500000)⟩⟩]
def state15 : List Endpoint := [⟨56, true, (186909/500000)⟩, ⟨179, true, (123887/1000000)⟩, ⟨167, true, (154327/1000000)⟩, ⟨169, true, (210481/1000000)⟩, ⟨456, true, (117/800)⟩, ⟨478, true, (2743/20000)⟩, ⟨357, true, (14911/100000)⟩, ⟨135, false, (437229/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 45, 96, 47, 104, 37, 36], ⟨16, true, (104999/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [72, 46, 97, 48, 15, 92, 86], ⟨156, true, (45173/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [60, 91, 30, 49, 52, 94, 7], ⟨468, true, (33549/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [73, 90, 30, 50, 16, 49, 41], ⟨568, true, (2781/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [73, 85, 26, 45, 108, 40, 104], ⟨17, true, (1291/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [73, 85, 39, 100, 24, 44, 98], ⟨347, true, (24143/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,6, true⟩, [72, 84, 28, 101, 102, 10, 54], ⟨467, true, (65843/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 5, 97, 51, 112, 28, 111], ⟨26, true, (125523/1000000)⟩⟩]
def state16 : List Endpoint := [⟨26, true, (125523/1000000)⟩, ⟨467, true, (65843/500000)⟩, ⟨347, true, (24143/125000)⟩, ⟨17, true, (1291/12500)⟩, ⟨568, true, (2781/15625)⟩, ⟨468, true, (33549/250000)⟩, ⟨156, true, (45173/125000)⟩, ⟨16, true, (104999/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨26, true, (125523/1000000)⟩, ⟨467, true, (65843/500000)⟩, ⟨347, true, (24143/125000)⟩, ⟨17, true, (1291/12500)⟩, ⟨568, true, (2781/15625)⟩, ⟨468, true, (33549/250000)⟩, ⟨16, true, (104999/1000000)⟩, ⟨56, true, (186909/500000)⟩, ⟨179, true, (123887/1000000)⟩, ⟨167, true, (154327/1000000)⟩, ⟨169, true, (210481/1000000)⟩, ⟨456, true, (117/800)⟩, ⟨357, true, (14911/100000)⟩, ⟨135, false, (437229/500000)⟩, ⟨123, true, (157573/500000)⟩, ⟨138, true, (58993/200000)⟩, ⟨359, true, (163469/500000)⟩, ⟨249, true, (221707/500000)⟩, ⟨239, true, (105487/250000)⟩, ⟨237, true, (155323/500000)⟩, ⟨234, true, (157573/500000)⟩, ⟨25, true, (398809/1000000)⟩, ⟨279, true, (2539/15625)⟩, ⟨269, true, (114757/500000)⟩, ⟨256, true, (175359/1000000)⟩, ⟨46, true, (177829/1000000)⟩, ⟨126, true, (179309/1000000)⟩, ⟨345, true, (62771/500000)⟩, ⟨248, true, (15637/50000)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨249, false, (870503/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 23, 24, 25, 27, 29, 30, 35, 37, 41, 43, 47, 58, 60, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [29, 9, 58, 59, 14, 19], ⟨236, true, (101917/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [30, 10, 59, 60, 33, 52], ⟨146, false, (14719/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [38, 12, 58, 61, 62, 18], ⟨356, true, (34401/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 52, 54, 56, 28, 10, 9], ⟨67, true, (173129/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [38, 12, 54, 55, 24, 18, 22], ⟨237, true, (84111/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [39, 13, 55, 56, 71, 22], ⟨247, true, (97421/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [40, 14, 56, 57, 71, 32, 29], ⟨267, true, (68717/500000)⟩⟩, ⟨.polynomial 70, [35, 51], ⟨48, true, (217147/1000000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (217147/1000000)⟩, ⟨267, true, (68717/500000)⟩, ⟨247, true, (97421/500000)⟩, ⟨237, true, (84111/250000)⟩, ⟨67, true, (173129/1000000)⟩, ⟨356, true, (34401/250000)⟩, ⟨146, false, (14719/31250)⟩, ⟨236, true, (101917/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 71, [79, 4, 66], ⟨37, true, (359129/1000000)⟩⟩, ⟨.polynomial 44, [8, 33, 6], ⟨235, true, (2593/6250)⟩⟩, ⟨.polynomial 45, [75, 73, 15], ⟨248, true, (80049/250000)⟩⟩, ⟨.polynomial 72, [5, 33, 61], ⟨249, true, (225169/500000)⟩⟩, ⟨.polynomial 2, [14, 67, 62], ⟨349, true, (47393/125000)⟩⟩, ⟨.polynomial 46, [25, 68, 60], ⟨359, true, (33511/100000)⟩⟩, ⟨.polynomial 47, [73, 72, 23], ⟨137, true, (340327/1000000)⟩⟩, ⟨.polynomial 48, [74, 71, 25], ⟨139, true, (396481/1000000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (396481/1000000)⟩, ⟨137, true, (340327/1000000)⟩, ⟨359, true, (33511/100000)⟩, ⟨349, true, (47393/125000)⟩, ⟨249, true, (225169/500000)⟩, ⟨248, true, (80049/250000)⟩, ⟨235, true, (2593/6250)⟩, ⟨37, true, (359129/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 49, [67, 66, 24], ⟨149, true, (309887/1000000)⟩⟩, ⟨.polynomial 50, [18, 67, 63], ⟨469, true, (158843/500000)⟩⟩, ⟨.polynomial 51, [32, 76, 13, 77, 47], ⟨236, true, (53059/500000)⟩⟩, ⟨.polynomial 52, [46, 34, 80, 79, 51], ⟨358, true, (140877/1000000)⟩⟩, ⟨.polynomial 6, [82, 76, 7, 79, 56], ⟨346, true, (123027/1000000)⟩⟩, ⟨.polynomial 7, [81, 77, 7, 80, 57], ⟨356, true, (69353/500000)⟩⟩, ⟨.polynomial 54, [88, 33, 87, 76, 20], ⟨245, true, (110393/500000)⟩⟩, ⟨.polynomial 14, [95, 87, 93, 13, 68], ⟨357, true, (149457/1000000)⟩⟩]
def state19 : List Endpoint := [⟨357, true, (149457/1000000)⟩, ⟨245, true, (110393/500000)⟩, ⟨356, true, (69353/500000)⟩, ⟨346, true, (123027/1000000)⟩, ⟨358, true, (140877/1000000)⟩, ⟨236, true, (53059/500000)⟩, ⟨469, true, (158843/500000)⟩, ⟨149, true, (309887/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [84, 76, 4, 78, 57], ⟨345, true, (125973/1000000)⟩⟩, ⟨.polynomial 73, [98, 9, 94, 39, 62], ⟨13, true, (62751/500000)⟩⟩, ⟨.polynomial 15, [99, 9, 95, 92, 63], ⟨14, true, (37191/250000)⟩⟩, ⟨.polynomial 16, [1, 75, 96, 87, 63], ⟨15, true, (55227/500000)⟩⟩, ⟨.polynomial 58, [42, 35, 87, 49, 9, 0, 71], ⟨126, true, (95169/500000)⟩⟩, ⟨.polynomial 59, [43, 99, 14, 50, 24, 1, 72], ⟨127, true, (230981/1000000)⟩⟩, ⟨.polynomial 60, [7, 98, 82, 30, 19, 37, 68], ⟨46, true, (185269/1000000)⟩⟩, ⟨.polynomial 74, [6, 1, 85, 26, 93, 95, 44], ⟨247, true, (49343/250000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (49343/250000)⟩, ⟨46, true, (185269/1000000)⟩, ⟨127, true, (230981/1000000)⟩, ⟨126, true, (95169/500000)⟩, ⟨15, true, (55227/500000)⟩, ⟨14, true, (37191/250000)⟩, ⟨13, true, (62751/500000)⟩, ⟨345, true, (125973/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [5, 8, 83, 104, 35, 7, 45], ⟨47, true, (1783/15625)⟩⟩, ⟨.polynomial 61, [10, 92, 44, 47, 98, 93, 65], ⟨256, true, (181921/1000000)⟩⟩, ⟨.polynomial 63, [99, 18, 16, 48, 22, 93, 66], ⟨269, true, (31011/125000)⟩⟩, ⟨.polynomial 22, [56, 86, 99, 8, 105, 101, 70], ⟨27, true, (215613/1000000)⟩⟩, ⟨.polynomial 64, [88, 21, 16, 87, 97, 85, 67], ⟨178, true, (10907/62500)⟩⟩, ⟨.polynomial 75, [97, 105, 9, 94, 11, 41, 80], ⟨168, true, (55491/500000)⟩⟩, ⟨.polynomial 65, [13, 0, 92, 95, 98, 43, 70], ⟨568, true, (46137/250000)⟩⟩, ⟨.polynomial 26, [105, 85, 10, 89, 104, 47, 37], ⟨279, true, (16741/100000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (16741/100000)⟩, ⟨568, true, (46137/250000)⟩, ⟨168, true, (55491/500000)⟩, ⟨178, true, (10907/62500)⟩, ⟨27, true, (215613/1000000)⟩, ⟨269, true, (31011/125000)⟩, ⟨256, true, (181921/1000000)⟩, ⟨47, true, (1783/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (16741/100000)⟩, ⟨568, true, (46137/250000)⟩, ⟨168, true, (55491/500000)⟩, ⟨178, true, (10907/62500)⟩, ⟨27, true, (215613/1000000)⟩, ⟨269, true, (31011/125000)⟩, ⟨256, true, (181921/1000000)⟩, ⟨47, true, (1783/15625)⟩, ⟨247, true, (49343/250000)⟩, ⟨46, true, (185269/1000000)⟩, ⟨127, true, (230981/1000000)⟩, ⟨126, true, (95169/500000)⟩, ⟨14, true, (37191/250000)⟩, ⟨13, true, (62751/500000)⟩, ⟨345, true, (125973/1000000)⟩, ⟨357, true, (149457/1000000)⟩, ⟨245, true, (110393/500000)⟩, ⟨356, true, (69353/500000)⟩, ⟨346, true, (123027/1000000)⟩, ⟨236, true, (53059/500000)⟩, ⟨139, true, (396481/1000000)⟩, ⟨137, true, (340327/1000000)⟩, ⟨248, true, (80049/250000)⟩, ⟨37, true, (359129/1000000)⟩, ⟨48, true, (217147/1000000)⟩, ⟨267, true, (68717/500000)⟩, ⟨146, false, (14719/31250)⟩, ⟨26, true, (125523/1000000)⟩, ⟨17, true, (1291/12500)⟩, ⟨56, true, (186909/500000)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨249, false, (870503/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 29, 31, 32, 33, 38, 40, 43, 47, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 27, [4, 71, 65], ⟨25, true, (401613/1000000)⟩⟩, ⟨.polynomial 28, [8, 72, 55], ⟨45, true, (18757/62500)⟩⟩, ⟨.polynomial 30, [21, 68, 20], ⟨234, true, (64429/200000)⟩⟩, ⟨.polynomial 31, [22, 9, 20], ⟨235, true, (85349/200000)⟩⟩, ⟨.polynomial 66, [23, 29, 63], ⟨237, true, (42069/125000)⟩⟩, ⟨.polynomial 67, [24, 10, 62], ⟨239, true, (223603/500000)⟩⟩, ⟨.polynomial 68, [14, 6, 57], ⟨249, true, (228891/500000)⟩⟩, ⟨.polynomial 32, [72, 17, 57], ⟨125, true, (416981/1000000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (416981/1000000)⟩, ⟨249, true, (228891/500000)⟩, ⟨239, true, (223603/500000)⟩, ⟨237, true, (42069/125000)⟩, ⟨235, true, (85349/200000)⟩, ⟨234, true, (64429/200000)⟩, ⟨45, true, (18757/62500)⟩, ⟨25, true, (401613/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [23, 64, 56], ⟨359, true, (335457/1000000)⟩⟩, ⟨.polynomial 36, [69, 67, 11], ⟨138, true, (148491/500000)⟩⟩, ⟨.polynomial 39, [7], ⟨123, true, (64429/200000)⟩⟩, ⟨.polynomial 42, [25], ⟨135, false, (874027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 77, 83, 16, 85, 8], ⟨357, true, (9441/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 78, 84, 17, 37, 35, 66], ⟨478, true, (70177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 78, 83, 41, 12, 30, 67], ⟨456, true, (14809/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 79, 84, 42, 22, 23, 1], ⟨467, true, (66817/500000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (66817/500000)⟩, ⟨456, true, (14809/100000)⟩, ⟨478, true, (70177/500000)⟩, ⟨357, true, (9441/62500)⟩, ⟨135, false, (874027/1000000)⟩, ⟨123, true, (64429/200000)⟩, ⟨138, true, (148491/500000)⟩, ⟨359, true, (335457/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 33, 45, 88, 86, 36, 65], ⟨169, true, (222597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 4, 88, 40, 87, 37, 66], ⟨179, true, (125241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [61, 76, 87, 90, 46, 39, 21], ⟨167, true, (157023/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 37, 85, 38, 18, 92, 17], ⟨56, true, (187863/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 38, 86, 39, 94, 33, 32], ⟨16, true, (53381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [63, 39, 87, 40, 13, 82, 76], ⟨156, true, (72909/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 81, 47, 41, 44, 84, 8], ⟨468, true, (341/2500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 74, 23, 31, 97, 35, 93], ⟨17, true, (25931/250000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (25931/250000)⟩, ⟨468, true, (341/2500)⟩, ⟨156, true, (72909/200000)⟩, ⟨16, true, (53381/500000)⟩, ⟨56, true, (187863/500000)⟩, ⟨167, true, (157023/1000000)⟩, ⟨179, true, (125241/1000000)⟩, ⟨169, true, (222597/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 74, 34, 89, 21, 38, 87], ⟨347, true, (194269/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 3, 85, 42, 100, 24, 99], ⟨26, true, (125837/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [56, 7, 85, 86, 15, 21], ⟨236, true, (26819/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 10, 84, 87, 88, 18], ⟨356, true, (2168/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 78, 80, 82, 37, 8, 7], ⟨67, true, (176053/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [64, 11, 80, 81, 26, 18, 23], ⟨237, true, (86771/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [65, 12, 81, 82, 97, 23], ⟨247, true, (49427/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [66, 13, 82, 83, 97, 42, 36], ⟨267, true, (71669/500000)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (71669/500000)⟩, ⟨247, true, (49427/250000)⟩, ⟨237, true, (86771/250000)⟩, ⟨67, true, (176053/1000000)⟩, ⟨356, true, (2168/15625)⟩, ⟨236, true, (26819/250000)⟩, ⟨26, true, (125837/1000000)⟩, ⟨347, true, (194269/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨267, true, (71669/500000)⟩, ⟨247, true, (49427/250000)⟩, ⟨237, true, (86771/250000)⟩, ⟨67, true, (176053/1000000)⟩, ⟨356, true, (2168/15625)⟩, ⟨236, true, (26819/250000)⟩, ⟨26, true, (125837/1000000)⟩, ⟨347, true, (194269/1000000)⟩, ⟨17, true, (25931/250000)⟩, ⟨468, true, (341/2500)⟩, ⟨56, true, (187863/500000)⟩, ⟨167, true, (157023/1000000)⟩, ⟨179, true, (125241/1000000)⟩, ⟨169, true, (222597/1000000)⟩, ⟨467, true, (66817/500000)⟩, ⟨456, true, (14809/100000)⟩, ⟨357, true, (9441/62500)⟩, ⟨135, false, (874027/1000000)⟩, ⟨123, true, (64429/200000)⟩, ⟨138, true, (148491/500000)⟩, ⟨25, true, (401613/1000000)⟩, ⟨279, true, (16741/100000)⟩, ⟨568, true, (46137/250000)⟩, ⟨256, true, (181921/1000000)⟩, ⟨13, true, (62751/500000)⟩, ⟨345, true, (125973/1000000)⟩, ⟨248, true, (80049/250000)⟩, ⟨146, false, (14719/31250)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 31, 32, 33, 38, 45, 46, 54, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 70, [26, 42], ⟨48, true, (55581/250000)⟩⟩, ⟨.polynomial 44, [6, 24, 5], ⟨235, true, (427949/1000000)⟩⟩, ⟨.polynomial 45, [65, 63, 11], ⟨248, true, (403/1250)⟩⟩, ⟨.polynomial 72, [4, 24, 51], ⟨249, true, (229059/500000)⟩⟩, ⟨.polynomial 2, [11, 57, 52], ⟨349, true, (380269/1000000)⟩⟩, ⟨.polynomial 46, [21, 58, 50], ⟨359, true, (10533/31250)⟩⟩, ⟨.polynomial 47, [63, 62, 17], ⟨137, true, (343023/1000000)⟩⟩, ⟨.polynomial 48, [64, 61, 20], ⟨139, true, (408597/1000000)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (408597/1000000)⟩, ⟨137, true, (343023/1000000)⟩, ⟨359, true, (10533/31250)⟩, ⟨349, true, (380269/1000000)⟩, ⟨249, true, (229059/500000)⟩, ⟨248, true, (403/1250)⟩, ⟨235, true, (427949/1000000)⟩, ⟨48, true, (55581/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [57, 56, 20], ⟨149, true, (311241/1000000)⟩⟩, ⟨.polynomial 50, [23, 57, 53], ⟨469, true, (159817/500000)⟩⟩, ⟨.polynomial 76, [79, 67, 34, 14, 27], ⟨36, true, (93767/1000000)⟩⟩, ⟨.polynomial 51, [29, 67, 13, 68, 39], ⟨236, true, (108991/1000000)⟩⟩, ⟨.polynomial 52, [37, 31, 71, 70, 43], ⟨358, true, (28281/200000)⟩⟩, ⟨.polynomial 6, [73, 67, 8, 70, 48], ⟨346, true, (123179/1000000)⟩⟩, ⟨.polynomial 7, [72, 68, 8, 71, 49], ⟨356, true, (17371/125000)⟩⟩, ⟨.polynomial 54, [79, 30, 78, 67, 42], ⟨245, true, (222871/1000000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (222871/1000000)⟩, ⟨356, true, (17371/125000)⟩, ⟨346, true, (123179/1000000)⟩, ⟨358, true, (28281/200000)⟩, ⟨236, true, (108991/1000000)⟩, ⟨36, true, (93767/1000000)⟩, ⟨469, true, (159817/500000)⟩, ⟨149, true, (311241/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [85, 78, 84, 14, 59], ⟨357, true, (151219/1000000)⟩⟩, ⟨.polynomial 55, [75, 67, 4, 69, 49], ⟨345, true, (126151/1000000)⟩⟩, ⟨.polynomial 73, [88, 10, 85, 36, 54], ⟨13, true, (128873/1000000)⟩⟩, ⟨.polynomial 15, [89, 10, 86, 83, 55], ⟨14, true, (149003/1000000)⟩⟩, ⟨.polynomial 16, [1, 66, 87, 78, 55], ⟨15, true, (27727/250000)⟩⟩, ⟨.polynomial 58, [39, 31, 78, 41, 9, 0, 62], ⟨126, true, (97373/500000)⟩⟩, ⟨.polynomial 59, [40, 90, 15, 42, 24, 1, 63], ⟨127, true, (117787/500000)⟩⟩, ⟨.polynomial 60, [7, 89, 73, 29, 20, 33, 60], ⟨46, true, (5853/31250)⟩⟩]
def state28 : List Endpoint := [⟨46, true, (5853/31250)⟩, ⟨127, true, (117787/500000)⟩, ⟨126, true, (97373/500000)⟩, ⟨15, true, (27727/250000)⟩, ⟨14, true, (149003/1000000)⟩, ⟨13, true, (128873/1000000)⟩, ⟨345, true, (126151/1000000)⟩, ⟨357, true, (151219/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 74, [6, 1, 76, 26, 84, 86, 41], ⟨247, true, (25197/125000)⟩⟩, ⟨.polynomial 21, [5, 8, 74, 94, 33, 7, 42], ⟨47, true, (57297/500000)⟩⟩, ⟨.polynomial 61, [10, 83, 41, 44, 89, 84, 57], ⟨256, true, (184431/1000000)⟩⟩, ⟨.polynomial 63, [90, 19, 17, 45, 23, 84, 58], ⟨269, true, (15913/62500)⟩⟩, ⟨.polynomial 22, [48, 77, 90, 8, 96, 92, 62], ⟨27, true, (10811/50000)⟩⟩, ⟨.polynomial 64, [79, 22, 16, 78, 88, 76, 59], ⟨178, true, (43873/250000)⟩⟩, ⟨.polynomial 75, [88, 96, 9, 85, 11, 52, 71], ⟨168, true, (56341/500000)⟩⟩, ⟨.polynomial 65, [13, 0, 83, 86, 89, 40, 62], ⟨568, true, (37399/200000)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (37399/200000)⟩, ⟨168, true, (56341/500000)⟩, ⟨178, true, (43873/250000)⟩, ⟨27, true, (10811/50000)⟩, ⟨269, true, (15913/62500)⟩, ⟨256, true, (184431/1000000)⟩, ⟨47, true, (57297/500000)⟩, ⟨247, true, (25197/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [96, 76, 10, 80, 95, 44, 59], ⟨279, true, (42137/250000)⟩⟩, ⟨.polynomial 27, [4, 101, 95], ⟨25, true, (20111/50000)⟩⟩, ⟨.polynomial 77, [23, 37, 90], ⟨37, true, (18141/50000)⟩⟩, ⟨.polynomial 28, [9, 103, 86], ⟨45, true, (150297/500000)⟩⟩, ⟨.polynomial 30, [24, 99, 22], ⟨234, true, (32517/100000)⟩⟩, ⟨.polynomial 31, [25, 10, 22], ⟨235, true, (43239/100000)⟩⟩, ⟨.polynomial 67, [26, 10, 92], ⟨239, true, (456599/1000000)⟩⟩, ⟨.polynomial 68, [14, 6, 87], ⟨249, true, (115781/250000)⟩⟩]
def state30 : List Endpoint := [⟨249, true, (115781/250000)⟩, ⟨239, true, (456599/1000000)⟩, ⟨235, true, (43239/100000)⟩, ⟨234, true, (32517/100000)⟩, ⟨45, true, (150297/500000)⟩, ⟨37, true, (18141/50000)⟩, ⟨25, true, (20111/50000)⟩, ⟨279, true, (42137/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [102, 17, 87], ⟨125, true, (210787/500000)⟩⟩, ⟨.polynomial 78, [72, 33, 74], ⟨349, false, (19469/25000)⟩⟩, ⟨.polynomial 34, [25, 95, 87], ⟨359, true, (337219/1000000)⟩⟩, ⟨.polynomial 36, [100, 98, 12], ⟨138, true, (149341/500000)⟩⟩, ⟨.polynomial 39, [7], ⟨123, true, (32517/100000)⟩⟩, ⟨.polynomial 42, [27], ⟨135, false, (873849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [89, 108, 114, 17, 115, 8], ⟨357, true, (151817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 109, 115, 18, 46, 44, 97], ⟨478, true, (141349/1000000)⟩⟩]
def state31 : List Endpoint := [⟨478, true, (141349/1000000)⟩, ⟨357, true, (151817/1000000)⟩, ⟨135, false, (873849/1000000)⟩, ⟨123, true, (32517/100000)⟩, ⟨138, true, (149341/500000)⟩, ⟨359, true, (337219/1000000)⟩, ⟨349, false, (19469/25000)⟩, ⟨125, true, (210787/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨478, true, (141349/1000000)⟩, ⟨357, true, (151817/1000000)⟩, ⟨135, false, (873849/1000000)⟩, ⟨123, true, (32517/100000)⟩, ⟨138, true, (149341/500000)⟩, ⟨359, true, (337219/1000000)⟩, ⟨349, false, (19469/25000)⟩, ⟨125, true, (210787/500000)⟩, ⟨249, true, (115781/250000)⟩, ⟨239, true, (456599/1000000)⟩, ⟨234, true, (32517/100000)⟩, ⟨45, true, (150297/500000)⟩, ⟨37, true, (18141/50000)⟩, ⟨25, true, (20111/50000)⟩, ⟨568, true, (37399/200000)⟩, ⟨178, true, (43873/250000)⟩, ⟨269, true, (15913/62500)⟩, ⟨256, true, (184431/1000000)⟩, ⟨47, true, (57297/500000)⟩, ⟨247, true, (25197/125000)⟩, ⟨46, true, (5853/31250)⟩, ⟨127, true, (117787/500000)⟩, ⟨126, true, (97373/500000)⟩, ⟨14, true, (149003/1000000)⟩, ⟨13, true, (128873/1000000)⟩, ⟨345, true, (126151/1000000)⟩, ⟨245, true, (222871/1000000)⟩, ⟨356, true, (17371/125000)⟩, ⟨346, true, (123179/1000000)⟩, ⟨236, true, (108991/1000000)⟩, ⟨36, true, (93767/1000000)⟩, ⟨139, true, (408597/1000000)⟩, ⟨137, true, (343023/1000000)⟩, ⟨248, true, (403/1250)⟩, ⟨267, true, (71669/500000)⟩, ⟨237, true, (86771/250000)⟩, ⟨26, true, (125837/1000000)⟩, ⟨17, true, (25931/250000)⟩, ⟨56, true, (187863/500000)⟩, ⟨146, false, (14719/31250)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 40, 41, 45, 48, 50, 54, 56, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [54, 73, 78, 36, 11, 26, 62], ⟨456, true, (148513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 74, 79, 37, 19, 20, 1], ⟨467, true, (134857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 29, 40, 32, 81, 33, 60], ⟨169, true, (228459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 4, 83, 15, 82, 34, 61], ⟨179, true, (126529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 71, 82, 34, 41, 36, 19], ⟨167, true, (19757/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [56, 33, 80, 34, 18, 86, 16], ⟨56, true, (188093/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [57, 34, 81, 35, 88, 30, 29], ⟨16, true, (26883/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [58, 35, 82, 36, 14, 77, 71], ⟨156, true, (45681/125000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (45681/125000)⟩, ⟨16, true, (26883/250000)⟩, ⟨56, true, (188093/500000)⟩, ⟨167, true, (19757/125000)⟩, ⟨179, true, (126529/1000000)⟩, ⟨169, true, (228459/1000000)⟩, ⟨467, true, (134857/1000000)⟩, ⟨456, true, (148513/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [49, 76, 42, 37, 41, 79, 8], ⟨468, true, (68573/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [59, 68, 30, 83, 19, 34, 81], ⟨347, true, (194749/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [16, 70, 75, 0, 34, 33, 89], ⟨17, true, (103971/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 3, 80, 38, 94, 24, 93], ⟨26, true, (31477/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [52, 7, 80, 81, 15, 47], ⟨236, true, (27371/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 10, 79, 82, 83, 18], ⟨356, true, (13899/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 73, 75, 77, 34, 8, 7], ⟨67, true, (44253/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 11, 75, 76, 25, 18, 24], ⟨237, true, (351379/1000000)⟩⟩]
def state33 : List Endpoint := [⟨237, true, (351379/1000000)⟩, ⟨67, true, (44253/250000)⟩, ⟨356, true, (13899/100000)⟩, ⟨236, true, (27371/250000)⟩, ⟨26, true, (31477/250000)⟩, ⟨17, true, (103971/1000000)⟩, ⟨347, true, (194749/1000000)⟩, ⟨468, true, (68573/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [61, 12, 76, 77, 91, 38, 32], ⟨267, true, (145517/1000000)⟩⟩, ⟨.polynomial 70, [50, 71], ⟨48, true, (44771/200000)⟩⟩, ⟨.polynomial 44, [5, 35, 4], ⟨235, true, (86581/200000)⟩⟩, ⟨.polynomial 45, [94, 92, 10], ⟨248, true, (161573/500000)⟩⟩, ⟨.polynomial 2, [10, 85, 80], ⟨349, true, (380749/1000000)⟩⟩, ⟨.polynomial 46, [22, 86, 78], ⟨359, true, (337817/1000000)⟩⟩, ⟨.polynomial 47, [91, 90, 17], ⟨137, true, (43007/125000)⟩⟩, ⟨.polynomial 48, [92, 89, 20], ⟨139, true, (414459/1000000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (414459/1000000)⟩, ⟨137, true, (43007/125000)⟩, ⟨359, true, (337817/1000000)⟩, ⟨349, true, (380749/1000000)⟩, ⟨248, true, (161573/500000)⟩, ⟨235, true, (86581/200000)⟩, ⟨48, true, (44771/200000)⟩, ⟨267, true, (145517/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨139, true, (414459/1000000)⟩, ⟨137, true, (43007/125000)⟩, ⟨359, true, (337817/1000000)⟩, ⟨349, true, (380749/1000000)⟩, ⟨248, true, (161573/500000)⟩, ⟨235, true, (86581/200000)⟩, ⟨48, true, (44771/200000)⟩, ⟨267, true, (145517/1000000)⟩, ⟨237, true, (351379/1000000)⟩, ⟨67, true, (44253/250000)⟩, ⟨356, true, (13899/100000)⟩, ⟨26, true, (31477/250000)⟩, ⟨17, true, (103971/1000000)⟩, ⟨468, true, (68573/500000)⟩, ⟨56, true, (188093/500000)⟩, ⟨179, true, (126529/1000000)⟩, ⟨467, true, (134857/1000000)⟩, ⟨456, true, (148513/1000000)⟩, ⟨135, false, (873849/1000000)⟩, ⟨123, true, (32517/100000)⟩, ⟨138, true, (149341/500000)⟩, ⟨249, true, (115781/250000)⟩, ⟨25, true, (20111/50000)⟩, ⟨568, true, (37399/200000)⟩, ⟨13, true, (128873/1000000)⟩, ⟨345, true, (126151/1000000)⟩, ⟨146, false, (14719/31250)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 18, 20, 22, 23, 26, 27, 28, 32, 37, 38, 48, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 49, [48, 47, 15], ⟨149, true, (312529/1000000)⟩⟩, ⟨.polynomial 50, [17, 48, 44], ⟨469, true, (320857/1000000)⟩⟩, ⟨.polynomial 76, [70, 58, 26, 12, 20], ⟨36, true, (94357/1000000)⟩⟩, ⟨.polynomial 51, [22, 58, 11, 59, 30], ⟨236, true, (110183/1000000)⟩⟩, ⟨.polynomial 52, [29, 24, 62, 61, 34], ⟨358, true, (8861/62500)⟩⟩, ⟨.polynomial 6, [64, 58, 8, 61, 39], ⟨346, true, (30811/250000)⟩⟩, ⟨.polynomial 7, [63, 59, 8, 62, 40], ⟨356, true, (13907/100000)⟩⟩, ⟨.polynomial 54, [70, 24, 69, 58, 33], ⟨245, true, (4467/20000)⟩⟩]
def state35 : List Endpoint := [⟨245, true, (4467/20000)⟩, ⟨356, true, (13907/100000)⟩, ⟨346, true, (30811/250000)⟩, ⟨358, true, (8861/62500)⟩, ⟨236, true, (110183/1000000)⟩, ⟨36, true, (94357/1000000)⟩, ⟨469, true, (320857/1000000)⟩, ⟨149, true, (312529/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 14, [76, 69, 75, 13, 50], ⟨357, true, (151887/1000000)⟩⟩, ⟨.polynomial 55, [66, 58, 4, 60, 40], ⟨345, true, (126277/1000000)⟩⟩, ⟨.polynomial 73, [79, 10, 76, 29, 45], ⟨13, true, (3261/25000)⟩⟩, ⟨.polynomial 15, [80, 10, 77, 74, 46], ⟨14, true, (14923/100000)⟩⟩, ⟨.polynomial 16, [1, 57, 78, 69, 46], ⟨15, true, (1389/12500)⟩⟩, ⟨.polynomial 58, [32, 27, 69, 35, 9, 0, 53], ⟨126, true, (196457/1000000)⟩⟩, ⟨.polynomial 59, [33, 81, 15, 36, 22, 1, 54], ⟨127, true, (237237/1000000)⟩⟩, ⟨.polynomial 60, [7, 80, 64, 26, 19, 29, 51], ⟨46, true, (93941/500000)⟩⟩]
def state36 : List Endpoint := [⟨46, true, (93941/500000)⟩, ⟨127, true, (237237/1000000)⟩, ⟨126, true, (196457/1000000)⟩, ⟨15, true, (1389/12500)⟩, ⟨14, true, (14923/100000)⟩, ⟨13, true, (3261/25000)⟩, ⟨345, true, (126277/1000000)⟩, ⟨357, true, (151887/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [6, 1, 67, 24, 75, 77, 34], ⟨247, true, (101631/500000)⟩⟩, ⟨.polynomial 21, [5, 8, 65, 85, 29, 7, 35], ⟨47, true, (57411/500000)⟩⟩, ⟨.polynomial 61, [10, 74, 35, 37, 80, 75, 48], ⟨256, true, (37061/200000)⟩⟩, ⟨.polynomial 63, [81, 19, 17, 38, 40, 75, 49], ⟨269, true, (257903/1000000)⟩⟩, ⟨.polynomial 22, [42, 68, 81, 8, 87, 83, 53], ⟨27, true, (216387/1000000)⟩⟩, ⟨.polynomial 64, [70, 22, 16, 69, 79, 67, 50], ⟨178, true, (175919/1000000)⟩⟩, ⟨.polynomial 75, [79, 87, 9, 76, 11, 45, 62], ⟨168, true, (567/5000)⟩⟩, ⟨.polynomial 65, [13, 0, 74, 77, 80, 36, 53], ⟨568, true, (93929/500000)⟩⟩]
def state37 : List Endpoint := [⟨568, true, (93929/500000)⟩, ⟨168, true, (567/5000)⟩, ⟨178, true, (175919/1000000)⟩, ⟨27, true, (216387/1000000)⟩, ⟨269, true, (257903/1000000)⟩, ⟨256, true, (37061/200000)⟩, ⟨47, true, (57411/500000)⟩, ⟨247, true, (101631/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 26, [87, 67, 10, 71, 86, 39, 50], ⟨279, true, (8457/50000)⟩⟩, ⟨.polynomial 27, [4, 92, 86], ⟨25, true, (402387/1000000)⟩⟩, ⟨.polynomial 77, [23, 35, 81], ⟨37, true, (364369/1000000)⟩⟩, ⟨.polynomial 28, [9, 94, 77], ⟨45, true, (150411/500000)⟩⟩, ⟨.polynomial 30, [24, 90, 22], ⟨234, true, (326427/1000000)⟩⟩, ⟨.polynomial 31, [25, 10, 22], ⟨235, true, (217279/500000)⟩⟩, ⟨.polynomial 67, [26, 10, 83], ⟨239, true, (230543/500000)⟩⟩, ⟨.polynomial 68, [14, 6, 78], ⟨249, true, (232701/500000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (232701/500000)⟩, ⟨239, true, (230543/500000)⟩, ⟨235, true, (217279/500000)⟩, ⟨234, true, (326427/1000000)⟩, ⟨45, true, (150411/500000)⟩, ⟨37, true, (364369/1000000)⟩, ⟨25, true, (402387/1000000)⟩, ⟨279, true, (8457/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [93, 17, 78], ⟨125, true, (423237/1000000)⟩⟩, ⟨.polynomial 78, [63, 33, 65], ⟨349, false, (386449/500000)⟩⟩, ⟨.polynomial 34, [25, 86, 78], ⟨359, true, (337887/1000000)⟩⟩, ⟨.polynomial 36, [91, 89, 12], ⟨138, true, (1497/5000)⟩⟩, ⟨.polynomial 39, [7], ⟨123, true, (326427/1000000)⟩⟩, ⟨.polynomial 42, [27], ⟨135, false, (873723/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 99, 105, 17, 106, 8], ⟨357, true, (152109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 100, 106, 18, 45, 43, 88], ⟨478, true, (17707/125000)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (17707/125000)⟩, ⟨357, true, (152109/1000000)⟩, ⟨135, false, (873723/1000000)⟩, ⟨123, true, (326427/1000000)⟩, ⟨138, true, (1497/5000)⟩, ⟨359, true, (337887/1000000)⟩, ⟨349, false, (386449/500000)⟩, ⟨125, true, (423237/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 100, 105, 51, 12, 32, 89], ⟨456, true, (148629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 101, 106, 52, 23, 24, 1], ⟨467, true, (67673/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 35, 56, 39, 108, 42, 87], ⟨169, true, (28893/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 4, 110, 16, 30, 100], ⟨157, true, (93039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 5, 111, 17, 110, 44, 89], ⟨179, true, (127151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [84, 99, 110, 42, 57, 46, 23], ⟨167, true, (158551/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [84, 40, 108, 42, 20, 114, 18], ⟨56, true, (18819/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [85, 41, 109, 43, 116, 36, 35], ⟨16, true, (107897/1000000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (107897/1000000)⟩, ⟨56, true, (18819/50000)⟩, ⟨167, true, (158551/1000000)⟩, ⟨179, true, (127151/1000000)⟩, ⟨157, true, (93039/1000000)⟩, ⟨169, true, (28893/125000)⟩, ⟨467, true, (67673/500000)⟩, ⟨456, true, (148629/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨16, true, (107897/1000000)⟩, ⟨56, true, (18819/50000)⟩, ⟨167, true, (158551/1000000)⟩, ⟨179, true, (127151/1000000)⟩, ⟨157, true, (93039/1000000)⟩, ⟨169, true, (28893/125000)⟩, ⟨467, true, (67673/500000)⟩, ⟨456, true, (148629/1000000)⟩, ⟨478, true, (17707/125000)⟩, ⟨357, true, (152109/1000000)⟩, ⟨135, false, (873723/1000000)⟩, ⟨123, true, (326427/1000000)⟩, ⟨138, true, (1497/5000)⟩, ⟨359, true, (337887/1000000)⟩, ⟨349, false, (386449/500000)⟩, ⟨125, true, (423237/1000000)⟩, ⟨249, true, (232701/500000)⟩, ⟨239, true, (230543/500000)⟩, ⟨234, true, (326427/1000000)⟩, ⟨25, true, (402387/1000000)⟩, ⟨568, true, (93929/500000)⟩, ⟨269, true, (257903/1000000)⟩, ⟨256, true, (37061/200000)⟩, ⟨46, true, (93941/500000)⟩, ⟨127, true, (237237/1000000)⟩, ⟨126, true, (196457/1000000)⟩, ⟨15, true, (1389/12500)⟩, ⟨14, true, (14923/100000)⟩, ⟨13, true, (3261/25000)⟩, ⟨345, true, (126277/1000000)⟩, ⟨356, true, (13907/100000)⟩, ⟨346, true, (30811/250000)⟩, ⟨236, true, (110183/1000000)⟩, ⟨248, true, (161573/500000)⟩, ⟨267, true, (145517/1000000)⟩, ⟨237, true, (351379/1000000)⟩, ⟨146, false, (14719/31250)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 24, 28, 29, 32, 33, 34, 35, 36, 37, 38, 41, 42, 44, 52, 55, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [48, 31, 71, 32, 15, 66, 60], ⟨156, true, (182889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [39, 65, 35, 33, 34, 68, 9], ⟨468, true, (137413/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [49, 6, 26, 72, 20, 31, 70], ⟨347, true, (97499/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [17, 59, 64, 0, 31, 30, 78], ⟨17, true, (10427/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 3, 69, 34, 83, 23, 82], ⟨26, true, (125931/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [42, 7, 69, 70, 16, 40], ⟨236, true, (27597/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 11, 68, 71, 72, 19], ⟨356, true, (3477/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 11, 64, 66, 30, 8, 7], ⟨67, true, (88697/500000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (88697/500000)⟩, ⟨356, true, (3477/25000)⟩, ⟨236, true, (27597/250000)⟩, ⟨26, true, (125931/1000000)⟩, ⟨17, true, (10427/100000)⟩, ⟨347, true, (97499/500000)⟩, ⟨468, true, (137413/1000000)⟩, ⟨156, true, (182889/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [50, 11, 64, 65, 26, 19, 25], ⟨237, true, (1104/3125)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [51, 12, 65, 66, 80, 34, 30], ⟨267, true, (29303/200000)⟩⟩, ⟨.polynomial 70, [43, 61], ⟨48, true, (224373/1000000)⟩⟩, ⟨.polynomial 44, [5, 33, 4], ⟨235, true, (434773/1000000)⟩⟩, ⟨.polynomial 45, [83, 81, 10], ⟨248, true, (323413/1000000)⟩⟩, ⟨.polynomial 2, [10, 74, 69], ⟨349, true, (190499/500000)⟩⟩, ⟨.polynomial 46, [23, 75, 68], ⟨359, true, (338109/1000000)⟩⟩, ⟨.polynomial 47, [80, 79, 17], ⟨137, true, (344551/1000000)⟩⟩]
def state42 : List Endpoint := [⟨137, true, (344551/1000000)⟩, ⟨359, true, (338109/1000000)⟩, ⟨349, true, (190499/500000)⟩, ⟨248, true, (323413/1000000)⟩, ⟨235, true, (434773/1000000)⟩, ⟨48, true, (224373/1000000)⟩, ⟨267, true, (29303/200000)⟩, ⟨237, true, (1104/3125)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 48, [81, 78, 21], ⟨139, true, (52143/125000)⟩⟩, ⟨.polynomial 79, [76, 74, 21], ⟨145, true, (279039/1000000)⟩⟩, ⟨.polynomial 49, [75, 74, 21], ⟨149, true, (313151/1000000)⟩⟩, ⟨.polynomial 50, [25, 75, 72], ⟨469, true, (160673/500000)⟩⟩, ⟨.polynomial 76, [97, 85, 48, 13, 30], ⟨36, true, (94633/1000000)⟩⟩, ⟨.polynomial 51, [32, 85, 12, 86, 58], ⟨236, true, (110697/1000000)⟩⟩, ⟨.polynomial 52, [51, 34, 89, 88, 62], ⟨358, true, (70977/500000)⟩⟩, ⟨.polynomial 6, [91, 85, 9, 88, 67], ⟨346, true, (123277/1000000)⟩⟩]
def state43 : List Endpoint := [⟨346, true, (123277/1000000)⟩, ⟨358, true, (70977/500000)⟩, ⟨236, true, (110697/1000000)⟩, ⟨36, true, (94633/1000000)⟩, ⟨469, true, (160673/500000)⟩, ⟨149, true, (313151/1000000)⟩, ⟨145, true, (279039/1000000)⟩, ⟨139, true, (52143/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨346, true, (123277/1000000)⟩, ⟨358, true, (70977/500000)⟩, ⟨236, true, (110697/1000000)⟩, ⟨36, true, (94633/1000000)⟩, ⟨469, true, (160673/500000)⟩, ⟨149, true, (313151/1000000)⟩, ⟨145, true, (279039/1000000)⟩, ⟨139, true, (52143/125000)⟩, ⟨137, true, (344551/1000000)⟩, ⟨359, true, (338109/1000000)⟩, ⟨248, true, (323413/1000000)⟩, ⟨235, true, (434773/1000000)⟩, ⟨48, true, (224373/1000000)⟩, ⟨267, true, (29303/200000)⟩, ⟨237, true, (1104/3125)⟩, ⟨67, true, (88697/500000)⟩, ⟨26, true, (125931/1000000)⟩, ⟨17, true, (10427/100000)⟩, ⟨468, true, (137413/1000000)⟩, ⟨56, true, (18819/50000)⟩, ⟨179, true, (127151/1000000)⟩, ⟨456, true, (148629/1000000)⟩, ⟨135, false, (873723/1000000)⟩, ⟨123, true, (326427/1000000)⟩, ⟨249, true, (232701/500000)⟩, ⟨25, true, (402387/1000000)⟩, ⟨568, true, (93929/500000)⟩, ⟨15, true, (1389/12500)⟩, ⟨146, false, (14719/31250)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 20, 22, 25, 27, 31, 34, 35, 40, 43, 44, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 7, [57, 53, 9, 56, 36], ⟨356, true, (13911/100000)⟩⟩, ⟨.polynomial 54, [64, 22, 63, 7, 29], ⟨245, true, (223489/1000000)⟩⟩, ⟨.polynomial 14, [70, 63, 69, 13, 46], ⟨357, true, (76069/500000)⟩⟩, ⟨.polynomial 80, [30, 0, 70, 60, 45], ⟨157, true, (46521/500000)⟩⟩, ⟨.polynomial 55, [61, 54, 5, 10, 37], ⟨345, true, (15793/125000)⟩⟩, ⟨.polynomial 73, [74, 12, 71, 28, 42], ⟨13, true, (26227/200000)⟩⟩, ⟨.polynomial 15, [75, 11, 72, 69, 43], ⟨14, true, (7467/50000)⟩⟩, ⟨.polynomial 16, [1, 54, 73, 64, 43], ⟨15, true, (111213/1000000)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (111213/1000000)⟩, ⟨14, true, (7467/50000)⟩, ⟨13, true, (26227/200000)⟩, ⟨345, true, (15793/125000)⟩, ⟨157, true, (46521/500000)⟩, ⟨357, true, (76069/500000)⟩, ⟨245, true, (223489/1000000)⟩, ⟨356, true, (13911/100000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 58, [31, 27, 64, 33, 10, 0, 50], ⟨126, true, (39433/200000)⟩⟩, ⟨.polynomial 59, [32, 76, 17, 34, 23, 1, 51], ⟨127, true, (237943/1000000)⟩⟩, ⟨.polynomial 60, [8, 75, 60, 26, 20, 29, 48], ⟨46, true, (188099/1000000)⟩⟩, ⟨.polynomial 74, [6, 1, 17, 25, 70, 72, 33], ⟨247, true, (40807/200000)⟩⟩, ⟨.polynomial 21, [5, 9, 61, 80, 29, 7, 34], ⟨47, true, (114951/1000000)⟩⟩, ⟨.polynomial 61, [11, 69, 34, 36, 75, 70, 45], ⟨256, true, (37127/200000)⟩⟩, ⟨.polynomial 63, [76, 21, 18, 37, 38, 70, 46], ⟨269, true, (64831/250000)⟩⟩, ⟨.polynomial 22, [40, 64, 76, 8, 82, 78, 50], ⟨27, true, (108221/500000)⟩⟩]
def state45 : List Endpoint := [⟨27, true, (108221/500000)⟩, ⟨269, true, (64831/250000)⟩, ⟨256, true, (37127/200000)⟩, ⟨47, true, (114951/1000000)⟩, ⟨247, true, (40807/200000)⟩, ⟨46, true, (188099/1000000)⟩, ⟨127, true, (237943/1000000)⟩, ⟨126, true, (39433/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 64, [66, 24, 17, 65, 74, 12, 47], ⟨178, true, (22017/125000)⟩⟩, ⟨.polynomial 75, [74, 82, 9, 71, 11, 43, 59], ⟨168, true, (113687/1000000)⟩⟩, ⟨.polynomial 65, [13, 0, 24, 72, 75, 36, 50], ⟨568, true, (188181/1000000)⟩⟩, ⟨.polynomial 26, [82, 64, 10, 67, 81, 39, 47], ⟨279, true, (169403/1000000)⟩⟩, ⟨.polynomial 27, [4, 87, 81], ⟨25, true, (201221/500000)⟩⟩, ⟨.polynomial 77, [24, 36, 76], ⟨37, true, (365027/1000000)⟩⟩, ⟨.polynomial 28, [9, 89, 73], ⟨45, true, (300951/1000000)⟩⟩, ⟨.polynomial 30, [25, 85, 23], ⟨234, true, (163487/500000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (163487/500000)⟩, ⟨45, true, (300951/1000000)⟩, ⟨37, true, (365027/1000000)⟩, ⟨25, true, (201221/500000)⟩, ⟨279, true, (169403/1000000)⟩, ⟨568, true, (188181/1000000)⟩, ⟨168, true, (113687/1000000)⟩, ⟨178, true, (22017/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 31, [26, 10, 23], ⟨235, true, (217721/500000)⟩⟩, ⟨.polynomial 67, [27, 10, 78], ⟨239, true, (463021/1000000)⟩⟩, ⟨.polynomial 68, [14, 6, 74], ⟨249, true, (233219/500000)⟩⟩, ⟨.polynomial 32, [88, 17, 23], ⟨125, true, (84797/200000)⟩⟩, ⟨.polynomial 78, [60, 35, 62], ⟨349, false, (770213/1000000)⟩⟩, ⟨.polynomial 34, [26, 81, 75], ⟨359, true, (169069/500000)⟩⟩, ⟨.polynomial 36, [86, 84, 12], ⟨138, true, (299687/1000000)⟩⟩, ⟨.polynomial 81, [82, 80, 27], ⟨145, true, (139521/500000)⟩⟩]
def state47 : List Endpoint := [⟨145, true, (139521/500000)⟩, ⟨138, true, (299687/1000000)⟩, ⟨359, true, (169069/500000)⟩, ⟨349, false, (770213/1000000)⟩, ⟨125, true, (84797/200000)⟩, ⟨249, true, (233219/500000)⟩, ⟨239, true, (463021/1000000)⟩, ⟨235, true, (217721/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [8], ⟨123, true, (163487/500000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (360479/500000)⟩⟩, ⟨.polynomial 42, [29], ⟨135, false, (109207/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [79, 96, 102, 19, 103, 10], ⟨357, true, (152229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 97, 103, 20, 48, 46, 86], ⟨478, true, (70881/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [80, 97, 102, 53, 14, 35, 87], ⟨456, true, (148673/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [81, 98, 103, 54, 25, 26, 1], ⟨467, true, (135577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 38, 58, 42, 105, 46, 86], ⟨169, true, (23237/100000)⟩⟩]
def state48 : List Endpoint := [⟨169, true, (23237/100000)⟩, ⟨467, true, (135577/1000000)⟩, ⟨456, true, (148673/1000000)⟩, ⟨478, true, (70881/500000)⟩, ⟨357, true, (152229/1000000)⟩, ⟨135, false, (109207/125000)⟩, ⟨134, false, (360479/500000)⟩, ⟨123, true, (163487/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 4, 107, 18, 32, 97], ⟨157, true, (9307/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 5, 108, 19, 107, 48, 88], ⟨179, true, (127437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 96, 107, 45, 59, 50, 25], ⟨167, true, (158907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [83, 43, 105, 45, 22, 111, 20], ⟨56, true, (188241/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [84, 44, 106, 46, 113, 38, 37], ⟨16, true, (5403/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [85, 45, 107, 47, 17, 102, 13], ⟨156, true, (73191/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [76, 101, 59, 48, 56, 104, 9], ⟨468, true, (27503/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [86, 6, 37, 108, 23, 42, 106], ⟨347, true, (2439/12500)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (2439/12500)⟩, ⟨468, true, (27503/200000)⟩, ⟨156, true, (73191/200000)⟩, ⟨16, true, (5403/50000)⟩, ⟨56, true, (188241/500000)⟩, ⟨167, true, (158907/1000000)⟩, ⟨179, true, (127437/1000000)⟩, ⟨157, true, (9307/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨347, true, (2439/12500)⟩, ⟨468, true, (27503/200000)⟩, ⟨156, true, (73191/200000)⟩, ⟨16, true, (5403/50000)⟩, ⟨56, true, (188241/500000)⟩, ⟨167, true, (158907/1000000)⟩, ⟨179, true, (127437/1000000)⟩, ⟨157, true, (9307/100000)⟩, ⟨169, true, (23237/100000)⟩, ⟨467, true, (135577/1000000)⟩, ⟨456, true, (148673/1000000)⟩, ⟨357, true, (152229/1000000)⟩, ⟨135, false, (109207/125000)⟩, ⟨134, false, (360479/500000)⟩, ⟨123, true, (163487/500000)⟩, ⟨138, true, (299687/1000000)⟩, ⟨359, true, (169069/500000)⟩, ⟨349, false, (770213/1000000)⟩, ⟨249, true, (233219/500000)⟩, ⟨239, true, (463021/1000000)⟩, ⟨234, true, (163487/500000)⟩, ⟨25, true, (201221/500000)⟩, ⟨568, true, (188181/1000000)⟩, ⟨269, true, (64831/250000)⟩, ⟨256, true, (37127/200000)⟩, ⟨46, true, (188099/1000000)⟩, ⟨126, true, (39433/200000)⟩, ⟨15, true, (111213/1000000)⟩, ⟨14, true, (7467/50000)⟩, ⟨13, true, (26227/200000)⟩, ⟨345, true, (15793/125000)⟩, ⟨356, true, (13911/100000)⟩, ⟨248, true, (323413/1000000)⟩, ⟨237, true, (1104/3125)⟩, ⟨137, false, (285519/500000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 27, 29, 33, 34, 37, 39, 40, 41, 42, 43, 47, 58, 62, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [17, 52, 56, 0, 29, 28, 70], ⟨17, true, (104407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 3, 61, 32, 75, 22, 74], ⟨26, true, (125939/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 4, 62, 33, 74, 31], ⟨36, true, (23689/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [37, 8, 62, 63, 17, 36], ⟨236, true, (110787/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [38, 9, 63, 64, 17, 57], ⟨146, false, (23549/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [45, 13, 62, 65, 66, 21], ⟨356, true, (69557/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 13, 59, 61, 31, 10, 9], ⟨67, true, (177561/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [45, 13, 59, 60, 27, 21, 26], ⟨237, true, (44263/125000)⟩⟩]
def state50 : List Endpoint := [⟨237, true, (44263/125000)⟩, ⟨67, true, (177561/1000000)⟩, ⟨356, true, (69557/500000)⟩, ⟨146, false, (23549/50000)⟩, ⟨236, true, (110787/1000000)⟩, ⟨36, true, (23689/250000)⟩, ⟨26, true, (125939/1000000)⟩, ⟨17, true, (104407/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [46, 14, 60, 61, 74, 34, 31], ⟨267, true, (7347/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [47, 15, 61, 62, 22, 49], ⟨137, false, (571013/1000000)⟩⟩, ⟨.polynomial 70, [42, 57], ⟨48, true, (112279/500000)⟩⟩, ⟨.polynomial 71, [8, 4, 70], ⟨37, true, (365317/1000000)⟩⟩, ⟨.polynomial 44, [8, 36, 6], ⟨235, true, (27221/62500)⟩⟩, ⟨.polynomial 45, [79, 77, 14], ⟨248, true, (64703/200000)⟩⟩, ⟨.polynomial 2, [14, 70, 66], ⟨349, true, (1191/3125)⟩⟩, ⟨.polynomial 46, [26, 71, 65], ⟨359, true, (338229/1000000)⟩⟩]
def state51 : List Endpoint := [⟨359, true, (338229/1000000)⟩, ⟨349, true, (1191/3125)⟩, ⟨248, true, (64703/200000)⟩, ⟨235, true, (27221/62500)⟩, ⟨37, true, (365317/1000000)⟩, ⟨48, true, (112279/500000)⟩, ⟨137, false, (571013/1000000)⟩, ⟨267, true, (7347/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 47, [76, 75, 21], ⟨137, true, (344907/1000000)⟩⟩, ⟨.polynomial 48, [77, 74, 25], ⟨139, true, (41837/100000)⟩⟩, ⟨.polynomial 79, [73, 71, 25], ⟨145, true, (27907/100000)⟩⟩, ⟨.polynomial 49, [72, 71, 25], ⟨149, true, (313437/1000000)⟩⟩, ⟨.polynomial 50, [29, 72, 69], ⟨469, true, (321577/1000000)⟩⟩, ⟨.polynomial 51, [35, 80, 13, 81, 11], ⟨236, true, (55463/500000)⟩⟩, ⟨.polynomial 52, [52, 37, 84, 83, 35], ⟨358, true, (142041/1000000)⟩⟩, ⟨.polynomial 6, [86, 80, 8, 83, 63], ⟨346, true, (61647/500000)⟩⟩]
def state52 : List Endpoint := [⟨346, true, (61647/500000)⟩, ⟨358, true, (142041/1000000)⟩, ⟨236, true, (55463/500000)⟩, ⟨469, true, (321577/1000000)⟩, ⟨149, true, (313437/1000000)⟩, ⟨145, true, (27907/100000)⟩, ⟨139, true, (41837/100000)⟩, ⟨137, true, (344907/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 7, [85, 81, 8, 84, 64], ⟨356, true, (69563/500000)⟩⟩, ⟨.polynomial 54, [92, 35, 91, 6, 20], ⟨245, true, (111779/500000)⟩⟩, ⟨.polynomial 14, [98, 91, 97, 13, 74], ⟨357, true, (152241/1000000)⟩⟩, ⟨.polynomial 80, [54, 0, 98, 88, 73], ⟨157, true, (5817/62500)⟩⟩, ⟨.polynomial 55, [89, 82, 5, 9, 65], ⟨345, true, (126379/1000000)⟩⟩, ⟨.polynomial 73, [102, 11, 99, 43, 70], ⟨13, true, (16431/125000)⟩⟩, ⟨.polynomial 15, [103, 10, 100, 97, 71], ⟨14, true, (14939/100000)⟩⟩, ⟨.polynomial 16, [1, 82, 101, 92, 71], ⟨15, true, (13907/125000)⟩⟩]
def state53 : List Endpoint := [⟨15, true, (13907/125000)⟩, ⟨14, true, (14939/100000)⟩, ⟨13, true, (16431/125000)⟩, ⟨345, true, (126379/1000000)⟩, ⟨157, true, (5817/62500)⟩, ⟨357, true, (152241/1000000)⟩, ⟨245, true, (111779/500000)⟩, ⟨356, true, (69563/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨15, true, (13907/125000)⟩, ⟨14, true, (14939/100000)⟩, ⟨13, true, (16431/125000)⟩, ⟨345, true, (126379/1000000)⟩, ⟨157, true, (5817/62500)⟩, ⟨357, true, (152241/1000000)⟩, ⟨245, true, (111779/500000)⟩, ⟨356, true, (69563/500000)⟩, ⟨346, true, (61647/500000)⟩, ⟨358, true, (142041/1000000)⟩, ⟨236, true, (55463/500000)⟩, ⟨469, true, (321577/1000000)⟩, ⟨145, true, (27907/100000)⟩, ⟨139, true, (41837/100000)⟩, ⟨137, true, (344907/1000000)⟩, ⟨248, true, (64703/200000)⟩, ⟨37, true, (365317/1000000)⟩, ⟨48, true, (112279/500000)⟩, ⟨137, false, (571013/1000000)⟩, ⟨267, true, (7347/50000)⟩, ⟨237, true, (44263/125000)⟩, ⟨146, false, (23549/50000)⟩, ⟨36, true, (23689/250000)⟩, ⟨26, true, (125939/1000000)⟩, ⟨17, true, (104407/1000000)⟩, ⟨468, true, (27503/200000)⟩, ⟨56, true, (188241/500000)⟩, ⟨179, true, (127437/1000000)⟩, ⟨456, true, (148673/1000000)⟩, ⟨135, false, (109207/125000)⟩, ⟨134, false, (360479/500000)⟩, ⟨123, true, (163487/500000)⟩, ⟨249, true, (233219/500000)⟩, ⟨25, true, (201221/500000)⟩, ⟨568, true, (188181/1000000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 20, 21, 22, 23, 24, 27, 29, 30, 31, 33, 36, 38, 42, 44, 45, 46, 50, 53, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 58, [31, 26, 60, 33, 10, 0, 46], ⟨126, true, (98739/500000)⟩⟩, ⟨.polynomial 59, [32, 72, 15, 34, 21, 1, 47], ⟨127, true, (59577/250000)⟩⟩, ⟨.polynomial 60, [8, 71, 56, 25, 17, 28, 44], ⟨46, true, (37639/200000)⟩⟩, ⟨.polynomial 74, [6, 1, 15, 23, 66, 68, 32], ⟨247, true, (204389/1000000)⟩⟩, ⟨.polynomial 21, [5, 9, 57, 76, 28, 7, 33], ⟨47, true, (115011/1000000)⟩⟩, ⟨.polynomial 61, [11, 65, 33, 36, 71, 66, 35], ⟨256, true, (185787/1000000)⟩⟩, ⟨.polynomial 63, [72, 19, 17, 37, 38, 66, 36], ⟨269, true, (259979/1000000)⟩⟩, ⟨.polynomial 22, [40, 60, 72, 8, 78, 74, 46], ⟨27, true, (216463/1000000)⟩⟩]
def state54 : List Endpoint := [⟨27, true, (216463/1000000)⟩, ⟨269, true, (259979/1000000)⟩, ⟨256, true, (185787/1000000)⟩, ⟨47, true, (115011/1000000)⟩, ⟨247, true, (204389/1000000)⟩, ⟨46, true, (37639/200000)⟩, ⟨127, true, (59577/250000)⟩, ⟨126, true, (98739/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [62, 22, 17, 61, 70, 12, 44], ⟨178, true, (4407/25000)⟩⟩, ⟨.polynomial 75, [70, 78, 9, 67, 11, 43, 55], ⟨168, true, (7113/62500)⟩⟩, ⟨.polynomial 65, [13, 0, 22, 68, 71, 35, 40], ⟨568, true, (188321/1000000)⟩⟩, ⟨.polynomial 26, [78, 60, 10, 63, 77, 38, 32], ⟨279, true, (169531/1000000)⟩⟩, ⟨.polynomial 27, [4, 83, 77], ⟨25, true, (402463/1000000)⟩⟩, ⟨.polynomial 28, [8, 84, 68], ⟨45, true, (301011/1000000)⟩⟩, ⟨.polynomial 30, [24, 80, 22], ⟨234, true, (16361/50000)⟩⟩, ⟨.polynomial 31, [25, 9, 22], ⟨235, true, (435839/1000000)⟩⟩]
def state55 : List Endpoint := [⟨235, true, (435839/1000000)⟩, ⟨234, true, (16361/50000)⟩, ⟨45, true, (301011/1000000)⟩, ⟨25, true, (402463/1000000)⟩, ⟨279, true, (169531/1000000)⟩, ⟨568, true, (188321/1000000)⟩, ⟨168, true, (7113/62500)⟩, ⟨178, true, (4407/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 67, [26, 9, 73], ⟨239, true, (92781/200000)⟩⟩, ⟨.polynomial 68, [13, 5, 69], ⟨249, true, (11673/25000)⟩⟩, ⟨.polynomial 32, [83, 16, 22], ⟨125, true, (21219/50000)⟩⟩, ⟨.polynomial 78, [49, 32, 57], ⟨349, false, (153789/200000)⟩⟩, ⟨.polynomial 34, [25, 76, 70], ⟨359, true, (338241/1000000)⟩⟩, ⟨.polynomial 36, [81, 79, 11], ⟨138, true, (9369/31250)⟩⟩, ⟨.polynomial 81, [77, 75, 26], ⟨145, true, (8721/31250)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (16361/50000)⟩⟩]
def state56 : List Endpoint := [⟨123, true, (16361/50000)⟩, ⟨145, true, (8721/31250)⟩, ⟨138, true, (9369/31250)⟩, ⟨359, true, (338241/1000000)⟩, ⟨349, false, (153789/200000)⟩, ⟨125, true, (21219/50000)⟩, ⟨249, true, (11673/25000)⟩, ⟨239, true, (92781/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 41, [1], ⟨134, false, (22529/31250)⟩⟩, ⟨.polynomial 42, [28], ⟨135, false, (873621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [74, 91, 97, 18, 98, 10], ⟨357, true, (76141/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 92, 98, 19, 44, 42, 81], ⟨478, true, (141801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 92, 97, 51, 14, 34, 82], ⟨456, true, (74347/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 93, 98, 52, 24, 25, 1], ⟨467, true, (135681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 37, 56, 52, 100, 43, 81], ⟨169, true, (46587/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [77, 4, 102, 47, 31, 92], ⟨157, true, (23271/250000)⟩⟩]
def state57 : List Endpoint := [⟨157, true, (23271/250000)⟩, ⟨169, true, (46587/200000)⟩, ⟨467, true, (135681/1000000)⟩, ⟨456, true, (74347/500000)⟩, ⟨478, true, (141801/1000000)⟩, ⟨357, true, (76141/500000)⟩, ⟨135, false, (873621/1000000)⟩, ⟨134, false, (22529/31250)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 5, 103, 48, 102, 45, 83], ⟨179, true, (127567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 91, 102, 55, 57, 47, 24], ⟨167, true, (1591/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [78, 42, 100, 44, 21, 106, 20], ⟨56, true, (23533/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [79, 43, 101, 45, 108, 37, 36], ⟨16, true, (108133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [80, 44, 102, 46, 17, 97, 13], ⟨156, true, (183027/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [72, 96, 56, 47, 52, 99, 9], ⟨468, true, (34389/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [81, 6, 36, 103, 23, 41, 101], ⟨347, true, (97589/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [19, 91, 95, 0, 41, 40, 109], ⟨17, true, (10447/100000)⟩⟩]
def state58 : List Endpoint := [⟨17, true, (10447/100000)⟩, ⟨347, true, (97589/500000)⟩, ⟨468, true, (34389/250000)⟩, ⟨156, true, (183027/500000)⟩, ⟨16, true, (108133/1000000)⟩, ⟨56, true, (23533/62500)⟩, ⟨167, true, (1591/10000)⟩, ⟨179, true, (127567/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨17, true, (10447/100000)⟩, ⟨347, true, (97589/500000)⟩, ⟨468, true, (34389/250000)⟩, ⟨156, true, (183027/500000)⟩, ⟨16, true, (108133/1000000)⟩, ⟨56, true, (23533/62500)⟩, ⟨167, true, (1591/10000)⟩, ⟨179, true, (127567/1000000)⟩, ⟨157, true, (23271/250000)⟩, ⟨169, true, (46587/200000)⟩, ⟨467, true, (135681/1000000)⟩, ⟨456, true, (74347/500000)⟩, ⟨357, true, (76141/500000)⟩, ⟨135, false, (873621/1000000)⟩, ⟨134, false, (22529/31250)⟩, ⟨123, true, (16361/50000)⟩, ⟨138, true, (9369/31250)⟩, ⟨359, true, (338241/1000000)⟩, ⟨249, true, (11673/25000)⟩, ⟨239, true, (92781/200000)⟩, ⟨234, true, (16361/50000)⟩, ⟨25, true, (402463/1000000)⟩, ⟨568, true, (188321/1000000)⟩, ⟨269, true, (259979/1000000)⟩, ⟨256, true, (185787/1000000)⟩, ⟨46, true, (37639/200000)⟩, ⟨126, true, (98739/500000)⟩, ⟨15, true, (13907/125000)⟩, ⟨13, true, (16431/125000)⟩, ⟨345, true, (126379/1000000)⟩, ⟨356, true, (69563/500000)⟩, ⟨248, true, (64703/200000)⟩, ⟨137, false, (571013/1000000)⟩, ⟨237, true, (44263/125000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 25, 27, 29, 33, 34, 37, 39, 40, 42, 43, 47, 55, 58, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 3, 59, 30, 73, 21, 72], ⟨26, true, (125943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 4, 60, 31, 72, 29], ⟨36, true, (23703/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [34, 8, 60, 61, 17, 35], ⟨236, true, (55483/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [35, 9, 61, 62, 17, 55], ⟨146, false, (470949/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [43, 13, 60, 63, 64, 21], ⟨356, true, (17391/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 13, 57, 59, 30, 10, 9], ⟨67, true, (44409/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [43, 13, 57, 58, 26, 21, 25], ⟨237, true, (354477/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [44, 14, 58, 59, 72, 33, 30], ⟨267, true, (147133/1000000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (147133/1000000)⟩, ⟨237, true, (354477/1000000)⟩, ⟨67, true, (44409/250000)⟩, ⟨356, true, (17391/125000)⟩, ⟨146, false, (470949/1000000)⟩, ⟨236, true, (55483/500000)⟩, ⟨36, true, (23703/250000)⟩, ⟨26, true, (125943/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [45, 15, 59, 60, 22, 47], ⟨137, false, (114199/200000)⟩⟩, ⟨.polynomial 70, [40, 55], ⟨48, true, (224629/1000000)⟩⟩, ⟨.polynomial 71, [8, 4, 68], ⟨37, true, (45681/125000)⟩⟩, ⟨.polynomial 44, [8, 35, 6], ⟨235, true, (435881/1000000)⟩⟩, ⟨.polynomial 45, [77, 75, 14], ⟨248, true, (80889/250000)⟩⟩, ⟨.polynomial 2, [14, 68, 64], ⟨349, true, (190589/500000)⟩⟩, ⟨.polynomial 46, [26, 69, 63], ⟨359, true, (169141/500000)⟩⟩, ⟨.polynomial 47, [74, 73, 21], ⟨137, true, (3451/10000)⟩⟩]
def state60 : List Endpoint := [⟨137, true, (3451/10000)⟩, ⟨359, true, (169141/500000)⟩, ⟨349, true, (190589/500000)⟩, ⟨248, true, (80889/250000)⟩, ⟨235, true, (435881/1000000)⟩, ⟨37, true, (45681/125000)⟩, ⟨48, true, (224629/1000000)⟩, ⟨137, false, (114199/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 48, [75, 72, 25], ⟨139, true, (83787/200000)⟩⟩, ⟨.polynomial 79, [71, 69, 25], ⟨145, true, (69771/250000)⟩⟩, ⟨.polynomial 49, [70, 69, 25], ⟨149, true, (313567/1000000)⟩⟩, ⟨.polynomial 50, [29, 70, 67], ⟨469, true, (321681/1000000)⟩⟩, ⟨.polynomial 51, [35, 78, 13, 79, 11], ⟨236, true, (11103/100000)⟩⟩, ⟨.polynomial 52, [50, 37, 82, 81, 35], ⟨358, true, (71041/500000)⟩⟩, ⟨.polynomial 6, [84, 78, 8, 81, 61], ⟨346, true, (123301/1000000)⟩⟩, ⟨.polynomial 7, [83, 79, 8, 82, 62], ⟨356, true, (139133/1000000)⟩⟩]
def state61 : List Endpoint := [⟨356, true, (139133/1000000)⟩, ⟨346, true, (123301/1000000)⟩, ⟨358, true, (71041/500000)⟩, ⟨236, true, (11103/100000)⟩, ⟨469, true, (321681/1000000)⟩, ⟨149, true, (313567/1000000)⟩, ⟨145, true, (69771/250000)⟩, ⟨139, true, (83787/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 54, [90, 35, 89, 6, 20], ⟨245, true, (559/2500)⟩⟩, ⟨.polynomial 14, [96, 89, 95, 13, 72], ⟨357, true, (4759/31250)⟩⟩, ⟨.polynomial 80, [53, 0, 96, 86, 71], ⟨157, true, (18617/200000)⟩⟩, ⟨.polynomial 55, [87, 80, 5, 9, 63], ⟨345, true, (25279/200000)⟩⟩, ⟨.polynomial 73, [100, 11, 97, 43, 68], ⟨13, true, (131591/1000000)⟩⟩, ⟨.polynomial 15, [101, 10, 98, 95, 69], ⟨14, true, (149413/1000000)⟩⟩, ⟨.polynomial 16, [1, 80, 99, 90, 69], ⟨15, true, (4451/40000)⟩⟩, ⟨.polynomial 58, [46, 36, 90, 52, 10, 0, 76], ⟨126, true, (197619/1000000)⟩⟩]
def state62 : List Endpoint := [⟨126, true, (197619/1000000)⟩, ⟨15, true, (4451/40000)⟩, ⟨14, true, (149413/1000000)⟩, ⟨13, true, (131591/1000000)⟩, ⟨345, true, (25279/200000)⟩, ⟨157, true, (18617/200000)⟩, ⟨357, true, (4759/31250)⟩, ⟨245, true, (559/2500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 59, [47, 102, 16, 53, 25, 1, 77], ⟨127, true, (238487/1000000)⟩⟩, ⟨.polynomial 60, [8, 101, 86, 32, 20, 38, 74], ⟨46, true, (188237/1000000)⟩⟩, ⟨.polynomial 74, [6, 1, 16, 27, 96, 98, 47], ⟨247, true, (25569/125000)⟩⟩, ⟨.polynomial 21, [5, 9, 87, 106, 35, 7, 48], ⟨47, true, (57519/500000)⟩⟩, ⟨.polynomial 61, [11, 95, 47, 51, 101, 96, 50], ⟨256, true, (185861/1000000)⟩⟩, ⟨.polynomial 63, [102, 20, 17, 52, 55, 96, 51], ⟨269, true, (130141/500000)⟩⟩, ⟨.polynomial 22, [59, 90, 102, 8, 108, 104, 76], ⟨27, true, (27059/125000)⟩⟩, ⟨.polynomial 64, [92, 23, 17, 91, 100, 12, 74], ⟨178, true, (35271/200000)⟩⟩]
def state63 : List Endpoint := [⟨178, true, (35271/200000)⟩, ⟨27, true, (27059/125000)⟩, ⟨269, true, (130141/500000)⟩, ⟨256, true, (185861/1000000)⟩, ⟨47, true, (57519/500000)⟩, ⟨247, true, (25569/125000)⟩, ⟨46, true, (188237/1000000)⟩, ⟨127, true, (238487/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨178, true, (35271/200000)⟩, ⟨27, true, (27059/125000)⟩, ⟨269, true, (130141/500000)⟩, ⟨256, true, (185861/1000000)⟩, ⟨47, true, (57519/500000)⟩, ⟨247, true, (25569/125000)⟩, ⟨46, true, (188237/1000000)⟩, ⟨127, true, (238487/1000000)⟩, ⟨126, true, (197619/1000000)⟩, ⟨15, true, (4451/40000)⟩, ⟨14, true, (149413/1000000)⟩, ⟨13, true, (131591/1000000)⟩, ⟨345, true, (25279/200000)⟩, ⟨157, true, (18617/200000)⟩, ⟨357, true, (4759/31250)⟩, ⟨245, true, (559/2500)⟩, ⟨356, true, (139133/1000000)⟩, ⟨346, true, (123301/1000000)⟩, ⟨236, true, (11103/100000)⟩, ⟨145, true, (69771/250000)⟩, ⟨139, true, (83787/200000)⟩, ⟨137, true, (3451/10000)⟩, ⟨248, true, (80889/250000)⟩, ⟨37, true, (45681/125000)⟩, ⟨48, true, (224629/1000000)⟩, ⟨137, false, (114199/200000)⟩, ⟨267, true, (147133/1000000)⟩, ⟨237, true, (354477/1000000)⟩, ⟨146, false, (470949/1000000)⟩, ⟨36, true, (23703/250000)⟩, ⟨26, true, (125943/1000000)⟩, ⟨17, true, (10447/100000)⟩, ⟨468, true, (34389/250000)⟩, ⟨56, true, (23533/62500)⟩, ⟨179, true, (127567/1000000)⟩, ⟨134, false, (22529/31250)⟩, ⟨568, true, (188321/1000000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 27, 29, 30, 31, 32, 33, 36, 38, 39, 40, 42, 45, 47, 54, 62, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 75, [62, 70, 9, 59, 11, 36, 47], ⟨168, true, (113861/1000000)⟩⟩, ⟨.polynomial 65, [13, 0, 20, 60, 63, 33, 36], ⟨568, true, (94191/500000)⟩⟩, ⟨.polynomial 26, [70, 52, 10, 55, 69, 36, 30], ⟨279, true, (42399/250000)⟩⟩, ⟨.polynomial 27, [4, 75, 69], ⟨25, true, (50309/125000)⟩⟩, ⟨.polynomial 28, [8, 76, 60], ⟨45, true, (150519/500000)⟩⟩, ⟨.polynomial 30, [23, 72, 22], ⟨234, true, (327331/1000000)⟩⟩, ⟨.polynomial 31, [24, 9, 22], ⟨235, true, (54503/125000)⟩⟩, ⟨.polynomial 67, [25, 9, 65], ⟨239, true, (58039/125000)⟩⟩]
def state64 : List Endpoint := [⟨239, true, (58039/125000)⟩, ⟨235, true, (54503/125000)⟩, ⟨234, true, (327331/1000000)⟩, ⟨45, true, (150519/500000)⟩, ⟨25, true, (50309/125000)⟩, ⟨279, true, (42399/250000)⟩, ⟨568, true, (94191/500000)⟩, ⟨168, true, (113861/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 68, [13, 5, 61], ⟨249, true, (116787/250000)⟩⟩, ⟨.polynomial 32, [75, 16, 22], ⟨125, true, (106143/250000)⟩⟩, ⟨.polynomial 78, [45, 30, 50], ⟨349, false, (15367/20000)⟩⟩, ⟨.polynomial 34, [25, 68, 62], ⟨359, true, (21143/62500)⟩⟩, ⟨.polynomial 36, [73, 71, 11], ⟨138, true, (299861/1000000)⟩⟩, ⟨.polynomial 81, [69, 67, 26], ⟨145, true, (55817/200000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (327331/1000000)⟩⟩, ⟨.polynomial 41, [1], ⟨134, false, (144183/200000)⟩⟩]
def state65 : List Endpoint := [⟨134, false, (144183/200000)⟩, ⟨123, true, (327331/1000000)⟩, ⟨145, true, (55817/200000)⟩, ⟨138, true, (299861/1000000)⟩, ⟨359, true, (21143/62500)⟩, ⟨349, false, (15367/20000)⟩, ⟨125, true, (106143/250000)⟩, ⟨249, true, (116787/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 42, [28], ⟨135, false, (174721/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 83, 89, 18, 90, 10], ⟨357, true, (152307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 84, 90, 19, 42, 40, 73], ⟨478, true, (17727/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 84, 89, 49, 14, 34, 74], ⟨456, true, (29741/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 85, 90, 50, 24, 25, 1], ⟨467, true, (8483/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 37, 54, 50, 92, 41, 73], ⟨169, true, (46639/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 4, 94, 45, 31, 84], ⟨157, true, (93091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 5, 95, 46, 94, 43, 75], ⟨179, true, (127627/1000000)⟩⟩]
def state66 : List Endpoint := [⟨179, true, (127627/1000000)⟩, ⟨157, true, (93091/1000000)⟩, ⟨169, true, (46639/200000)⟩, ⟨467, true, (8483/62500)⟩, ⟨456, true, (29741/200000)⟩, ⟨478, true, (17727/125000)⟩, ⟨357, true, (152307/1000000)⟩, ⟨135, false, (174721/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 83, 94, 53, 55, 45, 24], ⟨167, true, (39799/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [70, 42, 92, 43, 21, 98, 20], ⟨56, true, (376549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [71, 43, 93, 44, 100, 37, 36], ⟨16, true, (108167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [72, 44, 94, 45, 17, 89, 13], ⟨156, true, (366101/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [65, 88, 54, 46, 50, 91, 9], ⟨468, true, (68787/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [73, 6, 36, 95, 23, 41, 93], ⟨347, true, (39041/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [19, 83, 87, 0, 41, 40, 101], ⟨17, true, (104499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [14, 3, 92, 47, 106, 27, 105], ⟨26, true, (15743/125000)⟩⟩]
def state67 : List Endpoint := [⟨26, true, (15743/125000)⟩, ⟨17, true, (104499/1000000)⟩, ⟨347, true, (39041/200000)⟩, ⟨468, true, (68787/500000)⟩, ⟨156, true, (366101/1000000)⟩, ⟨16, true, (108167/1000000)⟩, ⟨56, true, (376549/1000000)⟩, ⟨167, true, (39799/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨26, true, (15743/125000)⟩, ⟨17, true, (104499/1000000)⟩, ⟨347, true, (39041/200000)⟩, ⟨468, true, (68787/500000)⟩, ⟨156, true, (366101/1000000)⟩, ⟨16, true, (108167/1000000)⟩, ⟨56, true, (376549/1000000)⟩, ⟨167, true, (39799/250000)⟩, ⟨179, true, (127627/1000000)⟩, ⟨157, true, (93091/1000000)⟩, ⟨169, true, (46639/200000)⟩, ⟨467, true, (8483/62500)⟩, ⟨456, true, (29741/200000)⟩, ⟨357, true, (152307/1000000)⟩, ⟨135, false, (174721/200000)⟩, ⟨134, false, (144183/200000)⟩, ⟨123, true, (327331/1000000)⟩, ⟨138, true, (299861/1000000)⟩, ⟨359, true, (21143/62500)⟩, ⟨249, true, (116787/250000)⟩, ⟨239, true, (58039/125000)⟩, ⟨234, true, (327331/1000000)⟩, ⟨25, true, (50309/125000)⟩, ⟨568, true, (94191/500000)⟩, ⟨269, true, (130141/500000)⟩, ⟨256, true, (185861/1000000)⟩, ⟨46, true, (188237/1000000)⟩, ⟨126, true, (197619/1000000)⟩, ⟨13, true, (131591/1000000)⟩, ⟨345, true, (25279/200000)⟩, ⟨356, true, (139133/1000000)⟩, ⟨248, true, (80889/250000)⟩, ⟨137, false, (114199/200000)⟩, ⟨237, true, (354477/1000000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 23, 24, 26, 28, 30, 34, 35, 38, 40, 43, 44, 48, 54, 57, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 4, 58, 30, 70, 28], ⟨36, true, (94837/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [33, 8, 58, 59, 17, 34], ⟨236, true, (13881/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [34, 9, 59, 60, 17, 53], ⟨146, false, (117733/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 13, 58, 61, 62, 21], ⟨356, true, (69567/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 13, 55, 57, 30, 10, 9], ⟨67, true, (17767/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [42, 13, 55, 56, 26, 21, 25], ⟨237, true, (354647/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [43, 14, 56, 57, 70, 33, 30], ⟨267, true, (147221/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [44, 15, 57, 58, 22, 46], ⟨137, false, (570987/1000000)⟩⟩]
def state68 : List Endpoint := [⟨137, false, (570987/1000000)⟩, ⟨267, true, (147221/1000000)⟩, ⟨237, true, (354647/1000000)⟩, ⟨67, true, (17767/100000)⟩, ⟨356, true, (69567/500000)⟩, ⟨146, false, (117733/250000)⟩, ⟨236, true, (13881/125000)⟩, ⟨36, true, (94837/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 70, [39, 53], ⟨48, true, (224657/1000000)⟩⟩, ⟨.polynomial 71, [8, 4, 66], ⟨37, true, (365507/1000000)⟩⟩, ⟨.polynomial 44, [8, 35, 6], ⟨235, true, (436043/1000000)⟩⟩, ⟨.polynomial 45, [75, 73, 14], ⟨248, true, (161787/500000)⟩⟩, ⟨.polynomial 2, [14, 66, 62], ⟨349, true, (76241/200000)⟩⟩, ⟨.polynomial 46, [26, 67, 61], ⟨359, true, (338307/1000000)⟩⟩, ⟨.polynomial 47, [72, 71, 21], ⟨137, true, (86299/250000)⟩⟩, ⟨.polynomial 48, [73, 70, 25], ⟨139, true, (83839/200000)⟩⟩]
def state69 : List Endpoint := [⟨139, true, (83839/200000)⟩, ⟨137, true, (86299/250000)⟩, ⟨359, true, (338307/1000000)⟩, ⟨349, true, (76241/200000)⟩, ⟨248, true, (161787/500000)⟩, ⟨235, true, (436043/1000000)⟩, ⟨37, true, (365507/1000000)⟩, ⟨48, true, (224657/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 79, [69, 67, 25], ⟨145, true, (279091/1000000)⟩⟩, ⟨.polynomial 49, [68, 67, 25], ⟨149, true, (313627/1000000)⟩⟩, ⟨.polynomial 50, [29, 68, 65], ⟨469, true, (5027/15625)⟩⟩, ⟨.polynomial 51, [35, 76, 13, 77, 11], ⟨236, true, (111077/1000000)⟩⟩, ⟨.polynomial 52, [49, 37, 80, 79, 35], ⟨358, true, (142101/1000000)⟩⟩, ⟨.polynomial 6, [82, 76, 8, 79, 60], ⟨346, true, (24661/200000)⟩⟩, ⟨.polynomial 7, [81, 77, 8, 80, 61], ⟨356, true, (139137/1000000)⟩⟩, ⟨.polynomial 54, [88, 35, 87, 6, 20], ⟨245, true, (111811/500000)⟩⟩]
def state70 : List Endpoint := [⟨245, true, (111811/500000)⟩, ⟨356, true, (139137/1000000)⟩, ⟨346, true, (24661/200000)⟩, ⟨358, true, (142101/1000000)⟩, ⟨236, true, (111077/1000000)⟩, ⟨469, true, (5027/15625)⟩, ⟨149, true, (313627/1000000)⟩, ⟨145, true, (279091/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 14, [94, 87, 93, 13, 70], ⟨357, true, (15231/100000)⟩⟩, ⟨.polynomial 55, [84, 77, 4, 8, 61], ⟨345, true, (126403/1000000)⟩⟩, ⟨.polynomial 73, [97, 10, 94, 42, 66], ⟨13, true, (16457/125000)⟩⟩, ⟨.polynomial 15, [98, 9, 95, 92, 67], ⟨14, true, (9339/62500)⟩⟩, ⟨.polynomial 16, [1, 77, 96, 87, 67], ⟨15, true, (27821/250000)⟩⟩, ⟨.polynomial 58, [45, 35, 87, 51, 9, 0, 73], ⟨126, true, (197683/1000000)⟩⟩, ⟨.polynomial 59, [46, 99, 15, 52, 24, 1, 74], ⟨127, true, (238571/1000000)⟩⟩, ⟨.polynomial 74, [5, 0, 14, 25, 92, 94, 45], ⟨247, true, (204627/1000000)⟩⟩]
def state71 : List Endpoint := [⟨247, true, (204627/1000000)⟩, ⟨127, true, (238571/1000000)⟩, ⟨126, true, (197683/1000000)⟩, ⟨15, true, (27821/250000)⟩, ⟨14, true, (9339/62500)⟩, ⟨13, true, (16457/125000)⟩, ⟨345, true, (126403/1000000)⟩, ⟨357, true, (15231/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 21, [4, 7, 83, 102, 33, 6, 46], ⟨47, true, (115051/1000000)⟩⟩, ⟨.polynomial 61, [9, 91, 45, 49, 97, 92, 48], ⟨256, true, (37179/200000)⟩⟩, ⟨.polynomial 63, [98, 18, 15, 50, 53, 92, 49], ⟨269, true, (260421/1000000)⟩⟩, ⟨.polynomial 22, [57, 86, 98, 7, 104, 100, 73], ⟨27, true, (54119/250000)⟩⟩, ⟨.polynomial 64, [88, 21, 15, 87, 96, 45, 71], ⟨178, true, (22049/125000)⟩⟩, ⟨.polynomial 75, [96, 104, 8, 93, 10, 60, 81], ⟨168, true, (22777/200000)⟩⟩, ⟨.polynomial 26, [103, 85, 8, 88, 102, 46, 35], ⟨279, true, (84813/500000)⟩⟩, ⟨.polynomial 27, [3, 108, 102], ⟨25, true, (100619/250000)⟩⟩]
def state72 : List Endpoint := [⟨25, true, (100619/250000)⟩, ⟨279, true, (84813/500000)⟩, ⟨168, true, (22777/200000)⟩, ⟨178, true, (22049/125000)⟩, ⟨27, true, (54119/250000)⟩, ⟨269, true, (260421/1000000)⟩, ⟨256, true, (37179/200000)⟩, ⟨47, true, (115051/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨25, true, (100619/250000)⟩, ⟨279, true, (84813/500000)⟩, ⟨168, true, (22777/200000)⟩, ⟨178, true, (22049/125000)⟩, ⟨27, true, (54119/250000)⟩, ⟨269, true, (260421/1000000)⟩, ⟨256, true, (37179/200000)⟩, ⟨47, true, (115051/1000000)⟩, ⟨247, true, (204627/1000000)⟩, ⟨127, true, (238571/1000000)⟩, ⟨15, true, (27821/250000)⟩, ⟨14, true, (9339/62500)⟩, ⟨13, true, (16457/125000)⟩, ⟨345, true, (126403/1000000)⟩, ⟨245, true, (111811/500000)⟩, ⟨356, true, (139137/1000000)⟩, ⟨346, true, (24661/200000)⟩, ⟨236, true, (111077/1000000)⟩, ⟨145, true, (279091/1000000)⟩, ⟨139, true, (83839/200000)⟩, ⟨137, true, (86299/250000)⟩, ⟨248, true, (161787/500000)⟩, ⟨37, true, (365507/1000000)⟩, ⟨48, true, (224657/1000000)⟩, ⟨137, false, (570987/1000000)⟩, ⟨267, true, (147221/1000000)⟩, ⟨36, true, (94837/1000000)⟩, ⟨26, true, (15743/125000)⟩, ⟨17, true, (104499/1000000)⟩, ⟨56, true, (376549/1000000)⟩, ⟨157, true, (93091/1000000)⟩, ⟨134, false, (144183/200000)⟩, ⟨237, false, (301313/500000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 25, 28, 30, 31, 32, 33, 39, 40, 41, 46, 49, 55, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 28, [7, 66, 50], ⟨45, true, (301051/1000000)⟩⟩, ⟨.polynomial 30, [18, 62, 17], ⟨234, true, (163691/500000)⟩⟩, ⟨.polynomial 31, [19, 8, 17], ⟨235, true, (436109/1000000)⟩⟩, ⟨.polynomial 67, [20, 8, 55], ⟨239, true, (232249/500000)⟩⟩, ⟨.polynomial 68, [12, 5, 51], ⟨249, true, (467253/1000000)⟩⟩, ⟨.polynomial 32, [65, 14, 35], ⟨125, true, (212331/500000)⟩⟩, ⟨.polynomial 78, [37, 25, 40], ⟨349, false, (768077/1000000)⟩⟩, ⟨.polynomial 36, [62, 60, 9], ⟨138, true, (59977/200000)⟩⟩]
def state73 : List Endpoint := [⟨138, true, (59977/200000)⟩, ⟨349, false, (768077/1000000)⟩, ⟨125, true, (212331/500000)⟩, ⟨249, true, (467253/1000000)⟩, ⟨239, true, (232249/500000)⟩, ⟨235, true, (436109/1000000)⟩, ⟨234, true, (163691/500000)⟩, ⟨45, true, (301051/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 39, [6], ⟨123, true, (163691/500000)⟩⟩, ⟨.polynomial 41, [27], ⟨134, false, (720909/1000000)⟩⟩, ⟨.polynomial 42, [23], ⟨135, false, (873597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [54, 71, 77, 15, 78, 8], ⟨357, true, (152319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [55, 72, 78, 16, 35, 33, 61], ⟨478, true, (70911/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [55, 72, 77, 40, 12, 27, 62], ⟨456, true, (148711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 73, 78, 41, 21, 22, 1], ⟨467, true, (543/4000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 30, 44, 41, 80, 34, 61], ⟨169, true, (46663/200000)⟩⟩]
def state74 : List Endpoint := [⟨169, true, (46663/200000)⟩, ⟨467, true, (543/4000)⟩, ⟨456, true, (148711/1000000)⟩, ⟨478, true, (70911/500000)⟩, ⟨357, true, (152319/1000000)⟩, ⟨135, false, (873597/1000000)⟩, ⟨134, false, (720909/1000000)⟩, ⟨123, true, (163691/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [57, 4, 82, 38, 26, 72], ⟨157, true, (46547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 5, 83, 39, 82, 36, 63], ⟨179, true, (63827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [58, 71, 82, 44, 46, 38, 21], ⟨167, true, (159241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 35, 80, 36, 19, 86, 18], ⟨56, true, (376559/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 36, 81, 37, 14, 76, 38], ⟨156, true, (366123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 75, 46, 38, 42, 78, 8], ⟨468, true, (68791/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 5, 31, 82, 20, 35, 80], ⟨347, true, (195217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [16, 70, 74, 0, 35, 34, 88], ⟨17, true, (1633/15625)⟩⟩]
def state75 : List Endpoint := [⟨17, true, (1633/15625)⟩, ⟨347, true, (195217/1000000)⟩, ⟨468, true, (68791/500000)⟩, ⟨156, true, (366123/1000000)⟩, ⟨56, true, (376559/1000000)⟩, ⟨167, true, (159241/1000000)⟩, ⟨179, true, (63827/500000)⟩, ⟨157, true, (46547/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨17, true, (1633/15625)⟩, ⟨347, true, (195217/1000000)⟩, ⟨468, true, (68791/500000)⟩, ⟨156, true, (366123/1000000)⟩, ⟨56, true, (376559/1000000)⟩, ⟨167, true, (159241/1000000)⟩, ⟨179, true, (63827/500000)⟩, ⟨157, true, (46547/500000)⟩, ⟨169, true, (46663/200000)⟩, ⟨467, true, (543/4000)⟩, ⟨456, true, (148711/1000000)⟩, ⟨357, true, (152319/1000000)⟩, ⟨135, false, (873597/1000000)⟩, ⟨134, false, (720909/1000000)⟩, ⟨123, true, (163691/500000)⟩, ⟨138, true, (59977/200000)⟩, ⟨249, true, (467253/1000000)⟩, ⟨239, true, (232249/500000)⟩, ⟨234, true, (163691/500000)⟩, ⟨25, true, (100619/250000)⟩, ⟨13, true, (16457/125000)⟩, ⟨345, true, (126403/1000000)⟩, ⟨356, true, (139137/1000000)⟩, ⟨137, false, (570987/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (466357/1000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 20, 22, 24, 36, 37, 39, 48, 57, 58, 59, 60, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 3, 43, 22, 57, 19, 56], ⟨26, true, (25189/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 4, 44, 23, 56, 21], ⟨36, true, (94849/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [25, 7, 44, 45, 15, 38], ⟨146, false, (18837/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [28, 9, 38, 39, 21, 17, 20], ⟨237, true, (14189/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [29, 10, 39, 40, 17, 31], ⟨137, false, (570983/1000000)⟩⟩, ⟨.polynomial 82, [4, 57, 52], ⟨28, true, (62389/200000)⟩⟩, ⟨.polynomial 45, [55, 53, 8], ⟨248, true, (161791/500000)⟩⟩, ⟨.polynomial 2, [8, 46, 42], ⟨349, true, (381217/1000000)⟩⟩]
def state76 : List Endpoint := [⟨349, true, (381217/1000000)⟩, ⟨248, true, (161791/500000)⟩, ⟨28, true, (62389/200000)⟩, ⟨137, false, (570983/1000000)⟩, ⟨237, true, (14189/40000)⟩, ⟨146, false, (18837/40000)⟩, ⟨36, true, (94849/1000000)⟩, ⟨26, true, (25189/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 46, [19, 47, 41], ⟨359, true, (338319/1000000)⟩⟩, ⟨.polynomial 47, [52, 51, 14], ⟨137, true, (345241/1000000)⟩⟩, ⟨.polynomial 48, [53, 50, 18], ⟨139, true, (83863/200000)⟩⟩, ⟨.polynomial 79, [49, 47, 18], ⟨145, true, (139547/500000)⟩⟩, ⟨.polynomial 49, [48, 47, 18], ⟨149, true, (156827/500000)⟩⟩, ⟨.polynomial 50, [22, 48, 45], ⟨469, true, (1287/4000)⟩⟩, ⟨.polynomial 51, [28, 56, 10, 57, 9], ⟨236, true, (111099/1000000)⟩⟩, ⟨.polynomial 52, [36, 30, 60, 59, 28], ⟨358, true, (142109/1000000)⟩⟩]
def state77 : List Endpoint := [⟨358, true, (142109/1000000)⟩, ⟨236, true, (111099/1000000)⟩, ⟨469, true, (1287/4000)⟩, ⟨149, true, (156827/500000)⟩, ⟨145, true, (139547/500000)⟩, ⟨139, true, (83863/200000)⟩, ⟨137, true, (345241/1000000)⟩, ⟨359, true, (338319/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 6, [62, 56, 8, 59, 43], ⟨346, true, (123307/1000000)⟩⟩, ⟨.polynomial 7, [61, 57, 8, 60, 44], ⟨356, true, (69569/500000)⟩⟩, ⟨.polynomial 54, [68, 28, 67, 6, 15], ⟨245, true, (13977/62500)⟩⟩, ⟨.polynomial 73, [75, 8, 72, 33, 47], ⟨13, true, (131687/1000000)⟩⟩, ⟨.polynomial 15, [76, 7, 73, 70, 48], ⟨14, true, (37357/250000)⟩⟩, ⟨.polynomial 16, [1, 55, 74, 65, 48], ⟨15, true, (13911/125000)⟩⟩, ⟨.polynomial 58, [36, 26, 65, 41, 7, 0, 52], ⟨126, true, (12357/62500)⟩⟩, ⟨.polynomial 61, [4, 66, 33, 37, 72, 67, 36], ⟨256, true, (185911/1000000)⟩⟩]
def state78 : List Endpoint := [⟨256, true, (185911/1000000)⟩, ⟨126, true, (12357/62500)⟩, ⟨15, true, (13911/125000)⟩, ⟨14, true, (37357/250000)⟩, ⟨13, true, (131687/1000000)⟩, ⟨245, true, (13977/62500)⟩, ⟨356, true, (69569/500000)⟩, ⟨346, true, (123307/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨256, true, (185911/1000000)⟩, ⟨126, true, (12357/62500)⟩, ⟨14, true, (37357/250000)⟩, ⟨356, true, (69569/500000)⟩, ⟨346, true, (123307/1000000)⟩, ⟨358, true, (142109/1000000)⟩, ⟨236, true, (111099/1000000)⟩, ⟨469, true, (1287/4000)⟩, ⟨149, true, (156827/500000)⟩, ⟨145, true, (139547/500000)⟩, ⟨139, true, (83863/200000)⟩, ⟨137, true, (345241/1000000)⟩, ⟨248, true, (161791/500000)⟩, ⟨28, true, (62389/200000)⟩, ⟨137, false, (570983/1000000)⟩, ⟨237, true, (14189/40000)⟩, ⟨146, false, (18837/40000)⟩, ⟨36, true, (94849/1000000)⟩, ⟨17, true, (1633/15625)⟩, ⟨179, true, (63827/500000)⟩, ⟨157, true, (46547/500000)⟩, ⟨134, false, (720909/1000000)⟩, ⟨123, true, (163691/500000)⟩, ⟨249, true, (467253/1000000)⟩, ⟨25, true, (100619/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (466357/1000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 24, 30, 31, 37, 38, 40, 43, 48, 50, 53, 55, 56, 57, 59, 60, 61, 64, 65, 66, 67, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 63, [40, 10, 7, 22, 23, 37, 21], ⟨269, true, (52097/200000)⟩⟩, ⟨.polynomial 22, [25, 33, 40, 3, 46, 42, 27], ⟨27, true, (216477/1000000)⟩⟩, ⟨.polynomial 64, [35, 13, 7, 34, 40, 22, 27], ⟨178, true, (176409/1000000)⟩⟩, ⟨.polynomial 26, [44, 32, 4, 34, 43, 22, 19], ⟨279, true, (4241/25000)⟩⟩, ⟨.polynomial 30, [10, 44, 8], ⟨234, true, (163703/500000)⟩⟩, ⟨.polynomial 31, [11, 5, 8], ⟨235, true, (109037/250000)⟩⟩, ⟨.polynomial 67, [12, 5, 40], ⟨239, true, (58073/125000)⟩⟩, ⟨.polynomial 83, [46, 3, 37], ⟨259, true, (8891/25000)⟩⟩]
def state79 : List Endpoint := [⟨259, true, (8891/25000)⟩, ⟨239, true, (58073/125000)⟩, ⟨235, true, (109037/250000)⟩, ⟨234, true, (163703/500000)⟩, ⟨279, true, (4241/25000)⟩, ⟨178, true, (176409/1000000)⟩, ⟨27, true, (216477/1000000)⟩, ⟨269, true, (52097/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 39, [3], ⟨123, true, (163703/500000)⟩⟩, ⟨.polynomial 41, [18], ⟨134, false, (360453/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [38, 49, 55, 8, 56, 4], ⟨357, true, (38081/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [38, 46, 54, 28, 29, 22, 8], ⟨167, true, (79631/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [26, 0, 48, 49, 3, 27], ⟨236, true, (111103/1000000)⟩⟩]
def state80 : List Endpoint := [⟨236, true, (111103/1000000)⟩, ⟨167, true, (79631/500000)⟩, ⟨357, true, (38081/250000)⟩, ⟨134, false, (360453/500000)⟩, ⟨123, true, (163703/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-62389/200000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-109037/250000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-58073/125000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-161791/500000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-8891/25000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((360453/500000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-156827/500000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-111103/1000000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-38081/250000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-52097/200000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-4241/25000),[])]
def factor17 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (62389/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((62389/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨235, true, (109037/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((109037/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (58073/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((58073/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (161791/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((161791/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (8891/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((8891/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (360453/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((360453/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (156827/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((156827/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (111103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((111103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (38081/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((38081/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (52097/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((52097/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (4241/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((4241/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((40281/200000),(17867/31250)), ((2276/15625),(202653/500000)), ((304493/500000),(868639/1000000)), ((54527/100000),(836199/1000000)), ((272581/500000),(868639/1000000)), ((54527/100000),(839857/1000000)), ((412361/1000000),(45139/62500)), ((38297/250000),(435311/1000000)), ((157021/500000),(89667/125000)), ((634343/1000000),(871811/1000000)), ((155803/200000),1), ((32057/250000),(231783/500000)), ((2276/15625),(2057/4000)), ((854997/1000000),1)]

def box0 : Box := [((79177/500000),(1797/3125)), ((8107/62500),(51349/125000)), ((74287/125000),(54711/62500)), ((533643/1000000),(21773/25000)), ((2677/5000),(54711/62500)), ((533643/1000000),(437661/500000)), ((376603/1000000),(735109/1000000)), ((14039/100000),(113471/250000)), ((28373/100000),(362221/500000)), ((626551/1000000),(220/251)), ((725981/1000000),1), ((124721/1000000),(100041/200000)), ((8107/62500),(33653/62500)), ((362979/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(79177/500000)⟩, ⟨1,1,true,(8107/62500)⟩, ⟨2,12,true,(8107/62500)⟩, ⟨3,11,true,(124721/1000000)⟩, ⟨4,1,false,(109807/250000)⟩, ⟨4,2,true,(28293/50000)⟩, ⟨5,1,false,(51349/125000)⟩, ⟨5,2,true,(74287/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmpmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((79177/500000),(1797/3125)), ((8107/62500),(51349/125000)), ((74287/125000),(54711/62500)), ((533643/1000000),(106093/125000)), ((535493/1000000),(54711/62500)), ((533643/1000000),(2129/2500)), ((376603/1000000),(735109/1000000)), ((74499/500000),(113471/250000)), ((28373/100000),(362221/500000)), ((626551/1000000),(220/251)), ((379589/500000),1), ((124721/1000000),(49911/100000)), ((8107/62500),(64967/125000)), ((847297/1000000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(49911/100000)⟩, ⟨7,12,false,(64967/125000)⟩, ⟨8,10,true,(379589/500000)⟩, ⟨9,4,true,(535493/1000000)⟩, ⟨10,3,false,(106093/125000)⟩, ⟨11,5,false,(2129/2500)⟩, ⟨11,13,true,(847297/1000000)⟩, ⟨12,7,true,(74499/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((79177/500000),(1797/3125)), ((8107/62500),(51349/125000)), ((74287/125000),(54711/62500)), ((533643/1000000),(106093/125000)), ((535493/1000000),(54711/62500)), ((533643/1000000),(2129/2500)), ((78413/200000),(729387/1000000)), ((74499/500000),(452413/1000000)), ((37419/125000),(180763/250000)), ((626643/1000000),(875279/1000000)), ((379589/500000),1), ((124721/1000000),(49911/100000)), ((8107/62500),(64967/125000)), ((847297/1000000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(875279/1000000)⟩, ⟨14,8,false,(180763/250000)⟩, ⟨15,6,true,(390197/1000000)⟩, ⟨16,8,true,(37419/125000)⟩, ⟨17,9,true,(626643/1000000)⟩, ⟨18,7,false,(452413/1000000)⟩, ⟨19,6,true,(78413/200000)⟩, ⟨20,6,false,(729387/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((90727/500000),(71647/125000)), ((134151/1000000),(51349/125000)), ((74287/125000),(13618/15625)), ((134267/250000),(106093/125000)), ((535493/1000000),(13618/15625)), ((134267/250000),(2129/2500)), ((78413/200000),(729387/1000000)), ((74499/500000),(452413/1000000)), ((37419/125000),(180763/250000)), ((626643/1000000),(875279/1000000)), ((379589/500000),1), ((124721/1000000),(49911/100000)), ((134151/1000000),(64967/125000)), ((847297/1000000),1)]
def cutGroup3 : List Cut := [⟨21,2,false,(13618/15625)⟩, ⟨22,4,false,(13618/15625)⟩, ⟨23,12,true,(134151/1000000)⟩, ⟨24,1,true,(134151/1000000)⟩, ⟨25,0,false,(71647/125000)⟩, ⟨26,3,true,(134267/250000)⟩, ⟨27,5,true,(134267/250000)⟩, ⟨0,0,true,(90727/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((90727/500000),(71647/125000)), ((5551/40000),(50871/125000)), ((603359/1000000),(871161/1000000)), ((134267/250000),(106093/125000)), ((535493/1000000),(13618/15625)), ((134267/250000),(2129/2500)), ((78413/200000),(729387/1000000)), ((74499/500000),(452413/1000000)), ((37419/125000),(180763/250000)), ((626643/1000000),(875279/1000000)), ((379589/500000),1), ((63457/500000),(236511/500000)), ((5551/40000),(64489/125000)), ((847297/1000000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(5551/40000)⟩, ⟨2,12,true,(5551/40000)⟩, ⟨3,11,true,(63457/500000)⟩, ⟨5,1,false,(50871/125000)⟩, ⟨5,2,true,(603359/1000000)⟩, ⟨6,11,false,(236511/500000)⟩, ⟨7,12,false,(64489/125000)⟩, ⟨8,2,false,(871161/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((90727/500000),(71647/125000)), ((5551/40000),(50871/125000)), ((603359/1000000),(871161/1000000)), ((134267/250000),(841759/1000000)), ((270647/500000),(13618/15625)), ((134267/250000),(422719/500000)), ((78413/200000),(729387/1000000)), ((1517/10000),(452413/1000000)), ((37419/125000),(719179/1000000)), ((626643/1000000),(436543/500000)), ((772243/1000000),1), ((63457/500000),(236511/500000)), ((5551/40000),(64489/125000)), ((425361/500000),1)]
def cutGroup5 : List Cut := [⟨8,10,true,(772243/1000000)⟩, ⟨9,4,true,(270647/500000)⟩, ⟨10,3,false,(841759/1000000)⟩, ⟨11,5,false,(422719/500000)⟩, ⟨11,13,true,(425361/500000)⟩, ⟨12,7,true,(1517/10000)⟩, ⟨13,9,false,(436543/500000)⟩, ⟨14,8,false,(719179/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((90727/500000),(71647/125000)), ((5551/40000),(50871/125000)), ((603359/1000000),(871161/1000000)), ((134267/250000),(841759/1000000)), ((270647/500000),(871161/1000000)), ((134267/250000),(422719/500000)), ((202233/500000),(72427/100000)), ((1517/10000),(440189/1000000)), ((61683/200000),(719179/1000000)), ((157517/250000),(436543/500000)), ((772243/1000000),1), ((63491/500000),(236511/500000)), ((5551/40000),(64489/125000)), ((425361/500000),1)]
def cutGroup6 : List Cut := [⟨15,6,true,(19963/50000)⟩, ⟨16,8,true,(61683/200000)⟩, ⟨17,9,true,(157517/250000)⟩, ⟨18,7,false,(440189/1000000)⟩, ⟨19,6,true,(202233/500000)⟩, ⟨20,6,false,(72427/100000)⟩, ⟨28,4,false,(871161/1000000)⟩, ⟨29,11,true,(63491/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((40281/200000),(14309/25000)), ((140063/1000000),(50871/125000)), ((603359/1000000),(86989/100000)), ((541343/1000000),(841759/1000000)), ((270647/500000),(86989/100000)), ((541343/1000000),(422719/500000)), ((202233/500000),(72427/100000)), ((1517/10000),(440189/1000000)), ((61683/200000),(719179/1000000)), ((157517/250000),(436543/500000)), ((772243/1000000),1), ((63491/500000),(236511/500000)), ((140063/1000000),(64489/125000)), ((425361/500000),1)]
def cutGroup7 : List Cut := [⟨21,2,false,(86989/100000)⟩, ⟨22,4,false,(86989/100000)⟩, ⟨23,12,true,(140063/1000000)⟩, ⟨24,1,true,(140063/1000000)⟩, ⟨25,0,false,(14309/25000)⟩, ⟨26,3,true,(541343/1000000)⟩, ⟨27,5,true,(541343/1000000)⟩, ⟨0,0,true,(40281/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((40281/200000),(14309/25000)), ((72201/500000),(202653/500000)), ((304493/500000),(86967/100000)), ((541343/1000000),(841759/1000000)), ((270647/500000),(86989/100000)), ((541343/1000000),(422719/500000)), ((202233/500000),(72427/100000)), ((1517/10000),(440189/1000000)), ((61683/200000),(719179/1000000)), ((157517/250000),(436543/500000)), ((772243/1000000),1), ((128189/1000000),(231783/500000)), ((72201/500000),(2057/4000)), ((425361/500000),1)]
def cutGroup8 : List Cut := [⟨1,1,true,(72201/500000)⟩, ⟨2,12,true,(72201/500000)⟩, ⟨3,11,true,(128189/1000000)⟩, ⟨5,1,false,(202653/500000)⟩, ⟨5,2,true,(304493/500000)⟩, ⟨6,11,false,(231783/500000)⟩, ⟨7,12,false,(2057/4000)⟩, ⟨8,2,false,(86967/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((40281/200000),(14309/25000)), ((72201/500000),(202653/500000)), ((304493/500000),(86967/100000)), ((541343/1000000),(836199/1000000)), ((272581/500000),(86989/100000)), ((541343/1000000),(839857/1000000)), ((202233/500000),(72427/100000)), ((38297/250000),(440189/1000000)), ((61683/200000),(358769/500000)), ((157517/250000),(871811/1000000)), ((155803/200000),1), ((128189/1000000),(231783/500000)), ((72201/500000),(2057/4000)), ((854997/1000000),1)]
def cutGroup9 : List Cut := [⟨8,10,true,(155803/200000)⟩, ⟨9,4,true,(272581/500000)⟩, ⟨10,3,false,(836199/1000000)⟩, ⟨11,5,false,(839857/1000000)⟩, ⟨11,13,true,(854997/1000000)⟩, ⟨12,7,true,(38297/250000)⟩, ⟨13,9,false,(871811/1000000)⟩, ⟨14,8,false,(358769/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((40281/200000),(14309/25000)), ((72201/500000),(202653/500000)), ((304493/500000),(86967/100000)), ((541343/1000000),(836199/1000000)), ((272581/500000),(86967/100000)), ((541343/1000000),(839857/1000000)), ((412361/1000000),(45139/62500)), ((38297/250000),(435311/1000000)), ((157021/500000),(89667/125000)), ((634343/1000000),(871811/1000000)), ((155803/200000),1), ((128189/1000000),(231783/500000)), ((72201/500000),(2057/4000)), ((854997/1000000),1)]
def cutGroup10 : List Cut := [⟨15,6,true,(404887/1000000)⟩, ⟨16,8,true,(157021/500000)⟩, ⟨17,9,true,(634343/1000000)⟩, ⟨18,7,false,(435311/1000000)⟩, ⟨19,6,true,(412361/1000000)⟩, ⟨30,8,false,(89667/125000)⟩, ⟨20,6,false,(45139/62500)⟩, ⟨28,4,false,(86967/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨29,11,true,(32057/250000)⟩, ⟨21,2,false,(868639/1000000)⟩, ⟨22,4,false,(868639/1000000)⟩, ⟨23,12,true,(2276/15625)⟩, ⟨24,1,true,(2276/15625)⟩, ⟨25,0,false,(17867/31250)⟩, ⟨26,3,true,(54527/100000)⟩, ⟨27,5,true,(54527/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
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
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-108836771931/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((18421896947/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-27335173369/200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-82737995461/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1597762663/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-32967447689/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-18045431471/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-92413189207/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-69723655701/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((22303477147/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((43671410889/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht11 (by rfl)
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
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((67540130997/100000000000))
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

def seeds : List Endpoint := [⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨349, false, (389221696539/500000000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨249, false, (13349/15625)⟩, ⟨248, false, (9450704879/15625000000)⟩, ⟨245, false, (31825086277/50000000000)⟩, ⟨239, false, (28919/40000)⟩, ⟨235, false, (28919/40000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨45, false, (61113286887/100000000000)⟩, ⟨38, false, (126466278123/250000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨34, false, (160291985349/200000000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨23, false, (516695773/1250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (12270129393/125000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (19679354019/125000000000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (18045431471/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (208681361031/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨245, true, (207255408733/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (27335173369/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (98148095669/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (41081397089/100000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (63156554921/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (45473/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((45473/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (45473/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((45473/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (67540130997/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((67540130997/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (868639/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((868639/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (389221696539/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((389221696539/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31050211313/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31050211313/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (100388646307/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((100388646307/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (794439463381/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((794439463381/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (13349/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((13349/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (9450704879/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((9450704879/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (31825086277/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((31825086277/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (28919/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((28919/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (28919/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((28919/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (24182038881/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((24182038881/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (61113286887/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((61113286887/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (126466278123/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((126466278123/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (868639/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((868639/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (160291985349/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((160291985349/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1085910859/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1085910859/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (20944183211/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((20944183211/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (516695773/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((516695773/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (12270129393/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-12270129393/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (19679354019/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-19679354019/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (54527/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-54527/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (131361/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-131361/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (18045431471/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-18045431471/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (208681361031/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-208681361031/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (54527/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-54527/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (207255408733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-207255408733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (27335173369/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-27335173369/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (98148095669/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-98148095669/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (41081397089/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-41081397089/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (63156554921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-63156554921/500000000000))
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
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,4,5⟩
def clause : Clause := [[(-1,[28, 458]), (1,[48, 258]), (-1,[58, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (-1,[246, 149]), (1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C37.terms (by simpa [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.1
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.2
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 64, 49], ⟨25, true, (312313/1000000)⟩⟩, ⟨.polynomial 1, [70, 60, 35], ⟨39, true, (12907/40000)⟩⟩, ⟨.polynomial 2, [51, 50, 27], ⟨125, true, (183227/500000)⟩⟩, ⟨.polynomial 3, [46, 36, 29], ⟨349, true, (171717/500000)⟩⟩, ⟨.polynomial 4, [80, 70, 79, 74, 23], ⟨13, true, (21841/200000)⟩⟩, ⟨.polynomial 5, [58, 51, 57, 52, 14], ⟨126, true, (63369/500000)⟩⟩, ⟨.polynomial 6, [74, 2, 4, 48, 23], ⟨389, true, (156997/1000000)⟩⟩, ⟨.polynomial 7, [51, 41, 3, 46, 9], ⟨346, true, (12237/100000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (12237/100000)⟩, ⟨389, true, (156997/1000000)⟩, ⟨126, true, (63369/500000)⟩, ⟨13, true, (21841/200000)⟩, ⟨349, true, (171717/500000)⟩, ⟨125, true, (183227/500000)⟩, ⟨39, true, (12907/40000)⟩, ⟨25, true, (312313/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 42, 48, 47, 10], ⟨356, true, (66989/500000)⟩⟩, ⟨.polynomial 9, [62, 38, 60, 41, 19], ⟨148, true, (40393/200000)⟩⟩, ⟨.polynomial 10, [63, 36, 60, 38, 10], ⟨247, true, (98437/500000)⟩⟩, ⟨.polynomial 11, [81, 60, 75, 69, 30], ⟨357, true, (27003/200000)⟩⟩, ⟨.polynomial 12, [87, 39, 73, 65, 17], ⟨14, true, (1543/10000)⟩⟩, ⟨.polynomial 13, [8, 37, 74, 54, 15], ⟨15, true, (55299/500000)⟩⟩, ⟨.polynomial 14, [67, 39, 11, 42, 15], ⟨127, true, (186463/1000000)⟩⟩, ⟨.polynomial 15, [87, 44, 78, 66, 21], ⟨48, true, (84347/500000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (84347/500000)⟩, ⟨127, true, (186463/1000000)⟩, ⟨15, true, (55299/500000)⟩, ⟨14, true, (1543/10000)⟩, ⟨357, true, (27003/200000)⟩, ⟨247, true, (98437/500000)⟩, ⟨148, true, (40393/200000)⟩, ⟨356, true, (66989/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 5, 52, 69, 54, 68, 29], ⟨167, true, (31417/200000)⟩⟩, ⟨.polynomial 17, [56, 67, 51, 70, 54, 69, 30], ⟨169, true, (47751/250000)⟩⟩, ⟨.polynomial 18, [63, 92, 85, 75, 88, 70, 35], ⟨256, true, (32037/250000)⟩⟩, ⟨.polynomial 19, [6, 7, 47, 89, 81, 64, 22], ⟨47, true, (112349/1000000)⟩⟩, ⟨.polynomial 20, [73, 11, 14, 65, 72, 61, 32], ⟨146, true, (213347/1000000)⟩⟩, ⟨.polynomial 21, [73, 14, 67, 17, 72, 55, 32], ⟨468, true, (50131/500000)⟩⟩, ⟨.polynomial 22, [21, 50, 71, 9, 86, 75, 23], ⟨27, true, (206947/1000000)⟩⟩, ⟨.polynomial 23, [88, 51, 46, 10, 87, 2, 24], ⟨67, true, (529/4000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (529/4000)⟩, ⟨27, true, (206947/1000000)⟩, ⟨468, true, (50131/500000)⟩, ⟨146, true, (213347/1000000)⟩, ⟨47, true, (112349/1000000)⟩, ⟨256, true, (32037/250000)⟩, ⟨169, true, (47751/250000)⟩, ⟨167, true, (31417/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 55, 94, 76, 23, 16, 36], ⟨46, true, (154761/1000000)⟩⟩, ⟨.polynomial 25, [2, 89, 74], ⟨25, true, (392947/1000000)⟩⟩, ⟨.polynomial 26, [95, 2, 62], ⟨37, true, (1273/4000)⟩⟩, ⟨.polynomial 27, [7, 91, 57], ⟨45, true, (298349/1000000)⟩⟩, ⟨.polynomial 28, [92, 4, 51], ⟨56, true, (1273/4000)⟩⟩, ⟨.polynomial 29, [86, 81, 21], ⟨234, true, (30837/100000)⟩⟩, ⟨.polynomial 30, [87, 11, 21], ⟨235, true, (177563/500000)⟩⟩, ⟨.polynomial 31, [83, 77, 9], ⟨248, true, (143131/500000)⟩⟩]
def state3 : List Endpoint := [⟨248, true, (143131/500000)⟩, ⟨235, true, (177563/500000)⟩, ⟨234, true, (30837/100000)⟩, ⟨56, true, (1273/4000)⟩, ⟨45, true, (298349/1000000)⟩, ⟨37, true, (1273/4000)⟩, ⟨25, true, (392947/1000000)⟩, ⟨46, true, (154761/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨248, true, (143131/500000)⟩, ⟨235, true, (177563/500000)⟩, ⟨234, true, (30837/100000)⟩, ⟨56, true, (1273/4000)⟩, ⟨45, true, (298349/1000000)⟩, ⟨37, true, (1273/4000)⟩, ⟨25, true, (392947/1000000)⟩, ⟨46, true, (154761/1000000)⟩, ⟨27, true, (206947/1000000)⟩, ⟨47, true, (112349/1000000)⟩, ⟨256, true, (32037/250000)⟩, ⟨169, true, (47751/250000)⟩, ⟨167, true, (31417/200000)⟩, ⟨48, true, (84347/500000)⟩, ⟨127, true, (186463/1000000)⟩, ⟨15, true, (55299/500000)⟩, ⟨14, true, (1543/10000)⟩, ⟨357, true, (27003/200000)⟩, ⟨148, true, (40393/200000)⟩, ⟨356, true, (66989/500000)⟩, ⟨346, true, (12237/100000)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨349, false, (389221696539/500000000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨249, false, (13349/15625)⟩, ⟨235, false, (28919/40000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨45, false, (61113286887/100000000000)⟩, ⟨38, false, (126466278123/250000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨23, false, (516695773/1250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨245, true, (207255408733/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (41081397089/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 71, 73, 74, 76, 77, 78, 81, 84, 85, 86, 87, 88, 89, 92, 93, 96, 101, 102, 103, 106, 107, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [57, 14, 41], ⟨125, true, (372463/1000000)⟩⟩, ⟨.polynomial 33, [18, 48, 40], ⟨359, true, (64203/200000)⟩⟩, ⟨.polynomial 34, [53, 52, 14], ⟨137, true, (68617/200000)⟩⟩, ⟨.polynomial 35, [54, 51, 14], ⟨139, true, (94251/250000)⟩⟩, ⟨.polynomial 36, [6], ⟨123, true, (30837/100000)⟩⟩, ⟨.polynomial 37, [20], ⟨13, true, (55299/500000)⟩⟩, ⟨.polynomial 38, [52], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 39, [59], ⟨345, false, (153/500)⟩⟩]
def state4 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (55299/500000)⟩, ⟨123, true, (30837/100000)⟩, ⟨139, true, (94251/250000)⟩, ⟨137, true, (68617/200000)⟩, ⟨359, true, (64203/200000)⟩, ⟨125, true, (372463/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [44, 65, 74, 16, 45, 38], ⟨237, false, (579691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [45, 66, 75, 17, 78, 11, 64], ⟨347, true, (1947/10000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [46, 67, 76, 18, 78, 11], ⟨357, true, (72789/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [47, 68, 77, 19, 5, 6, 35], ⟨137, false, (113887/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [48, 69, 78, 20, 25, 12, 56], ⟨478, true, (1629/12500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [48, 69, 77, 83, 17, 73, 57], ⟨456, true, (7323/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 33, 17, 81, 79, 10, 54], ⟨169, true, (49263/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 4, 81, 20, 80, 11, 55], ⟨179, true, (61703/500000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (61703/500000)⟩, ⟨169, true, (49263/250000)⟩, ⟨456, true, (7323/50000)⟩, ⟨478, true, (1629/12500)⟩, ⟨137, false, (113887/200000)⟩, ⟨357, true, (72789/500000)⟩, ⟨347, true, (1947/10000)⟩, ⟨237, false, (579691/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 65, 80, 83, 32, 70, 34], ⟨146, true, (11747/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 66, 81, 84, 26, 7, 4], ⟨467, true, (16349/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [50, 63, 84, 27, 88, 76, 28], ⟨267, true, (99461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 39, 77, 82, 25, 87, 23], ⟨56, true, (378361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [51, 40, 78, 83, 91, 14, 36], ⟨16, true, (105137/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [52, 41, 79, 84, 20, 73, 67], ⟨156, true, (361759/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [13, 72, 3, 85, 22, 75, 9], ⟨468, true, (16249/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [51, 64, 37, 80, 25, 78, 77], ⟨347, true, (25067/125000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (25067/125000)⟩, ⟨468, true, (16249/125000)⟩, ⟨156, true, (361759/1000000)⟩, ⟨16, true, (105137/1000000)⟩, ⟨56, true, (378361/1000000)⟩, ⟨267, true, (99461/1000000)⟩, ⟨467, true, (16349/125000)⟩, ⟨146, true, (11747/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [17, 7, 75, 44, 49, 45], ⟨469, false, (623093/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [49, 3, 76, 44, 97, 31, 96], ⟨26, true, (125113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 67, 23, 15, 98, 32, 97], ⟨27, true, (211469/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [15, 39, 77, 78, 22, 89], ⟨236, true, (95929/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [16, 40, 78, 79, 21, 71], ⟨146, false, (94061/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [52, 14, 77, 80, 81, 27], ⟨356, true, (139763/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 71, 73, 75, 37, 10, 9], ⟨67, true, (42791/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 72, 74, 76, 33, 32, 26], ⟨237, true, (79483/250000)⟩⟩]
def state7 : List Endpoint := [⟨237, true, (79483/250000)⟩, ⟨67, true, (42791/250000)⟩, ⟨356, true, (139763/1000000)⟩, ⟨146, false, (94061/200000)⟩, ⟨236, true, (95929/1000000)⟩, ⟨27, true, (211469/1000000)⟩, ⟨26, true, (125113/1000000)⟩, ⟨469, false, (623093/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨237, true, (79483/250000)⟩, ⟨67, true, (42791/250000)⟩, ⟨356, true, (139763/1000000)⟩, ⟨146, false, (94061/200000)⟩, ⟨236, true, (95929/1000000)⟩, ⟨27, true, (211469/1000000)⟩, ⟨26, true, (125113/1000000)⟩, ⟨469, false, (623093/1000000)⟩, ⟨347, true, (25067/125000)⟩, ⟨468, true, (16249/125000)⟩, ⟨16, true, (105137/1000000)⟩, ⟨56, true, (378361/1000000)⟩, ⟨467, true, (16349/125000)⟩, ⟨179, true, (61703/500000)⟩, ⟨169, true, (49263/250000)⟩, ⟨456, true, (7323/50000)⟩, ⟨357, true, (72789/500000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (30837/100000)⟩, ⟨137, true, (68617/200000)⟩, ⟨45, true, (298349/1000000)⟩, ⟨256, true, (32037/250000)⟩, ⟨14, true, (1543/10000)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨249, false, (13349/15625)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨45, false, (61113286887/100000000000)⟩, ⟨38, false, (126466278123/250000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (41081397089/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 21, 23, 24, 25, 27, 29, 36, 42, 48, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 96, 97, 98, 99, 100, 101, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [25, 13, 43, 44, 19, 27], ⟨137, false, (282109/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 40, 44, 13, 25, 11, 64], ⟨17, true, (2599/25000)⟩⟩, ⟨.polynomial 0, [7, 66, 60], ⟨25, true, (397469/1000000)⟩⟩, ⟨.polynomial 40, [68, 4, 54], ⟨37, true, (89291/250000)⟩⟩, ⟨.polynomial 41, [8, 27, 6], ⟨235, true, (1137/3125)⟩⟩, ⟨.polynomial 42, [64, 62, 14], ⟨248, true, (39499/125000)⟩⟩, ⟨.polynomial 3, [14, 54, 49], ⟨349, true, (48317/125000)⟩⟩, ⟨.polynomial 43, [23, 55, 47], ⟨359, true, (165789/500000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (165789/500000)⟩, ⟨349, true, (48317/125000)⟩, ⟨248, true, (39499/125000)⟩, ⟨235, true, (1137/3125)⟩, ⟨37, true, (89291/250000)⟩, ⟨25, true, (397469/1000000)⟩, ⟨17, true, (2599/25000)⟩, ⟨137, false, (282109/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [60, 57, 22], ⟨139, true, (95763/250000)⟩⟩, ⟨.polynomial 45, [53, 52, 22], ⟨149, true, (154703/500000)⟩⟩, ⟨.polynomial 46, [22, 53, 49], ⟨469, true, (39599/125000)⟩⟩, ⟨.polynomial 47, [31, 62, 11, 63, 10], ⟨236, true, (103233/1000000)⟩⟩, ⟨.polynomial 7, [67, 61, 5, 64, 39], ⟨346, true, (25661/200000)⟩⟩, ⟨.polynomial 8, [66, 62, 5, 65, 40], ⟨356, true, (141217/1000000)⟩⟩, ⟨.polynomial 48, [81, 59, 36, 68, 32], ⟨48, true, (215529/1000000)⟩⟩, ⟨.polynomial 49, [75, 30, 74, 62, 18], ⟨245, true, (8999/40000)⟩⟩]
def state9 : List Endpoint := [⟨245, true, (8999/40000)⟩, ⟨48, true, (215529/1000000)⟩, ⟨356, true, (141217/1000000)⟩, ⟨346, true, (25661/200000)⟩, ⟨236, true, (103233/1000000)⟩, ⟨469, true, (39599/125000)⟩, ⟨149, true, (154703/500000)⟩, ⟨139, true, (95763/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [76, 5, 75, 6, 19], ⟨249, true, (42847/100000)⟩⟩, ⟨.polynomial 10, [77, 60, 0, 61, 42], ⟨247, true, (99573/500000)⟩⟩, ⟨.polynomial 11, [84, 76, 82, 13, 56], ⟨357, true, (146787/1000000)⟩⟩, ⟨.polynomial 51, [87, 10, 82, 39, 48], ⟨13, true, (129431/1000000)⟩⟩, ⟨.polynomial 12, [88, 10, 83, 80, 49], ⟨14, true, (19999/125000)⟩⟩, ⟨.polynomial 13, [1, 62, 84, 74, 48], ⟨15, true, (113383/1000000)⟩⟩, ⟨.polynomial 52, [42, 33, 74, 19, 10, 0, 58], ⟨126, true, (190349/1000000)⟩⟩, ⟨.polynomial 53, [43, 87, 44, 20, 23, 1, 59], ⟨127, true, (115751/500000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (115751/500000)⟩, ⟨126, true, (190349/1000000)⟩, ⟨15, true, (113383/1000000)⟩, ⟨14, true, (19999/125000)⟩, ⟨13, true, (129431/1000000)⟩, ⟨357, true, (146787/1000000)⟩, ⟨247, true, (99573/500000)⟩, ⟨249, true, (42847/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [8, 86, 69, 30, 18, 35, 54], ⟨46, true, (18941/100000)⟩⟩, ⟨.polynomial 16, [77, 7, 76, 85, 46, 84, 58], ⟨167, true, (167293/1000000)⟩⟩, ⟨.polynomial 17, [78, 9, 75, 86, 17, 85, 59], ⟨169, true, (208719/1000000)⟩⟩, ⟨.polynomial 19, [6, 8, 71, 93, 25, 83, 55], ⟨47, true, (5853/50000)⟩⟩, ⟨.polynomial 55, [12, 80, 43, 48, 87, 81, 47], ⟨256, true, (22647/125000)⟩⟩, ⟨.polynomial 56, [88, 50, 41, 49, 11, 81, 48], ⟨267, true, (3147/25000)⟩⟩, ⟨.polynomial 57, [89, 21, 19, 50, 13, 82, 49], ⟨269, true, (240167/1000000)⟩⟩, ⟨.polynomial 22, [28, 75, 89, 10, 95, 91, 57], ⟨27, true, (225527/1000000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (225527/1000000)⟩, ⟨269, true, (240167/1000000)⟩, ⟨267, true, (3147/25000)⟩, ⟨256, true, (22647/125000)⟩, ⟨47, true, (5853/50000)⟩, ⟨169, true, (208719/1000000)⟩, ⟨167, true, (167293/1000000)⟩, ⟨46, true, (18941/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [92, 71, 9, 75, 91, 45, 35], ⟨279, true, (169867/1000000)⟩⟩, ⟨.polynomial 25, [1, 97, 91], ⟨25, true, (411527/1000000)⟩⟩, ⟨.polynomial 27, [6, 98, 80], ⟨45, true, (15153/50000)⟩⟩, ⟨.polynomial 29, [23, 94, 22], ⟨234, true, (162269/500000)⟩⟩, ⟨.polynomial 30, [24, 7, 22], ⟨235, true, (212813/500000)⟩⟩, ⟨.polynomial 59, [25, 7, 88], ⟨237, true, (322113/1000000)⟩⟩, ⟨.polynomial 60, [26, 7, 87], ⟨239, true, (1091/2500)⟩⟩, ⟨.polynomial 61, [21, 6, 82], ⟨249, true, (462013/1000000)⟩⟩]
def state12 : List Endpoint := [⟨249, true, (462013/1000000)⟩, ⟨239, true, (1091/2500)⟩, ⟨237, true, (322113/1000000)⟩, ⟨235, true, (212813/500000)⟩, ⟨234, true, (162269/500000)⟩, ⟨45, true, (15153/50000)⟩, ⟨25, true, (411527/1000000)⟩, ⟨279, true, (169867/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 32, [98, 16, 82], ⟨125, true, (208751/500000)⟩⟩, ⟨.polynomial 33, [22, 89, 81], ⟨359, true, (332787/1000000)⟩⟩, ⟨.polynomial 34, [94, 93, 16], ⟨137, true, (353293/1000000)⟩⟩, ⟨.polynomial 35, [95, 92, 16], ⟨139, true, (394719/1000000)⟩⟩, ⟨.polynomial 36, [8], ⟨123, true, (162269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 103, 109, 13, 111, 8], ⟨357, true, (155361/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [84, 104, 110, 14, 31, 40, 91], ⟨478, true, (28189/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [84, 104, 109, 53, 12, 31, 92], ⟨456, true, (37553/250000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (37553/250000)⟩, ⟨478, true, (28189/200000)⟩, ⟨357, true, (155361/1000000)⟩, ⟨123, true, (162269/500000)⟩, ⟨139, true, (394719/1000000)⟩, ⟨137, true, (353293/1000000)⟩, ⟨359, true, (332787/1000000)⟩, ⟨125, true, (208751/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨456, true, (37553/250000)⟩, ⟨478, true, (28189/200000)⟩, ⟨357, true, (155361/1000000)⟩, ⟨123, true, (162269/500000)⟩, ⟨139, true, (394719/1000000)⟩, ⟨137, true, (353293/1000000)⟩, ⟨359, true, (332787/1000000)⟩, ⟨125, true, (208751/500000)⟩, ⟨249, true, (462013/1000000)⟩, ⟨239, true, (1091/2500)⟩, ⟨237, true, (322113/1000000)⟩, ⟨234, true, (162269/500000)⟩, ⟨45, true, (15153/50000)⟩, ⟨25, true, (411527/1000000)⟩, ⟨279, true, (169867/1000000)⟩, ⟨269, true, (240167/1000000)⟩, ⟨267, true, (3147/25000)⟩, ⟨256, true, (22647/125000)⟩, ⟨47, true, (5853/50000)⟩, ⟨167, true, (167293/1000000)⟩, ⟨46, true, (18941/100000)⟩, ⟨127, true, (115751/500000)⟩, ⟨126, true, (190349/1000000)⟩, ⟨15, true, (113383/1000000)⟩, ⟨14, true, (19999/125000)⟩, ⟨13, true, (129431/1000000)⟩, ⟨247, true, (99573/500000)⟩, ⟨356, true, (141217/1000000)⟩, ⟨346, true, (25661/200000)⟩, ⟨236, true, (103233/1000000)⟩, ⟨149, true, (154703/500000)⟩, ⟨248, true, (39499/125000)⟩, ⟨37, true, (89291/250000)⟩, ⟨137, false, (282109/500000)⟩, ⟨347, true, (25067/125000)⟩, ⟨56, true, (378361/1000000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨249, false, (13349/15625)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨45, false, (61113286887/100000000000)⟩, ⟨38, false, (126466278123/250000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 34, 35, 36, 38, 42, 44, 47, 56, 59, 65, 66, 67, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 27, 35, 78, 76, 4, 55], ⟨169, true, (112211/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [51, 3, 78, 33, 24, 67], ⟨157, true, (94581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 65, 77, 80, 20, 36, 3], ⟨467, true, (136797/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 62, 80, 21, 79, 33, 58], ⟨179, true, (125931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 32, 76, 33, 17, 83, 16], ⟨56, true, (386219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [52, 33, 77, 34, 85, 30, 29], ⟨16, true, (110043/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [53, 34, 78, 35, 13, 72, 66], ⟨156, true, (74447/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [43, 71, 23, 36, 38, 74, 8], ⟨468, true, (4291/31250)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (4291/31250)⟩, ⟨156, true, (74447/200000)⟩, ⟨16, true, (110043/1000000)⟩, ⟨56, true, (386219/1000000)⟩, ⟨179, true, (125931/1000000)⟩, ⟨467, true, (136797/1000000)⟩, ⟨157, true, (94581/1000000)⟩, ⟨169, true, (112211/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 64, 22, 34, 88, 32, 84], ⟨17, true, (106319/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 7, 30, 80, 20, 78, 77], ⟨347, true, (202813/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [52, 3, 75, 37, 91, 23, 90], ⟨26, true, (63551/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [44, 30, 75, 76, 14, 21], ⟨236, true, (106587/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [45, 31, 76, 77, 50, 69], ⟨146, false, (467987/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [54, 12, 75, 78, 79, 19], ⟨356, true, (17673/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 12, 71, 73, 34, 9, 8], ⟨67, true, (183033/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [54, 11, 71, 72, 26, 18, 24], ⟨237, true, (69483/200000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (69483/200000)⟩, ⟨67, true, (183033/1000000)⟩, ⟨356, true, (17673/125000)⟩, ⟨146, false, (467987/1000000)⟩, ⟨236, true, (106587/1000000)⟩, ⟨26, true, (63551/500000)⟩, ⟨347, true, (202813/1000000)⟩, ⟨17, true, (106319/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [55, 12, 72, 73, 89, 24], ⟨247, true, (103003/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [56, 13, 73, 74, 89, 39, 32], ⟨267, true, (143007/1000000)⟩⟩, ⟨.polynomial 62, [49, 69], ⟨48, true, (44201/200000)⟩⟩, ⟨.polynomial 41, [7, 36, 5], ⟨235, true, (429147/1000000)⟩⟩, ⟨.polynomial 42, [92, 90, 12], ⟨248, true, (20207/62500)⟩⟩, ⟨.polynomial 63, [4, 35, 77], ⟨249, true, (468873/1000000)⟩⟩, ⟨.polynomial 3, [12, 83, 78], ⟨349, true, (388813/1000000)⟩⟩, ⟨.polynomial 43, [25, 84, 77], ⟨359, true, (341361/1000000)⟩⟩]
def state16 : List Endpoint := [⟨359, true, (341361/1000000)⟩, ⟨349, true, (388813/1000000)⟩, ⟨249, true, (468873/1000000)⟩, ⟨248, true, (20207/62500)⟩, ⟨235, true, (429147/1000000)⟩, ⟨48, true, (44201/200000)⟩, ⟨267, true, (143007/1000000)⟩, ⟨247, true, (103003/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨359, true, (341361/1000000)⟩, ⟨349, true, (388813/1000000)⟩, ⟨249, true, (468873/1000000)⟩, ⟨248, true, (20207/62500)⟩, ⟨235, true, (429147/1000000)⟩, ⟨48, true, (44201/200000)⟩, ⟨267, true, (143007/1000000)⟩, ⟨237, true, (69483/200000)⟩, ⟨67, true, (183033/1000000)⟩, ⟨356, true, (17673/125000)⟩, ⟨146, false, (467987/1000000)⟩, ⟨26, true, (63551/500000)⟩, ⟨17, true, (106319/1000000)⟩, ⟨56, true, (386219/1000000)⟩, ⟨179, true, (125931/1000000)⟩, ⟨467, true, (136797/1000000)⟩, ⟨157, true, (94581/1000000)⟩, ⟨169, true, (112211/500000)⟩, ⟨456, true, (37553/250000)⟩, ⟨123, true, (162269/500000)⟩, ⟨137, true, (353293/1000000)⟩, ⟨25, true, (411527/1000000)⟩, ⟨15, true, (113383/1000000)⟩, ⟨13, true, (129431/1000000)⟩, ⟨137, false, (282109/500000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨249, false, (13349/15625)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 15, 19, 20, 21, 22, 23, 24, 27, 29, 37, 47, 49, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [50, 48, 17], ⟨139, true, (205211/500000)⟩⟩, ⟨.polynomial 64, [47, 45, 17], ⟨145, true, (280581/1000000)⟩⟩, ⟨.polynomial 45, [46, 45, 16], ⟨149, true, (311931/1000000)⟩⟩, ⟨.polynomial 46, [18, 46, 43], ⟨469, true, (322797/1000000)⟩⟩, ⟨.polynomial 65, [67, 54, 27, 13, 35], ⟨36, true, (95369/1000000)⟩⟩, ⟨.polynomial 47, [24, 54, 12, 55, 29], ⟨236, true, (110757/1000000)⟩⟩, ⟨.polynomial 7, [59, 54, 7, 56, 36], ⟨346, true, (128619/1000000)⟩⟩, ⟨.polynomial 8, [58, 55, 7, 57, 37], ⟨356, true, (35641/250000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (35641/250000)⟩, ⟨346, true, (128619/1000000)⟩, ⟨236, true, (110757/1000000)⟩, ⟨36, true, (95369/1000000)⟩, ⟨469, true, (322797/1000000)⟩, ⟨149, true, (311931/1000000)⟩, ⟨145, true, (280581/1000000)⟩, ⟨139, true, (205211/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [66, 26, 65, 6, 18], ⟨245, true, (9231/40000)⟩⟩, ⟨.polynomial 10, [67, 52, 11, 53, 37], ⟨247, true, (207409/1000000)⟩⟩, ⟨.polynomial 11, [73, 66, 72, 14, 49], ⟨357, true, (155849/1000000)⟩⟩, ⟨.polynomial 66, [33, 0, 73, 62, 48], ⟨157, true, (18929/200000)⟩⟩, ⟨.polynomial 51, [76, 11, 73, 31, 44], ⟨13, true, (68791/500000)⟩⟩, ⟨.polynomial 12, [77, 10, 74, 71, 45], ⟨14, true, (32093/200000)⟩⟩, ⟨.polynomial 13, [1, 56, 75, 65, 44], ⟨15, true, (22901/200000)⟩⟩, ⟨.polynomial 52, [34, 28, 65, 36, 9, 0, 52], ⟨126, true, (202957/1000000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (202957/1000000)⟩, ⟨15, true, (22901/200000)⟩, ⟨14, true, (32093/200000)⟩, ⟨13, true, (68791/500000)⟩, ⟨157, true, (18929/200000)⟩, ⟨357, true, (155849/1000000)⟩, ⟨247, true, (207409/1000000)⟩, ⟨245, true, (9231/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 53, [35, 78, 36, 37, 23, 1, 53], ⟨127, true, (247919/1000000)⟩⟩, ⟨.polynomial 54, [8, 77, 62, 28, 20, 30, 50], ⟨46, true, (49231/250000)⟩⟩, ⟨.polynomial 16, [68, 8, 67, 76, 38, 75, 54], ⟨167, true, (34027/200000)⟩⟩, ⟨.polynomial 67, [73, 2, 17, 26, 72, 75, 50], ⟨247, true, (208089/1000000)⟩⟩, ⟨.polynomial 19, [6, 9, 64, 83, 32, 74, 51], ⟨47, true, (11917/100000)⟩⟩, ⟨.polynomial 55, [12, 71, 39, 40, 78, 72, 48], ⟨256, true, (93449/500000)⟩⟩, ⟨.polynomial 57, [79, 21, 18, 41, 24, 72, 49], ⟨269, true, (64679/250000)⟩⟩, ⟨.polynomial 22, [44, 67, 79, 9, 85, 81, 52], ⟨27, true, (228499/1000000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (228499/1000000)⟩, ⟨269, true, (64679/250000)⟩, ⟨256, true, (93449/500000)⟩, ⟨47, true, (11917/100000)⟩, ⟨247, true, (208089/1000000)⟩, ⟨167, true, (34027/200000)⟩, ⟨46, true, (49231/250000)⟩, ⟨127, true, (247919/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [82, 64, 8, 67, 81, 38, 34], ⟨279, true, (34743/200000)⟩⟩, ⟨.polynomial 25, [1, 87, 81], ⟨25, true, (414499/1000000)⟩⟩, ⟨.polynomial 26, [21, 34, 75], ⟨37, true, (185701/500000)⟩⟩, ⟨.polynomial 27, [6, 89, 73], ⟨45, true, (30517/100000)⟩⟩, ⟨.polynomial 29, [22, 85, 21], ⟨234, true, (41547/125000)⟩⟩, ⟨.polynomial 30, [23, 7, 21], ⟨235, true, (440219/1000000)⟩⟩, ⟨.polynomial 60, [24, 7, 78], ⟨239, true, (462473/1000000)⟩⟩, ⟨.polynomial 61, [11, 6, 74], ⟨249, true, (118701/250000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (118701/250000)⟩, ⟨239, true, (462473/1000000)⟩, ⟨235, true, (440219/1000000)⟩, ⟨234, true, (41547/125000)⟩, ⟨45, true, (30517/100000)⟩, ⟨37, true, (185701/500000)⟩, ⟨25, true, (414499/1000000)⟩, ⟨279, true, (34743/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [88, 15, 20], ⟨125, true, (108891/250000)⟩⟩, ⟨.polynomial 33, [22, 80, 74], ⟨359, true, (341849/1000000)⟩⟩, ⟨.polynomial 34, [84, 83, 15], ⟨137, true, (71227/200000)⟩⟩, ⟨.polynomial 68, [81, 79, 23], ⟨145, true, (56129/200000)⟩⟩, ⟨.polynomial 36, [7], ⟨123, true, (41547/125000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (143871/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 94, 100, 14, 101, 8], ⟨357, true, (78693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [78, 95, 101, 15, 26, 2, 70], ⟨137, false, (14059/25000)⟩⟩]
def state21 : List Endpoint := [⟨137, false, (14059/25000)⟩, ⟨357, true, (78693/500000)⟩, ⟨134, false, (143871/200000)⟩, ⟨123, true, (41547/125000)⟩, ⟨145, true, (56129/200000)⟩, ⟨137, true, (71227/200000)⟩, ⟨359, true, (341849/1000000)⟩, ⟨125, true, (108891/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [79, 96, 102, 16, 45, 43, 85], ⟨478, true, (446/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [79, 96, 101, 52, 13, 32, 86], ⟨456, true, (30307/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 97, 102, 53, 21, 22, 1], ⟨467, true, (139427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 35, 56, 38, 104, 42, 85], ⟨169, true, (234133/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 5, 106, 17, 29, 95], ⟨157, true, (95049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 6, 107, 18, 106, 44, 87], ⟨179, true, (15873/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [82, 39, 103, 40, 20, 109, 18], ⟨56, true, (97061/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [83, 40, 104, 41, 111, 34, 33], ⟨16, true, (56109/500000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (56109/500000)⟩, ⟨56, true, (97061/250000)⟩, ⟨179, true, (15873/125000)⟩, ⟨157, true, (95049/1000000)⟩, ⟨169, true, (234133/1000000)⟩, ⟨467, true, (139427/1000000)⟩, ⟨456, true, (30307/200000)⟩, ⟨478, true, (446/3125)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨16, true, (56109/500000)⟩, ⟨56, true, (97061/250000)⟩, ⟨179, true, (15873/125000)⟩, ⟨157, true, (95049/1000000)⟩, ⟨169, true, (234133/1000000)⟩, ⟨467, true, (139427/1000000)⟩, ⟨456, true, (30307/200000)⟩, ⟨478, true, (446/3125)⟩, ⟨137, false, (14059/25000)⟩, ⟨357, true, (78693/500000)⟩, ⟨134, false, (143871/200000)⟩, ⟨123, true, (41547/125000)⟩, ⟨145, true, (56129/200000)⟩, ⟨137, true, (71227/200000)⟩, ⟨359, true, (341849/1000000)⟩, ⟨125, true, (108891/250000)⟩, ⟨249, true, (118701/250000)⟩, ⟨239, true, (462473/1000000)⟩, ⟨234, true, (41547/125000)⟩, ⟨25, true, (414499/1000000)⟩, ⟨279, true, (34743/200000)⟩, ⟨269, true, (64679/250000)⟩, ⟨256, true, (93449/500000)⟩, ⟨247, true, (208089/1000000)⟩, ⟨167, true, (34027/200000)⟩, ⟨46, true, (49231/250000)⟩, ⟨127, true, (247919/1000000)⟩, ⟨126, true, (202957/1000000)⟩, ⟨15, true, (22901/200000)⟩, ⟨14, true, (32093/200000)⟩, ⟨13, true, (68791/500000)⟩, ⟨356, true, (35641/250000)⟩, ⟨346, true, (128619/1000000)⟩, ⟨236, true, (110757/1000000)⟩, ⟨248, true, (20207/62500)⟩, ⟨267, true, (143007/1000000)⟩, ⟨237, true, (69483/200000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨249, false, (13349/15625)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 40, 41, 42, 51, 54, 55, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 32, 68, 33, 15, 62, 12], ⟨156, true, (377191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [38, 61, 36, 34, 35, 64, 8], ⟨468, true, (17431/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 56, 22, 25, 77, 31, 74], ⟨17, true, (106717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [48, 6, 29, 70, 21, 68, 67], ⟨347, true, (25483/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [46, 3, 65, 35, 80, 23, 79], ⟨26, true, (6371/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 29, 65, 66, 16, 41], ⟨236, true, (5621/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 30, 66, 67, 16, 61], ⟨146, false, (9321/20000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 11, 66, 68, 69, 21], ⟨356, true, (17829/125000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (17829/125000)⟩, ⟨146, false, (9321/20000)⟩, ⟨236, true, (5621/50000)⟩, ⟨26, true, (6371/50000)⟩, ⟨347, true, (25483/125000)⟩, ⟨17, true, (106717/1000000)⟩, ⟨468, true, (17431/125000)⟩, ⟨156, true, (377191/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 11, 63, 65, 33, 9, 8], ⟨67, true, (1491/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [48, 11, 63, 64, 27, 20, 26], ⟨237, true, (358983/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [49, 12, 64, 65, 79, 26], ⟨247, true, (104311/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [50, 13, 65, 66, 79, 38, 32], ⟨267, true, (149379/1000000)⟩⟩, ⟨.polynomial 62, [46, 61], ⟨48, true, (1809/8000)⟩⟩, ⟨.polynomial 41, [7, 35, 5], ⟨235, true, (8839/20000)⟩⟩, ⟨.polynomial 42, [82, 80, 12], ⟨248, true, (40681/125000)⟩⟩, ⟨.polynomial 63, [4, 35, 69], ⟨249, true, (475337/1000000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (475337/1000000)⟩, ⟨248, true, (40681/125000)⟩, ⟨235, true, (8839/20000)⟩, ⟨48, true, (1809/8000)⟩, ⟨267, true, (149379/1000000)⟩, ⟨247, true, (104311/500000)⟩, ⟨237, true, (358983/1000000)⟩, ⟨67, true, (1491/8000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 3, [12, 74, 70], ⟨349, true, (48733/125000)⟩⟩, ⟨.polynomial 43, [26, 75, 69], ⟨359, true, (171693/500000)⟩⟩, ⟨.polynomial 44, [79, 77, 22], ⟨139, true, (420133/1000000)⟩⟩, ⟨.polynomial 64, [76, 74, 22], ⟨145, true, (281049/1000000)⟩⟩, ⟨.polynomial 45, [75, 74, 22], ⟨149, true, (39123/125000)⟩⟩, ⟨.polynomial 46, [26, 75, 72], ⟨469, true, (325427/1000000)⟩⟩, ⟨.polynomial 65, [96, 83, 52, 14, 64], ⟨36, true, (96893/1000000)⟩⟩, ⟨.polynomial 47, [34, 83, 13, 84, 31], ⟨236, true, (114333/1000000)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (114333/1000000)⟩, ⟨36, true, (96893/1000000)⟩, ⟨469, true, (325427/1000000)⟩, ⟨149, true, (39123/125000)⟩, ⟨145, true, (281049/1000000)⟩, ⟨139, true, (420133/1000000)⟩, ⟨359, true, (171693/500000)⟩, ⟨349, true, (48733/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨236, true, (114333/1000000)⟩, ⟨36, true, (96893/1000000)⟩, ⟨469, true, (325427/1000000)⟩, ⟨149, true, (39123/125000)⟩, ⟨145, true, (281049/1000000)⟩, ⟨139, true, (420133/1000000)⟩, ⟨359, true, (171693/500000)⟩, ⟨349, true, (48733/125000)⟩, ⟨249, true, (475337/1000000)⟩, ⟨248, true, (40681/125000)⟩, ⟨235, true, (8839/20000)⟩, ⟨48, true, (1809/8000)⟩, ⟨267, true, (149379/1000000)⟩, ⟨237, true, (358983/1000000)⟩, ⟨67, true, (1491/8000)⟩, ⟨146, false, (9321/20000)⟩, ⟨26, true, (6371/50000)⟩, ⟨17, true, (106717/1000000)⟩, ⟨56, true, (97061/250000)⟩, ⟨179, true, (15873/125000)⟩, ⟨456, true, (30307/200000)⟩, ⟨134, false, (143871/200000)⟩, ⟨123, true, (41547/125000)⟩, ⟨137, true, (71227/200000)⟩, ⟨25, true, (414499/1000000)⟩, ⟨15, true, (22901/200000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 21, 25, 26, 30, 34, 35, 37, 43, 52, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 7, [52, 47, 7, 49, 30], ⟨346, true, (32191/250000)⟩⟩, ⟨.polynomial 8, [51, 48, 7, 50, 31], ⟨356, true, (142843/1000000)⟩⟩, ⟨.polynomial 49, [59, 22, 58, 6, 17], ⟨245, true, (7293/31250)⟩⟩, ⟨.polynomial 10, [60, 45, 11, 46, 31], ⟨247, true, (208731/1000000)⟩⟩, ⟨.polynomial 11, [66, 59, 65, 14, 42], ⟨357, true, (78813/500000)⟩⟩, ⟨.polynomial 66, [30, 0, 66, 55, 41], ⟨157, true, (2377/25000)⟩⟩, ⟨.polynomial 51, [69, 11, 66, 28, 38], ⟨13, true, (140867/1000000)⟩⟩, ⟨.polynomial 12, [70, 10, 67, 64, 39], ⟨14, true, (80331/500000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (80331/500000)⟩, ⟨13, true, (140867/1000000)⟩, ⟨157, true, (2377/25000)⟩, ⟨357, true, (78813/500000)⟩, ⟨247, true, (208731/1000000)⟩, ⟨245, true, (7293/31250)⟩, ⟨356, true, (142843/1000000)⟩, ⟨346, true, (32191/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [1, 49, 68, 58, 38], ⟨15, true, (114957/1000000)⟩⟩, ⟨.polynomial 52, [31, 27, 58, 33, 9, 0, 45], ⟨126, true, (104033/500000)⟩⟩, ⟨.polynomial 53, [32, 71, 33, 34, 23, 1, 46], ⟨127, true, (50607/200000)⟩⟩, ⟨.polynomial 54, [8, 70, 55, 27, 20, 29, 44], ⟨46, true, (19911/100000)⟩⟩, ⟨.polynomial 16, [61, 8, 60, 69, 35, 68, 47], ⟨167, true, (6831/40000)⟩⟩, ⟨.polynomial 67, [66, 2, 17, 26, 65, 68, 44], ⟨247, true, (212793/1000000)⟩⟩, ⟨.polynomial 19, [6, 9, 57, 76, 31, 67, 45], ⟨47, true, (23919/200000)⟩⟩, ⟨.polynomial 55, [12, 64, 35, 37, 71, 65, 36], ⟨256, true, (189909/1000000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (189909/1000000)⟩, ⟨47, true, (23919/200000)⟩, ⟨247, true, (212793/1000000)⟩, ⟨167, true, (6831/40000)⟩, ⟨46, true, (19911/100000)⟩, ⟨127, true, (50607/200000)⟩, ⟨126, true, (104033/500000)⟩, ⟨15, true, (114957/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [72, 21, 18, 38, 24, 65, 37], ⟨269, true, (266131/1000000)⟩⟩, ⟨.polynomial 22, [41, 60, 72, 9, 78, 74, 46], ⟨27, true, (229147/1000000)⟩⟩, ⟨.polynomial 58, [75, 57, 8, 60, 74, 37, 33], ⟨279, true, (175667/1000000)⟩⟩, ⟨.polynomial 25, [1, 80, 74], ⟨25, true, (415147/1000000)⟩⟩, ⟨.polynomial 26, [21, 34, 68], ⟨37, true, (94067/250000)⟩⟩, ⟨.polynomial 27, [6, 82, 66], ⟨45, true, (61119/200000)⟩⟩, ⟨.polynomial 29, [22, 78, 21], ⟨234, true, (336097/1000000)⟩⟩, ⟨.polynomial 30, [23, 7, 21], ⟨235, true, (89417/200000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (89417/200000)⟩, ⟨234, true, (336097/1000000)⟩, ⟨45, true, (61119/200000)⟩, ⟨37, true, (94067/250000)⟩, ⟨25, true, (415147/1000000)⟩, ⟨279, true, (175667/1000000)⟩, ⟨27, true, (229147/1000000)⟩, ⟨269, true, (266131/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [24, 7, 71], ⟨239, true, (59183/125000)⟩⟩, ⟨.polynomial 61, [11, 6, 67], ⟨249, true, (24073/50000)⟩⟩, ⟨.polynomial 32, [81, 15, 20], ⟨125, true, (88223/200000)⟩⟩, ⟨.polynomial 69, [48, 32, 55], ⟨349, false, (23561/31250)⟩⟩, ⟨.polynomial 33, [23, 74, 68], ⟨359, true, (171813/500000)⟩⟩, ⟨.polynomial 34, [78, 77, 16], ⟨137, true, (14271/40000)⟩⟩, ⟨.polynomial 68, [75, 73, 24], ⟨145, true, (7027/25000)⟩⟩, ⟨.polynomial 36, [8], ⟨123, true, (336097/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (336097/1000000)⟩, ⟨145, true, (7027/25000)⟩, ⟨137, true, (14271/40000)⟩, ⟨359, true, (171813/500000)⟩, ⟨349, false, (23561/31250)⟩, ⟨125, true, (88223/200000)⟩, ⟨249, true, (24073/50000)⟩, ⟨239, true, (59183/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [1], ⟨134, false, (17973/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [71, 88, 94, 15, 95, 9], ⟨357, true, (79169/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [72, 89, 95, 16, 27, 2, 65], ⟨137, false, (140347/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [73, 90, 96, 17, 46, 44, 79], ⟨478, true, (143727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 90, 95, 52, 14, 33, 80], ⟨456, true, (152041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 91, 96, 53, 22, 23, 1], ⟨467, true, (70357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 36, 56, 39, 98, 43, 79], ⟨169, true, (119607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [75, 5, 100, 18, 30, 89], ⟨157, true, (95257/1000000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (95257/1000000)⟩, ⟨169, true, (119607/500000)⟩, ⟨467, true, (70357/500000)⟩, ⟨456, true, (152041/1000000)⟩, ⟨478, true, (143727/1000000)⟩, ⟨137, false, (140347/250000)⟩, ⟨357, true, (79169/500000)⟩, ⟨134, false, (17973/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 6, 101, 19, 100, 45, 81], ⟨179, true, (16003/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 40, 97, 41, 21, 103, 19], ⟨56, true, (194339/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [77, 41, 98, 42, 105, 35, 34], ⟨16, true, (113159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [78, 42, 99, 43, 16, 93, 12], ⟨156, true, (189343/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [70, 92, 56, 44, 53, 95, 8], ⟨468, true, (17537/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [79, 5, 34, 100, 22, 98, 97], ⟨347, true, (204363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [18, 88, 92, 0, 39, 38, 106], ⟨17, true, (429/4000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [78, 3, 96, 45, 111, 27, 110], ⟨26, true, (12749/100000)⟩⟩]
def state31 : List Endpoint := [⟨26, true, (12749/100000)⟩, ⟨17, true, (429/4000)⟩, ⟨347, true, (204363/1000000)⟩, ⟨468, true, (17537/125000)⟩, ⟨156, true, (189343/500000)⟩, ⟨16, true, (113159/1000000)⟩, ⟨56, true, (194339/500000)⟩, ⟨179, true, (16003/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨26, true, (12749/100000)⟩, ⟨17, true, (429/4000)⟩, ⟨347, true, (204363/1000000)⟩, ⟨468, true, (17537/125000)⟩, ⟨16, true, (113159/1000000)⟩, ⟨56, true, (194339/500000)⟩, ⟨179, true, (16003/125000)⟩, ⟨157, true, (95257/1000000)⟩, ⟨169, true, (119607/500000)⟩, ⟨467, true, (70357/500000)⟩, ⟨456, true, (152041/1000000)⟩, ⟨137, false, (140347/250000)⟩, ⟨357, true, (79169/500000)⟩, ⟨134, false, (17973/25000)⟩, ⟨123, true, (336097/1000000)⟩, ⟨137, true, (14271/40000)⟩, ⟨359, true, (171813/500000)⟩, ⟨249, true, (24073/50000)⟩, ⟨239, true, (59183/125000)⟩, ⟨234, true, (336097/1000000)⟩, ⟨25, true, (415147/1000000)⟩, ⟨269, true, (266131/1000000)⟩, ⟨256, true, (189909/1000000)⟩, ⟨247, true, (212793/1000000)⟩, ⟨167, true, (6831/40000)⟩, ⟨46, true, (19911/100000)⟩, ⟨126, true, (104033/500000)⟩, ⟨15, true, (114957/1000000)⟩, ⟨13, true, (140867/1000000)⟩, ⟨248, true, (40681/125000)⟩, ⟨237, true, (358983/1000000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 25, 28, 31, 32, 34, 35, 36, 38, 39, 41, 57, 61, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 24, 53, 54, 14, 30], ⟨236, true, (115147/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 25, 54, 55, 14, 49], ⟨146, false, (11633/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [37, 10, 54, 56, 57, 18], ⟨356, true, (35719/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 10, 51, 53, 28, 8, 7], ⟨67, true, (23439/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [37, 10, 51, 52, 23, 18, 22], ⟨237, true, (36419/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [38, 11, 52, 53, 66, 31, 26], ⟨267, true, (151941/1000000)⟩⟩, ⟨.polynomial 62, [35, 48], ⟨48, true, (113809/500000)⟩⟩, ⟨.polynomial 41, [6, 29, 4], ⟨235, true, (111983/250000)⟩⟩]
def state32 : List Endpoint := [⟨235, true, (111983/250000)⟩, ⟨48, true, (113809/500000)⟩, ⟨267, true, (151941/1000000)⟩, ⟨237, true, (36419/100000)⟩, ⟨67, true, (23439/125000)⟩, ⟨356, true, (35719/250000)⟩, ⟨146, false, (11633/25000)⟩, ⟨236, true, (115147/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 42, [69, 67, 11], ⟨248, true, (40787/125000)⟩⟩, ⟨.polynomial 3, [11, 60, 56], ⟨349, true, (390363/1000000)⟩⟩, ⟨.polynomial 43, [22, 61, 55], ⟨359, true, (172169/500000)⟩⟩, ⟨.polynomial 44, [65, 63, 19], ⟨139, true, (212607/500000)⟩⟩, ⟨.polynomial 64, [62, 60, 19], ⟨145, true, (281257/1000000)⟩⟩, ⟨.polynomial 45, [61, 60, 19], ⟨149, true, (39253/125000)⟩⟩, ⟨.polynomial 46, [23, 61, 58], ⟨469, true, (163357/500000)⟩⟩, ⟨.polynomial 65, [82, 69, 43, 12, 51], ⟨36, true, (1523/15625)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (1523/15625)⟩, ⟨469, true, (163357/500000)⟩, ⟨149, true, (39253/125000)⟩, ⟨145, true, (281257/1000000)⟩, ⟨139, true, (212607/500000)⟩, ⟨359, true, (172169/500000)⟩, ⟨349, true, (390363/1000000)⟩, ⟨248, true, (40787/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [30, 69, 11, 70, 27], ⟨236, true, (11601/100000)⟩⟩, ⟨.polynomial 7, [74, 69, 7, 71, 52], ⟨346, true, (2013/15625)⟩⟩, ⟨.polynomial 8, [73, 70, 7, 72, 53], ⟨356, true, (71487/500000)⟩⟩, ⟨.polynomial 49, [81, 29, 80, 6, 17], ⟨245, true, (29297/125000)⟩⟩, ⟨.polynomial 11, [87, 80, 86, 12, 63], ⟨357, true, (19807/125000)⟩⟩, ⟨.polynomial 66, [48, 0, 87, 76, 62], ⟨157, true, (11909/125000)⟩⟩, ⟨.polynomial 51, [90, 10, 87, 36, 59], ⟨13, true, (71257/500000)⟩⟩, ⟨.polynomial 12, [91, 9, 88, 85, 60], ⟨14, true, (160857/1000000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (160857/1000000)⟩, ⟨13, true, (71257/500000)⟩, ⟨157, true, (11909/125000)⟩, ⟨357, true, (19807/125000)⟩, ⟨245, true, (29297/125000)⟩, ⟨356, true, (71487/500000)⟩, ⟨346, true, (2013/15625)⟩, ⟨236, true, (11601/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 13, [1, 70, 89, 79, 59], ⟨15, true, (7199/62500)⟩⟩, ⟨.polynomial 52, [39, 30, 79, 45, 8, 0, 66], ⟨126, true, (210219/1000000)⟩⟩, ⟨.polynomial 53, [40, 92, 41, 46, 21, 1, 67], ⟨127, true, (254789/1000000)⟩⟩, ⟨.polynomial 54, [7, 91, 76, 27, 18, 32, 65], ⟨46, true, (9991/50000)⟩⟩, ⟨.polynomial 16, [82, 51, 81, 90, 43, 89, 68], ⟨167, true, (171499/1000000)⟩⟩, ⟨.polynomial 67, [87, 2, 16, 24, 86, 89, 65], ⟨247, true, (21483/100000)⟩⟩, ⟨.polynomial 19, [6, 9, 78, 97, 31, 88, 66], ⟨47, true, (14983/125000)⟩⟩, ⟨.polynomial 55, [11, 85, 41, 45, 92, 86, 44], ⟨256, true, (95587/500000)⟩⟩]
def state35 : List Endpoint := [⟨256, true, (95587/500000)⟩, ⟨47, true, (14983/125000)⟩, ⟨247, true, (21483/100000)⟩, ⟨167, true, (171499/1000000)⟩, ⟨46, true, (9991/50000)⟩, ⟨127, true, (254789/1000000)⟩, ⟨126, true, (210219/1000000)⟩, ⟨15, true, (7199/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [93, 20, 17, 46, 49, 86, 45], ⟨269, true, (270027/1000000)⟩⟩, ⟨.polynomial 22, [53, 81, 93, 9, 99, 95, 67], ⟨27, true, (229319/1000000)⟩⟩, ⟨.polynomial 58, [96, 78, 8, 81, 95, 40, 32], ⟨279, true, (176581/1000000)⟩⟩, ⟨.polynomial 25, [1, 101, 95], ⟨25, true, (415319/1000000)⟩⟩, ⟨.polynomial 26, [20, 32, 89], ⟨37, true, (5906/15625)⟩⟩, ⟨.polynomial 27, [6, 103, 87], ⟨45, true, (38233/125000)⟩⟩, ⟨.polynomial 29, [21, 99, 20], ⟨234, true, (168921/500000)⟩⟩, ⟨.polynomial 30, [22, 7, 20], ⟨235, true, (225079/500000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (225079/500000)⟩, ⟨234, true, (168921/500000)⟩, ⟨45, true, (38233/125000)⟩, ⟨37, true, (5906/15625)⟩, ⟨25, true, (415319/1000000)⟩, ⟨279, true, (176581/1000000)⟩, ⟨27, true, (229319/1000000)⟩, ⟨269, true, (270027/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨235, true, (225079/500000)⟩, ⟨234, true, (168921/500000)⟩, ⟨45, true, (38233/125000)⟩, ⟨37, true, (5906/15625)⟩, ⟨25, true, (415319/1000000)⟩, ⟨279, true, (176581/1000000)⟩, ⟨27, true, (229319/1000000)⟩, ⟨269, true, (270027/1000000)⟩, ⟨256, true, (95587/500000)⟩, ⟨47, true, (14983/125000)⟩, ⟨247, true, (21483/100000)⟩, ⟨167, true, (171499/1000000)⟩, ⟨46, true, (9991/50000)⟩, ⟨127, true, (254789/1000000)⟩, ⟨126, true, (210219/1000000)⟩, ⟨15, true, (7199/62500)⟩, ⟨14, true, (160857/1000000)⟩, ⟨13, true, (71257/500000)⟩, ⟨157, true, (11909/125000)⟩, ⟨357, true, (19807/125000)⟩, ⟨245, true, (29297/125000)⟩, ⟨356, true, (71487/500000)⟩, ⟨346, true, (2013/15625)⟩, ⟨236, true, (11601/100000)⟩, ⟨36, true, (1523/15625)⟩, ⟨139, true, (212607/500000)⟩, ⟨248, true, (40787/125000)⟩, ⟨48, true, (113809/500000)⟩, ⟨267, true, (151941/1000000)⟩, ⟨237, true, (36419/100000)⟩, ⟨26, true, (12749/100000)⟩, ⟨56, true, (194339/500000)⟩, ⟨134, false, (17973/25000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 31, 33, 34, 35, 40, 45, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [23, 7, 54], ⟨239, true, (479037/1000000)⟩⟩, ⟨.polynomial 61, [11, 6, 50], ⟨249, true, (484411/1000000)⟩⟩, ⟨.polynomial 32, [64, 15, 20], ⟨125, true, (443061/1000000)⟩⟩, ⟨.polynomial 69, [35, 28, 38], ⟨349, false, (187109/250000)⟩⟩, ⟨.polynomial 33, [23, 57, 51], ⟨359, true, (43057/125000)⟩⟩, ⟨.polynomial 34, [61, 60, 16], ⟨137, true, (357499/1000000)⟩⟩, ⟨.polynomial 68, [58, 56, 24], ⟨145, true, (35159/125000)⟩⟩, ⟨.polynomial 36, [8], ⟨123, true, (168921/500000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (168921/500000)⟩, ⟨145, true, (35159/125000)⟩, ⟨137, true, (357499/1000000)⟩, ⟨359, true, (43057/125000)⟩, ⟨349, false, (187109/250000)⟩, ⟨125, true, (443061/1000000)⟩, ⟨249, true, (484411/1000000)⟩, ⟨239, true, (479037/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [1], ⟨134, false, (89841/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [54, 71, 77, 15, 78, 9], ⟨357, true, (31753/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [55, 72, 78, 16, 27, 2, 48], ⟨137, false, (560917/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [56, 73, 79, 17, 38, 37, 62], ⟨478, true, (36013/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [56, 73, 78, 42, 14, 32, 63], ⟨456, true, (152253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 74, 79, 43, 22, 23, 1], ⟨467, true, (28259/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 35, 45, 38, 81, 39, 62], ⟨169, true, (241651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [58, 5, 83, 18, 30, 72], ⟨157, true, (19071/200000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (19071/200000)⟩, ⟨169, true, (241651/1000000)⟩, ⟨467, true, (28259/200000)⟩, ⟨456, true, (152253/1000000)⟩, ⟨478, true, (36013/250000)⟩, ⟨137, false, (560917/1000000)⟩, ⟨357, true, (31753/200000)⟩, ⟨134, false, (89841/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 6, 84, 19, 83, 41, 64], ⟨179, true, (16071/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 39, 80, 40, 21, 86, 19], ⟨56, true, (388897/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [60, 40, 81, 41, 88, 35, 34], ⟨16, true, (56819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [61, 41, 82, 42, 16, 76, 12], ⟨156, true, (379241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 75, 48, 43, 46, 78, 8], ⟨468, true, (35161/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [62, 5, 34, 83, 22, 81, 80], ⟨347, true, (102299/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [18, 71, 75, 0, 39, 38, 89], ⟨17, true, (1681/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [61, 3, 79, 44, 94, 27, 93], ⟨26, true, (31877/250000)⟩⟩]
def state39 : List Endpoint := [⟨26, true, (31877/250000)⟩, ⟨17, true, (1681/15625)⟩, ⟨347, true, (102299/500000)⟩, ⟨468, true, (35161/250000)⟩, ⟨156, true, (379241/1000000)⟩, ⟨16, true, (56819/500000)⟩, ⟨56, true, (388897/1000000)⟩, ⟨179, true, (16071/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 35, 79, 80, 16, 53], ⟨236, true, (29099/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 36, 80, 81, 16, 75], ⟨146, false, (464979/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 11, 80, 82, 83, 21], ⟨356, true, (142991/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 11, 77, 79, 39, 9, 8], ⟨67, true, (37601/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [63, 11, 77, 78, 29, 20, 27], ⟨237, true, (183359/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [64, 12, 78, 79, 92, 43, 36], ⟨267, true, (76589/500000)⟩⟩, ⟨.polynomial 62, [56, 74], ⟨48, true, (57053/250000)⟩⟩, ⟨.polynomial 41, [6, 39, 4], ⟨235, true, (450561/1000000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (450561/1000000)⟩, ⟨48, true, (57053/250000)⟩, ⟨267, true, (76589/500000)⟩, ⟨237, true, (183359/500000)⟩, ⟨67, true, (37601/200000)⟩, ⟨356, true, (142991/1000000)⟩, ⟨146, false, (464979/1000000)⟩, ⟨236, true, (29099/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨235, true, (450561/1000000)⟩, ⟨48, true, (57053/250000)⟩, ⟨267, true, (76589/500000)⟩, ⟨237, true, (183359/500000)⟩, ⟨67, true, (37601/200000)⟩, ⟨356, true, (142991/1000000)⟩, ⟨146, false, (464979/1000000)⟩, ⟨26, true, (31877/250000)⟩, ⟨17, true, (1681/15625)⟩, ⟨347, true, (102299/500000)⟩, ⟨468, true, (35161/250000)⟩, ⟨56, true, (388897/1000000)⟩, ⟨179, true, (16071/125000)⟩, ⟨157, true, (19071/200000)⟩, ⟨169, true, (241651/1000000)⟩, ⟨467, true, (28259/200000)⟩, ⟨456, true, (152253/1000000)⟩, ⟨137, false, (560917/1000000)⟩, ⟨357, true, (31753/200000)⟩, ⟨134, false, (89841/125000)⟩, ⟨123, true, (168921/500000)⟩, ⟨137, true, (357499/1000000)⟩, ⟨249, true, (484411/1000000)⟩, ⟨25, true, (415319/1000000)⟩, ⟨247, true, (21483/100000)⟩, ⟨15, true, (7199/62500)⟩, ⟨13, true, (71257/500000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 30, 36, 42, 47, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 42, [57, 55, 10], ⟨248, true, (81661/250000)⟩⟩, ⟨.polynomial 3, [10, 48, 44], ⟨349, true, (195299/500000)⟩⟩, ⟨.polynomial 43, [20, 49, 43], ⟨359, true, (68953/200000)⟩⟩, ⟨.polynomial 44, [53, 51, 17], ⟨139, true, (427651/1000000)⟩⟩, ⟨.polynomial 64, [50, 48, 17], ⟨145, true, (56271/200000)⟩⟩, ⟨.polynomial 45, [49, 48, 17], ⟨149, true, (39321/125000)⟩⟩, ⟨.polynomial 46, [21, 49, 46], ⟨469, true, (65459/200000)⟩⟩, ⟨.polynomial 65, [70, 57, 33, 12, 39], ⟨36, true, (48881/500000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (48881/500000)⟩, ⟨469, true, (65459/200000)⟩, ⟨149, true, (39321/125000)⟩, ⟨145, true, (56271/200000)⟩, ⟨139, true, (427651/1000000)⟩, ⟨359, true, (68953/200000)⟩, ⟨349, true, (195299/500000)⟩, ⟨248, true, (81661/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 47, [28, 57, 11, 58, 25], ⟨236, true, (23363/200000)⟩⟩, ⟨.polynomial 7, [62, 57, 7, 59, 40], ⟨346, true, (25773/200000)⟩⟩, ⟨.polynomial 8, [61, 58, 7, 60, 41], ⟨356, true, (143033/1000000)⟩⟩, ⟨.polynomial 49, [69, 27, 68, 6, 17], ⟨245, true, (234817/1000000)⟩⟩, ⟨.polynomial 11, [75, 68, 74, 12, 51], ⟨357, true, (158821/1000000)⟩⟩, ⟨.polynomial 66, [38, 0, 75, 64, 50], ⟨157, true, (47681/500000)⟩⟩, ⟨.polynomial 51, [78, 10, 75, 34, 47], ⟨13, true, (143297/1000000)⟩⟩, ⟨.polynomial 12, [79, 9, 76, 73, 48], ⟨14, true, (80479/500000)⟩⟩]
def state42 : List Endpoint := [⟨14, true, (80479/500000)⟩, ⟨13, true, (143297/1000000)⟩, ⟨157, true, (47681/500000)⟩, ⟨357, true, (158821/1000000)⟩, ⟨245, true, (234817/1000000)⟩, ⟨356, true, (143033/1000000)⟩, ⟨346, true, (25773/200000)⟩, ⟨236, true, (23363/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 13, [1, 58, 77, 67, 47], ⟨15, true, (28823/250000)⟩⟩, ⟨.polynomial 52, [37, 28, 67, 40, 8, 0, 54], ⟨126, true, (26403/125000)⟩⟩, ⟨.polynomial 53, [38, 80, 39, 41, 21, 1, 55], ⟨127, true, (255773/1000000)⟩⟩, ⟨.polynomial 54, [7, 79, 64, 26, 18, 30, 53], ⟨46, true, (200131/1000000)⟩⟩, ⟨.polynomial 16, [70, 44, 69, 78, 41, 77, 56], ⟨167, true, (171923/1000000)⟩⟩, ⟨.polynomial 67, [75, 2, 16, 24, 74, 77, 53], ⟨247, true, (215839/1000000)⟩⟩, ⟨.polynomial 19, [6, 9, 66, 85, 30, 76, 54], ⟨47, true, (120001/1000000)⟩⟩, ⟨.polynomial 55, [11, 73, 39, 43, 80, 74, 42], ⟨256, true, (191751/1000000)⟩⟩]
def state43 : List Endpoint := [⟨256, true, (191751/1000000)⟩, ⟨47, true, (120001/1000000)⟩, ⟨247, true, (215839/1000000)⟩, ⟨167, true, (171923/1000000)⟩, ⟨46, true, (200131/1000000)⟩, ⟨127, true, (255773/1000000)⟩, ⟨126, true, (26403/125000)⟩, ⟨15, true, (28823/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 57, [81, 20, 17, 44, 46, 74, 43], ⟨269, true, (271863/1000000)⟩⟩, ⟨.polynomial 22, [48, 69, 81, 9, 87, 83, 55], ⟨27, true, (367/1600)⟩⟩, ⟨.polynomial 58, [84, 66, 8, 69, 83, 38, 32], ⟨279, true, (8851/50000)⟩⟩, ⟨.polynomial 25, [1, 89, 83], ⟨25, true, (3323/8000)⟩⟩, ⟨.polynomial 26, [20, 32, 77], ⟨37, true, (378767/1000000)⟩⟩, ⟨.polynomial 27, [6, 91, 75], ⟨45, true, (306001/1000000)⟩⟩, ⟨.polynomial 29, [21, 87, 20], ⟨234, true, (8467/25000)⟩⟩, ⟨.polynomial 30, [22, 7, 20], ⟨235, true, (451599/1000000)⟩⟩]
def state44 : List Endpoint := [⟨235, true, (451599/1000000)⟩, ⟨234, true, (8467/25000)⟩, ⟨45, true, (306001/1000000)⟩, ⟨37, true, (378767/1000000)⟩, ⟨25, true, (3323/8000)⟩, ⟨279, true, (8851/50000)⟩, ⟨27, true, (367/1600)⟩, ⟨269, true, (271863/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 60, [23, 7, 80], ⟨239, true, (240839/500000)⟩⟩, ⟨.polynomial 61, [11, 6, 76], ⟨249, true, (485859/1000000)⟩⟩, ⟨.polynomial 32, [90, 15, 20], ⟨125, true, (88827/200000)⟩⟩, ⟨.polynomial 69, [54, 31, 64], ⟨349, false, (745807/1000000)⟩⟩, ⟨.polynomial 33, [23, 83, 77], ⟨359, true, (344821/1000000)⟩⟩, ⟨.polynomial 34, [87, 86, 16], ⟨137, true, (357923/1000000)⟩⟩, ⟨.polynomial 68, [84, 82, 24], ⟨145, true, (140681/500000)⟩⟩, ⟨.polynomial 36, [8], ⟨123, true, (8467/25000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (8467/25000)⟩, ⟨145, true, (140681/500000)⟩, ⟨137, true, (357923/1000000)⟩, ⟨359, true, (344821/1000000)⟩, ⟨349, false, (745807/1000000)⟩, ⟨125, true, (88827/200000)⟩, ⟨249, true, (485859/1000000)⟩, ⟨239, true, (240839/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 38, [1], ⟨134, false, (359319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 97, 103, 15, 104, 9], ⟨357, true, (31793/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [81, 98, 104, 16, 27, 2, 74], ⟨137, false, (140173/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [82, 99, 105, 17, 44, 42, 88], ⟨478, true, (144183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 99, 104, 51, 14, 32, 89], ⟨456, true, (3047/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 100, 105, 52, 22, 23, 1], ⟨467, true, (141577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 35, 57, 38, 107, 42, 88], ⟨169, true, (121413/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 5, 109, 18, 30, 98], ⟨157, true, (95401/1000000)⟩⟩]
def state46 : List Endpoint := [⟨157, true, (95401/1000000)⟩, ⟨169, true, (121413/500000)⟩, ⟨467, true, (141577/1000000)⟩, ⟨456, true, (3047/20000)⟩, ⟨478, true, (144183/1000000)⟩, ⟨137, false, (140173/250000)⟩, ⟨357, true, (31793/200000)⟩, ⟨134, false, (359319/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨157, true, (95401/1000000)⟩, ⟨169, true, (121413/500000)⟩, ⟨467, true, (141577/1000000)⟩, ⟨456, true, (3047/20000)⟩, ⟨478, true, (144183/1000000)⟩, ⟨137, false, (140173/250000)⟩, ⟨357, true, (31793/200000)⟩, ⟨134, false, (359319/500000)⟩, ⟨123, true, (8467/25000)⟩, ⟨145, true, (140681/500000)⟩, ⟨137, true, (357923/1000000)⟩, ⟨359, true, (344821/1000000)⟩, ⟨349, false, (745807/1000000)⟩, ⟨125, true, (88827/200000)⟩, ⟨249, true, (485859/1000000)⟩, ⟨239, true, (240839/500000)⟩, ⟨234, true, (8467/25000)⟩, ⟨45, true, (306001/1000000)⟩, ⟨37, true, (378767/1000000)⟩, ⟨25, true, (3323/8000)⟩, ⟨269, true, (271863/1000000)⟩, ⟨256, true, (191751/1000000)⟩, ⟨247, true, (215839/1000000)⟩, ⟨167, true, (171923/1000000)⟩, ⟨46, true, (200131/1000000)⟩, ⟨127, true, (255773/1000000)⟩, ⟨126, true, (26403/125000)⟩, ⟨15, true, (28823/250000)⟩, ⟨14, true, (80479/500000)⟩, ⟨13, true, (143297/1000000)⟩, ⟨356, true, (143033/1000000)⟩, ⟨346, true, (25773/200000)⟩, ⟨236, true, (23363/200000)⟩, ⟨139, true, (427651/1000000)⟩, ⟨248, true, (81661/250000)⟩, ⟨267, true, (76589/500000)⟩, ⟨237, true, (183359/500000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 44, 47, 50, 51, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [47, 6, 72, 18, 71, 33, 52], ⟨179, true, (128829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [47, 32, 68, 33, 20, 74, 18], ⟨56, true, (194501/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [48, 33, 69, 34, 76, 31, 30], ⟨16, true, (28467/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [49, 34, 70, 35, 16, 64, 12], ⟨156, true, (75907/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [41, 63, 39, 36, 38, 66, 8], ⟨468, true, (140797/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [50, 5, 30, 71, 21, 69, 68], ⟨347, true, (20471/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [18, 59, 63, 0, 35, 34, 77], ⟨17, true, (53873/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [49, 3, 67, 37, 82, 26, 81], ⟨26, true, (63757/500000)⟩⟩]
def state47 : List Endpoint := [⟨26, true, (63757/500000)⟩, ⟨17, true, (53873/500000)⟩, ⟨347, true, (20471/100000)⟩, ⟨468, true, (140797/1000000)⟩, ⟨156, true, (75907/200000)⟩, ⟨16, true, (28467/250000)⟩, ⟨56, true, (194501/500000)⟩, ⟨179, true, (128829/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 31, 67, 68, 16, 44], ⟨236, true, (117001/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [14, 32, 68, 69, 16, 63], ⟨146, false, (464817/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [51, 11, 68, 70, 71, 21], ⟨356, true, (143041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 11, 65, 67, 35, 9, 8], ⟨67, true, (37647/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [51, 11, 65, 66, 28, 20, 27], ⟨237, true, (14717/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [52, 12, 66, 67, 80, 39, 33], ⟨267, true, (153759/1000000)⟩⟩, ⟨.polynomial 62, [48, 62], ⟨48, true, (45691/200000)⟩⟩, ⟨.polynomial 41, [6, 36, 4], ⟨235, true, (451793/1000000)⟩⟩]
def state48 : List Endpoint := [⟨235, true, (451793/1000000)⟩, ⟨48, true, (45691/200000)⟩, ⟨267, true, (153759/1000000)⟩, ⟨237, true, (14717/40000)⟩, ⟨67, true, (37647/200000)⟩, ⟨356, true, (143041/1000000)⟩, ⟨146, false, (464817/1000000)⟩, ⟨236, true, (117001/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 42, [83, 81, 11], ⟨248, true, (326797/1000000)⟩⟩, ⟨.polynomial 3, [11, 74, 70], ⟨349, true, (39071/100000)⟩⟩, ⟨.polynomial 43, [24, 75, 69], ⟨359, true, (68993/200000)⟩⟩, ⟨.polynomial 44, [79, 77, 20], ⟨139, true, (214413/500000)⟩⟩, ⟨.polynomial 64, [76, 74, 20], ⟨145, true, (281401/1000000)⟩⟩, ⟨.polynomial 45, [75, 74, 20], ⟨149, true, (314829/1000000)⟩⟩, ⟨.polynomial 46, [24, 75, 72], ⟨469, true, (327577/1000000)⟩⟩, ⟨.polynomial 65, [96, 83, 52, 12, 65], ⟨36, true, (97899/1000000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (97899/1000000)⟩, ⟨469, true, (327577/1000000)⟩, ⟨149, true, (314829/1000000)⟩, ⟨145, true, (281401/1000000)⟩, ⟨139, true, (214413/500000)⟩, ⟨359, true, (68993/200000)⟩, ⟨349, true, (39071/100000)⟩, ⟨248, true, (326797/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨36, true, (97899/1000000)⟩, ⟨469, true, (327577/1000000)⟩, ⟨149, true, (314829/1000000)⟩, ⟨145, true, (281401/1000000)⟩, ⟨139, true, (214413/500000)⟩, ⟨359, true, (68993/200000)⟩, ⟨349, true, (39071/100000)⟩, ⟨248, true, (326797/1000000)⟩, ⟨235, true, (451793/1000000)⟩, ⟨48, true, (45691/200000)⟩, ⟨267, true, (153759/1000000)⟩, ⟨237, true, (14717/40000)⟩, ⟨67, true, (37647/200000)⟩, ⟨146, false, (464817/1000000)⟩, ⟨26, true, (63757/500000)⟩, ⟨17, true, (53873/500000)⟩, ⟨56, true, (194501/500000)⟩, ⟨179, true, (128829/1000000)⟩, ⟨456, true, (3047/20000)⟩, ⟨137, false, (140173/250000)⟩, ⟨134, false, (359319/500000)⟩, ⟨123, true, (8467/25000)⟩, ⟨137, true, (357923/1000000)⟩, ⟨249, true, (485859/1000000)⟩, ⟨25, true, (3323/8000)⟩, ⟨247, true, (215839/1000000)⟩, ⟨15, true, (28823/250000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 22, 23, 27, 29, 31, 32, 34, 38, 43, 46, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [21, 49, 11, 50, 19], ⟨236, true, (58601/500000)⟩⟩, ⟨.polynomial 7, [54, 49, 7, 51, 32], ⟨346, true, (1611/12500)⟩⟩, ⟨.polynomial 8, [53, 50, 7, 52, 33], ⟨356, true, (143061/1000000)⟩⟩, ⟨.polynomial 49, [61, 21, 60, 6, 16], ⟨245, true, (235021/1000000)⟩⟩, ⟨.polynomial 11, [67, 60, 66, 12, 43], ⟨357, true, (9937/62500)⟩⟩, ⟨.polynomial 66, [31, 0, 67, 56, 42], ⟨157, true, (19081/200000)⟩⟩, ⟨.polynomial 51, [70, 10, 67, 27, 39], ⟨13, true, (71837/500000)⟩⟩, ⟨.polynomial 12, [71, 9, 68, 65, 40], ⟨14, true, (161007/1000000)⟩⟩]
def state50 : List Endpoint := [⟨14, true, (161007/1000000)⟩, ⟨13, true, (71837/500000)⟩, ⟨157, true, (19081/200000)⟩, ⟨357, true, (9937/62500)⟩, ⟨245, true, (235021/1000000)⟩, ⟨356, true, (143061/1000000)⟩, ⟨346, true, (1611/12500)⟩, ⟨236, true, (58601/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 13, [1, 50, 69, 59, 39], ⟨15, true, (7209/62500)⟩⟩, ⟨.polynomial 52, [30, 25, 59, 33, 8, 0, 46], ⟨126, true, (42341/200000)⟩⟩, ⟨.polynomial 53, [31, 72, 32, 34, 21, 1, 47], ⟨127, true, (256271/1000000)⟩⟩, ⟨.polynomial 54, [7, 71, 56, 25, 18, 27, 45], ⟨46, true, (12517/62500)⟩⟩, ⟨.polynomial 16, [62, 37, 61, 70, 34, 69, 48], ⟨167, true, (10759/62500)⟩⟩, ⟨.polynomial 67, [67, 2, 16, 24, 66, 69, 45], ⟨247, true, (8653/40000)⟩⟩, ⟨.polynomial 19, [6, 9, 58, 77, 29, 68, 46], ⟨47, true, (60033/500000)⟩⟩, ⟨.polynomial 55, [11, 65, 33, 36, 72, 66, 35], ⟨256, true, (7681/40000)⟩⟩]
def state51 : List Endpoint := [⟨256, true, (7681/40000)⟩, ⟨47, true, (60033/500000)⟩, ⟨247, true, (8653/40000)⟩, ⟨167, true, (10759/62500)⟩, ⟨46, true, (12517/62500)⟩, ⟨127, true, (256271/1000000)⟩, ⟨126, true, (42341/200000)⟩, ⟨15, true, (7209/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 57, [73, 20, 17, 37, 39, 66, 36], ⟨269, true, (272751/1000000)⟩⟩, ⟨.polynomial 22, [41, 61, 73, 9, 79, 75, 47], ⟨27, true, (57349/250000)⟩⟩, ⟨.polynomial 58, [76, 58, 8, 61, 75, 35, 31], ⟨279, true, (17723/100000)⟩⟩, ⟨.polynomial 25, [1, 81, 75], ⟨25, true, (103849/250000)⟩⟩, ⟨.polynomial 26, [20, 32, 69], ⟨37, true, (189567/500000)⟩⟩, ⟨.polynomial 27, [6, 83, 67], ⟨45, true, (153033/500000)⟩⟩, ⟨.polynomial 29, [21, 79, 20], ⟨234, true, (169541/500000)⟩⟩, ⟨.polynomial 30, [22, 7, 20], ⟨235, true, (7067/15625)⟩⟩]
def state52 : List Endpoint := [⟨235, true, (7067/15625)⟩, ⟨234, true, (169541/500000)⟩, ⟨45, true, (153033/500000)⟩, ⟨37, true, (189567/500000)⟩, ⟨25, true, (103849/250000)⟩, ⟨279, true, (17723/100000)⟩, ⟨27, true, (57349/250000)⟩, ⟨269, true, (272751/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 60, [23, 7, 72], ⟨239, true, (482953/1000000)⟩⟩, ⟨.polynomial 61, [11, 6, 68], ⟨249, true, (97311/200000)⟩⟩, ⟨.polynomial 32, [82, 15, 20], ⟨125, true, (111169/250000)⟩⟩, ⟨.polynomial 69, [47, 31, 56], ⟨349, false, (372271/500000)⟩⟩, ⟨.polynomial 33, [23, 75, 69], ⟨359, true, (10781/31250)⟩⟩, ⟨.polynomial 34, [79, 78, 16], ⟨137, true, (5596/15625)⟩⟩, ⟨.polynomial 68, [76, 74, 24], ⟨145, true, (56281/200000)⟩⟩, ⟨.polynomial 36, [8], ⟨123, true, (169541/500000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (169541/500000)⟩, ⟨145, true, (56281/200000)⟩, ⟨137, true, (5596/15625)⟩, ⟨359, true, (10781/31250)⟩, ⟨349, false, (372271/500000)⟩, ⟨125, true, (111169/250000)⟩, ⟨249, true, (97311/200000)⟩, ⟨239, true, (482953/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 38, [1], ⟨134, false, (143719/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [72, 89, 95, 15, 96, 9], ⟨357, true, (7953/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [73, 90, 96, 16, 27, 2, 66], ⟨137, false, (70073/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [74, 91, 97, 17, 44, 42, 80], ⟨478, true, (72119/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 91, 96, 50, 14, 32, 81], ⟨456, true, (30479/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 92, 97, 51, 22, 23, 1], ⟨467, true, (141711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 35, 54, 38, 99, 42, 80], ⟨169, true, (3803/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [76, 5, 101, 18, 30, 90], ⟨157, true, (95423/1000000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (95423/1000000)⟩, ⟨169, true, (3803/15625)⟩, ⟨467, true, (141711/1000000)⟩, ⟨456, true, (30479/200000)⟩, ⟨478, true, (72119/500000)⟩, ⟨137, false, (70073/125000)⟩, ⟨357, true, (7953/50000)⟩, ⟨134, false, (143719/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 6, 102, 19, 101, 44, 82], ⟨179, true, (64477/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 39, 98, 40, 21, 104, 19], ⟨56, true, (7781/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [78, 40, 99, 41, 106, 35, 34], ⟨16, true, (113979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [79, 41, 100, 42, 16, 94, 12], ⟨156, true, (189841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [71, 93, 54, 43, 51, 96, 8], ⟨468, true, (140867/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [80, 5, 34, 101, 22, 99, 98], ⟨347, true, (51191/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [18, 89, 93, 0, 39, 38, 107], ⟨17, true, (6739/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [79, 3, 97, 44, 112, 27, 111], ⟨26, true, (127517/1000000)⟩⟩]
def state55 : List Endpoint := [⟨26, true, (127517/1000000)⟩, ⟨17, true, (6739/62500)⟩, ⟨347, true, (51191/250000)⟩, ⟨468, true, (140867/1000000)⟩, ⟨156, true, (189841/500000)⟩, ⟨16, true, (113979/1000000)⟩, ⟨56, true, (7781/20000)⟩, ⟨179, true, (64477/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨26, true, (127517/1000000)⟩, ⟨17, true, (6739/62500)⟩, ⟨347, true, (51191/250000)⟩, ⟨468, true, (140867/1000000)⟩, ⟨16, true, (113979/1000000)⟩, ⟨56, true, (7781/20000)⟩, ⟨179, true, (64477/500000)⟩, ⟨157, true, (95423/1000000)⟩, ⟨169, true, (3803/15625)⟩, ⟨467, true, (141711/1000000)⟩, ⟨456, true, (30479/200000)⟩, ⟨137, false, (70073/125000)⟩, ⟨357, true, (7953/50000)⟩, ⟨134, false, (143719/200000)⟩, ⟨123, true, (169541/500000)⟩, ⟨137, true, (5596/15625)⟩, ⟨359, true, (10781/31250)⟩, ⟨249, true, (97311/200000)⟩, ⟨239, true, (482953/1000000)⟩, ⟨234, true, (169541/500000)⟩, ⟨25, true, (103849/250000)⟩, ⟨269, true, (272751/1000000)⟩, ⟨256, true, (7681/40000)⟩, ⟨247, true, (8653/40000)⟩, ⟨167, true, (10759/62500)⟩, ⟨46, true, (12517/62500)⟩, ⟨126, true, (42341/200000)⟩, ⟨15, true, (7209/62500)⟩, ⟨13, true, (71837/500000)⟩, ⟨248, true, (326797/1000000)⟩, ⟨237, true, (14717/40000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨258, false, (100388646307/125000000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 25, 28, 31, 32, 34, 35, 36, 38, 39, 41, 55, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 24, 53, 54, 14, 30], ⟨236, true, (117291/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 25, 54, 55, 14, 49], ⟨146, false, (464739/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [37, 10, 54, 56, 57, 18], ⟨356, true, (17883/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 10, 51, 53, 28, 8, 7], ⟨67, true, (188343/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [37, 10, 51, 52, 23, 18, 22], ⟨237, true, (184253/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [38, 11, 52, 53, 66, 31, 26], ⟨267, true, (154039/1000000)⟩⟩, ⟨.polynomial 62, [35, 48], ⟨48, true, (114281/500000)⟩⟩, ⟨.polynomial 41, [6, 29, 4], ⟨235, true, (22619/50000)⟩⟩]
def state56 : List Endpoint := [⟨235, true, (22619/50000)⟩, ⟨48, true, (114281/500000)⟩, ⟨267, true, (154039/1000000)⟩, ⟨237, true, (184253/500000)⟩, ⟨67, true, (188343/1000000)⟩, ⟨356, true, (17883/125000)⟩, ⟨146, false, (464739/1000000)⟩, ⟨236, true, (117291/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 42, [69, 67, 11], ⟨248, true, (326867/1000000)⟩⟩, ⟨.polynomial 3, [11, 60, 56], ⟨349, true, (97691/250000)⟩⟩, ⟨.polynomial 43, [22, 61, 55], ⟨359, true, (17253/50000)⟩⟩, ⟨.polynomial 44, [65, 63, 19], ⟨139, true, (26837/62500)⟩⟩, ⟨.polynomial 64, [62, 60, 19], ⟨145, true, (281423/1000000)⟩⟩, ⟨.polynomial 45, [61, 60, 19], ⟨149, true, (157477/500000)⟩⟩, ⟨.polynomial 46, [23, 61, 58], ⟨469, true, (327711/1000000)⟩⟩, ⟨.polynomial 65, [82, 69, 43, 12, 51], ⟨36, true, (19593/200000)⟩⟩]
def state57 : List Endpoint := [⟨36, true, (19593/200000)⟩, ⟨469, true, (327711/1000000)⟩, ⟨149, true, (157477/500000)⟩, ⟨145, true, (281423/1000000)⟩, ⟨139, true, (26837/62500)⟩, ⟨359, true, (17253/50000)⟩, ⟨349, true, (97691/250000)⟩, ⟨248, true, (326867/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 47, [30, 69, 11, 70, 27], ⟨236, true, (117387/1000000)⟩⟩, ⟨.polynomial 7, [74, 69, 7, 71, 52], ⟨346, true, (16111/125000)⟩⟩, ⟨.polynomial 8, [73, 70, 7, 72, 53], ⟨356, true, (71537/500000)⟩⟩, ⟨.polynomial 49, [81, 29, 80, 6, 17], ⟨245, true, (117559/500000)⟩⟩, ⟨.polynomial 11, [87, 80, 86, 12, 63], ⟨357, true, (159073/1000000)⟩⟩, ⟨.polynomial 66, [48, 0, 87, 76, 62], ⟨157, true, (3817/40000)⟩⟩, ⟨.polynomial 51, [90, 10, 87, 36, 59], ⟨13, true, (28771/200000)⟩⟩, ⟨.polynomial 12, [91, 9, 88, 85, 60], ⟨14, true, (161031/1000000)⟩⟩]
def state58 : List Endpoint := [⟨14, true, (161031/1000000)⟩, ⟨13, true, (28771/200000)⟩, ⟨157, true, (3817/40000)⟩, ⟨357, true, (159073/1000000)⟩, ⟨245, true, (117559/500000)⟩, ⟨356, true, (71537/500000)⟩, ⟨346, true, (16111/125000)⟩, ⟨236, true, (117387/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 13, [1, 70, 89, 79, 59], ⟨15, true, (115369/1000000)⟩⟩, ⟨.polynomial 52, [39, 30, 79, 45, 8, 0, 66], ⟨126, true, (105967/500000)⟩⟩, ⟨.polynomial 53, [40, 92, 41, 46, 21, 1, 67], ⟨127, true, (64129/250000)⟩⟩, ⟨.polynomial 54, [7, 91, 76, 27, 18, 32, 65], ⟨46, true, (200337/1000000)⟩⟩, ⟨.polynomial 16, [82, 51, 81, 90, 43, 89, 68], ⟨167, true, (172253/1000000)⟩⟩, ⟨.polynomial 67, [87, 2, 16, 24, 86, 89, 65], ⟨247, true, (216559/1000000)⟩⟩, ⟨.polynomial 19, [6, 9, 78, 97, 31, 88, 66], ⟨47, true, (120097/1000000)⟩⟩, ⟨.polynomial 55, [11, 85, 41, 45, 92, 86, 44], ⟨256, true, (48039/250000)⟩⟩]
def state59 : List Endpoint := [⟨256, true, (48039/250000)⟩, ⟨47, true, (120097/1000000)⟩, ⟨247, true, (216559/1000000)⟩, ⟨167, true, (172253/1000000)⟩, ⟨46, true, (200337/1000000)⟩, ⟨127, true, (64129/250000)⟩, ⟨126, true, (105967/500000)⟩, ⟨15, true, (115369/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨256, true, (48039/250000)⟩, ⟨47, true, (120097/1000000)⟩, ⟨247, true, (216559/1000000)⟩, ⟨167, true, (172253/1000000)⟩, ⟨46, true, (200337/1000000)⟩, ⟨127, true, (64129/250000)⟩, ⟨126, true, (105967/500000)⟩, ⟨15, true, (115369/1000000)⟩, ⟨14, true, (161031/1000000)⟩, ⟨13, true, (28771/200000)⟩, ⟨157, true, (3817/40000)⟩, ⟨357, true, (159073/1000000)⟩, ⟨245, true, (117559/500000)⟩, ⟨356, true, (71537/500000)⟩, ⟨346, true, (16111/125000)⟩, ⟨236, true, (117387/1000000)⟩, ⟨36, true, (19593/200000)⟩, ⟨469, true, (327711/1000000)⟩, ⟨139, true, (26837/62500)⟩, ⟨248, true, (326867/1000000)⟩, ⟨48, true, (114281/500000)⟩, ⟨267, true, (154039/1000000)⟩, ⟨237, true, (184253/500000)⟩, ⟨67, true, (188343/1000000)⟩, ⟨146, false, (464739/1000000)⟩, ⟨26, true, (127517/1000000)⟩, ⟨56, true, (7781/20000)⟩, ⟨179, true, (64477/500000)⟩, ⟨134, false, (143719/200000)⟩, ⟨123, true, (169541/500000)⟩, ⟨249, true, (97311/200000)⟩, ⟨25, true, (103849/250000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 25, 26, 27, 28, 30, 32, 37, 38, 45, 46, 49, 52, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [61, 18, 17, 29, 30, 54, 28], ⟨269, true, (273177/1000000)⟩⟩, ⟨.polynomial 22, [32, 49, 61, 9, 67, 63, 36], ⟨27, true, (114703/500000)⟩⟩, ⟨.polynomial 58, [64, 46, 8, 49, 63, 29, 26], ⟨279, true, (177331/1000000)⟩⟩, ⟨.polynomial 25, [1, 69, 63], ⟨25, true, (207703/500000)⟩⟩, ⟨.polynomial 26, [20, 27, 57], ⟨37, true, (94827/250000)⟩⟩, ⟨.polynomial 27, [6, 71, 55], ⟨45, true, (306097/1000000)⟩⟩, ⟨.polynomial 29, [21, 67, 20], ⟨234, true, (13571/40000)⟩⟩, ⟨.polynomial 30, [22, 7, 20], ⟨235, true, (452617/1000000)⟩⟩]
def state60 : List Endpoint := [⟨235, true, (452617/1000000)⟩, ⟨234, true, (13571/40000)⟩, ⟨45, true, (306097/1000000)⟩, ⟨37, true, (94827/250000)⟩, ⟨25, true, (207703/500000)⟩, ⟨279, true, (177331/1000000)⟩, ⟨27, true, (114703/500000)⟩, ⟨269, true, (273177/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [23, 7, 60], ⟨239, true, (120891/250000)⟩⟩, ⟨.polynomial 61, [11, 6, 56], ⟨249, true, (48689/100000)⟩⟩, ⟨.polynomial 32, [70, 15, 20], ⟨125, true, (444941/1000000)⟩⟩, ⟨.polynomial 69, [39, 29, 45], ⟨349, false, (743933/1000000)⟩⟩, ⟨.polynomial 33, [23, 63, 57], ⟨359, true, (345073/1000000)⟩⟩, ⟨.polynomial 34, [67, 66, 16], ⟨137, true, (358253/1000000)⟩⟩, ⟨.polynomial 68, [64, 62, 24], ⟨145, true, (11257/40000)⟩⟩, ⟨.polynomial 36, [8], ⟨123, true, (13571/40000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (13571/40000)⟩, ⟨145, true, (11257/40000)⟩, ⟨137, true, (358253/1000000)⟩, ⟨359, true, (345073/1000000)⟩, ⟨349, false, (743933/1000000)⟩, ⟨125, true, (444941/1000000)⟩, ⟨249, true, (48689/100000)⟩, ⟨239, true, (120891/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 38, [1], ⟨134, false, (28743/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [60, 77, 83, 15, 84, 9], ⟨357, true, (79553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [61, 78, 84, 16, 27, 2, 55], ⟨137, false, (140133/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [62, 79, 85, 17, 39, 38, 68], ⟨478, true, (72131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 79, 84, 45, 14, 32, 69], ⟨456, true, (4763/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 80, 85, 46, 22, 23, 1], ⟨467, true, (70887/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 35, 48, 38, 87, 40, 68], ⟨169, true, (15229/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 5, 89, 18, 30, 78], ⟨157, true, (47717/500000)⟩⟩]
def state62 : List Endpoint := [⟨157, true, (47717/500000)⟩, ⟨169, true, (15229/62500)⟩, ⟨467, true, (70887/500000)⟩, ⟨456, true, (4763/31250)⟩, ⟨478, true, (72131/500000)⟩, ⟨137, false, (140133/250000)⟩, ⟨357, true, (79553/500000)⟩, ⟨134, false, (28743/40000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 6, 90, 19, 89, 42, 70], ⟨179, true, (25803/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 39, 86, 40, 21, 92, 19], ⟨56, true, (389073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [66, 40, 87, 41, 94, 35, 34], ⟨16, true, (7127/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [67, 41, 88, 42, 16, 82, 12], ⟨156, true, (379753/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [60, 81, 49, 43, 47, 84, 8], ⟨468, true, (140899/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 5, 34, 89, 22, 87, 86], ⟨347, true, (20479/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [18, 77, 81, 0, 39, 38, 95], ⟨17, true, (53931/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [68, 3, 85, 44, 100, 27, 99], ⟨26, true, (63759/500000)⟩⟩]
def state63 : List Endpoint := [⟨26, true, (63759/500000)⟩, ⟨17, true, (53931/500000)⟩, ⟨347, true, (20479/100000)⟩, ⟨468, true, (140899/1000000)⟩, ⟨156, true, (379753/1000000)⟩, ⟨16, true, (7127/62500)⟩, ⟨56, true, (389073/1000000)⟩, ⟨179, true, (25803/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨26, true, (63759/500000)⟩, ⟨17, true, (53931/500000)⟩, ⟨347, true, (20479/100000)⟩, ⟨468, true, (140899/1000000)⟩, ⟨16, true, (7127/62500)⟩, ⟨56, true, (389073/1000000)⟩, ⟨179, true, (25803/200000)⟩, ⟨157, true, (47717/500000)⟩, ⟨169, true, (15229/62500)⟩, ⟨467, true, (70887/500000)⟩, ⟨456, true, (4763/31250)⟩, ⟨137, false, (140133/250000)⟩, ⟨357, true, (79553/500000)⟩, ⟨134, false, (28743/40000)⟩, ⟨123, true, (13571/40000)⟩, ⟨137, true, (358253/1000000)⟩, ⟨359, true, (345073/1000000)⟩, ⟨249, true, (48689/100000)⟩, ⟨239, true, (120891/250000)⟩, ⟨234, true, (13571/40000)⟩, ⟨25, true, (207703/500000)⟩, ⟨269, true, (273177/1000000)⟩, ⟨256, true, (48039/250000)⟩, ⟨247, true, (216559/1000000)⟩, ⟨167, true, (172253/1000000)⟩, ⟨46, true, (200337/1000000)⟩, ⟨126, true, (105967/500000)⟩, ⟨15, true, (115369/1000000)⟩, ⟨13, true, (28771/200000)⟩, ⟨248, true, (326867/1000000)⟩, ⟨237, true, (184253/500000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 23, 25, 28, 31, 32, 34, 35, 36, 38, 39, 41, 51, 54, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 24, 52, 53, 14, 30], ⟨236, true, (11743/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 25, 53, 54, 14, 48], ⟨146, false, (232351/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [37, 10, 53, 55, 56, 18], ⟨356, true, (35769/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 10, 50, 52, 28, 8, 7], ⟨67, true, (37679/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [37, 10, 50, 51, 23, 18, 22], ⟨237, true, (23049/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [38, 11, 51, 52, 65, 31, 26], ⟨267, true, (154173/1000000)⟩⟩, ⟨.polynomial 62, [35, 47], ⟨48, true, (228611/1000000)⟩⟩, ⟨.polynomial 70, [7, 70, 65], ⟨28, true, (156759/500000)⟩⟩]
def state64 : List Endpoint := [⟨28, true, (156759/500000)⟩, ⟨48, true, (228611/1000000)⟩, ⟨267, true, (154173/1000000)⟩, ⟨237, true, (23049/62500)⟩, ⟨67, true, (37679/200000)⟩, ⟨356, true, (35769/250000)⟩, ⟨146, false, (232351/500000)⟩, ⟨236, true, (11743/100000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 41, [7, 30, 5], ⟨235, true, (226331/500000)⟩⟩, ⟨.polynomial 42, [69, 67, 12], ⟨248, true, (326899/1000000)⟩⟩, ⟨.polynomial 3, [12, 60, 56], ⟨349, true, (39079/100000)⟩⟩, ⟨.polynomial 43, [23, 61, 55], ⟨359, true, (172553/500000)⟩⟩, ⟨.polynomial 44, [65, 63, 20], ⟨139, true, (13427/31250)⟩⟩, ⟨.polynomial 64, [62, 60, 20], ⟨145, true, (140717/500000)⟩⟩, ⟨.polynomial 45, [61, 60, 20], ⟨149, true, (63003/200000)⟩⟩, ⟨.polynomial 46, [24, 61, 58], ⟨469, true, (163887/500000)⟩⟩]
def state65 : List Endpoint := [⟨469, true, (163887/500000)⟩, ⟨149, true, (63003/200000)⟩, ⟨145, true, (140717/500000)⟩, ⟨139, true, (13427/31250)⟩, ⟨359, true, (172553/500000)⟩, ⟨349, true, (39079/100000)⟩, ⟨248, true, (326899/1000000)⟩, ⟨235, true, (226331/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 65, [82, 69, 44, 13, 52], ⟨36, true, (97997/1000000)⟩⟩, ⟨.polynomial 47, [31, 69, 12, 70, 28], ⟨236, true, (29369/250000)⟩⟩, ⟨.polynomial 7, [74, 69, 7, 71, 53], ⟨346, true, (128891/1000000)⟩⟩, ⟨.polynomial 8, [73, 70, 7, 72, 54], ⟨356, true, (3577/25000)⟩⟩, ⟨.polynomial 49, [81, 30, 80, 6, 18], ⟨245, true, (58791/250000)⟩⟩, ⟨.polynomial 11, [87, 80, 86, 12, 63], ⟨357, true, (19889/125000)⟩⟩, ⟨.polynomial 66, [49, 0, 87, 76, 62], ⟨157, true, (19087/200000)⟩⟩, ⟨.polynomial 51, [90, 10, 87, 37, 60], ⟨13, true, (71971/500000)⟩⟩]
def state66 : List Endpoint := [⟨13, true, (71971/500000)⟩, ⟨157, true, (19087/200000)⟩, ⟨357, true, (19889/125000)⟩, ⟨245, true, (58791/250000)⟩, ⟨356, true, (3577/25000)⟩, ⟨346, true, (128891/1000000)⟩, ⟨236, true, (29369/250000)⟩, ⟨36, true, (97997/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 12, [91, 9, 88, 85, 61], ⟨14, true, (80521/500000)⟩⟩, ⟨.polynomial 13, [1, 70, 89, 79, 60], ⟨15, true, (115381/1000000)⟩⟩, ⟨.polynomial 52, [40, 31, 79, 46, 8, 0, 66], ⟨126, true, (53011/250000)⟩⟩, ⟨.polynomial 53, [41, 92, 42, 47, 22, 1, 67], ⟨127, true, (51327/200000)⟩⟩, ⟨.polynomial 16, [81, 51, 80, 89, 43, 88, 67], ⟨167, true, (34461/200000)⟩⟩, ⟨.polynomial 67, [86, 1, 15, 24, 85, 88, 65], ⟨247, true, (6771/31250)⟩⟩, ⟨.polynomial 19, [5, 8, 77, 96, 31, 87, 66], ⟨47, true, (7507/62500)⟩⟩, ⟨.polynomial 55, [10, 84, 41, 45, 91, 85, 44], ⟨256, true, (96109/500000)⟩⟩]
def state67 : List Endpoint := [⟨256, true, (96109/500000)⟩, ⟨47, true, (7507/62500)⟩, ⟨247, true, (6771/31250)⟩, ⟨167, true, (34461/200000)⟩, ⟨127, true, (51327/200000)⟩, ⟨126, true, (53011/250000)⟩, ⟨15, true, (115381/1000000)⟩, ⟨14, true, (80521/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨256, true, (96109/500000)⟩, ⟨47, true, (7507/62500)⟩, ⟨247, true, (6771/31250)⟩, ⟨167, true, (34461/200000)⟩, ⟨127, true, (51327/200000)⟩, ⟨126, true, (53011/250000)⟩, ⟨15, true, (115381/1000000)⟩, ⟨14, true, (80521/500000)⟩, ⟨13, true, (71971/500000)⟩, ⟨157, true, (19087/200000)⟩, ⟨245, true, (58791/250000)⟩, ⟨356, true, (3577/25000)⟩, ⟨346, true, (128891/1000000)⟩, ⟨236, true, (29369/250000)⟩, ⟨36, true, (97997/1000000)⟩, ⟨469, true, (163887/500000)⟩, ⟨139, true, (13427/31250)⟩, ⟨248, true, (326899/1000000)⟩, ⟨28, true, (156759/500000)⟩, ⟨48, true, (228611/1000000)⟩, ⟨267, true, (154173/1000000)⟩, ⟨67, true, (37679/200000)⟩, ⟨146, false, (232351/500000)⟩, ⟨26, true, (63759/500000)⟩, ⟨56, true, (389073/1000000)⟩, ⟨179, true, (25803/200000)⟩, ⟨134, false, (28743/40000)⟩, ⟨123, true, (13571/40000)⟩, ⟨249, true, (48689/100000)⟩, ⟨25, true, (207703/500000)⟩, ⟨237, false, (579691/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨28, false, (1085910859/1953125000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 22, 24, 25, 26, 28, 30, 32, 37, 38, 45, 46, 49, 52, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 57, [59, 16, 15, 27, 28, 52, 26], ⟨269, true, (273381/1000000)⟩⟩, ⟨.polynomial 22, [30, 47, 59, 8, 65, 61, 34], ⟨27, true, (22941/100000)⟩⟩, ⟨.polynomial 58, [62, 44, 7, 47, 61, 27, 24], ⟨279, true, (177379/1000000)⟩⟩, ⟨.polynomial 25, [1, 67, 61], ⟨25, true, (41541/100000)⟩⟩, ⟨.polynomial 26, [18, 25, 55], ⟨37, true, (5928/15625)⟩⟩, ⟨.polynomial 27, [6, 69, 53], ⟨45, true, (4783/15625)⟩⟩, ⟨.polynomial 29, [19, 65, 18], ⟨234, true, (339367/1000000)⟩⟩, ⟨.polynomial 30, [20, 7, 18], ⟨235, true, (226387/500000)⟩⟩]
def state68 : List Endpoint := [⟨235, true, (226387/500000)⟩, ⟨234, true, (339367/1000000)⟩, ⟨45, true, (4783/15625)⟩, ⟨37, true, (5928/15625)⟩, ⟨25, true, (41541/100000)⟩, ⟨279, true, (177379/1000000)⟩, ⟨27, true, (22941/100000)⟩, ⟨269, true, (273381/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 60, [21, 7, 58], ⟨239, true, (483857/1000000)⟩⟩, ⟨.polynomial 61, [11, 6, 54], ⟨249, true, (487051/1000000)⟩⟩, ⟨.polynomial 34, [62, 61, 13], ⟨137, true, (71661/200000)⟩⟩, ⟨.polynomial 68, [59, 57, 20], ⟨145, true, (56287/200000)⟩⟩, ⟨.polynomial 36, [5], ⟨123, true, (339367/1000000)⟩⟩, ⟨.polynomial 38, [1], ⟨134, false, (143713/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [55, 72, 78, 12, 79, 6], ⟨357, true, (19891/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [56, 73, 79, 13, 23, 2, 50], ⟨137, false, (560507/1000000)⟩⟩]
def state69 : List Endpoint := [⟨137, false, (560507/1000000)⟩, ⟨357, true, (19891/125000)⟩, ⟨134, false, (143713/200000)⟩, ⟨123, true, (339367/1000000)⟩, ⟨145, true, (56287/200000)⟩, ⟨137, true, (71661/200000)⟩, ⟨249, true, (487051/1000000)⟩, ⟨239, true, (483857/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 74, 80, 14, 35, 33, 63], ⟨478, true, (144273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [57, 74, 79, 40, 11, 27, 64], ⟨456, true, (152427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 75, 80, 41, 19, 20, 1], ⟨467, true, (28361/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 30, 43, 33, 82, 35, 63], ⟨169, true, (48759/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [59, 5, 84, 15, 26, 73], ⟨157, true, (95439/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 6, 85, 16, 84, 37, 65], ⟨179, true, (32261/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 34, 81, 35, 18, 87, 16], ⟨56, true, (97271/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 74, 43, 36, 40, 77, 6], ⟨468, true, (28183/200000)⟩⟩]
def state70 : List Endpoint := [⟨468, true, (28183/200000)⟩, ⟨56, true, (97271/250000)⟩, ⟨179, true, (32261/250000)⟩, ⟨157, true, (95439/1000000)⟩, ⟨169, true, (48759/200000)⟩, ⟨467, true, (28361/200000)⟩, ⟨456, true, (152427/1000000)⟩, ⟨478, true, (144273/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨468, true, (28183/200000)⟩, ⟨56, true, (97271/250000)⟩, ⟨179, true, (32261/250000)⟩, ⟨157, true, (95439/1000000)⟩, ⟨169, true, (48759/200000)⟩, ⟨467, true, (28361/200000)⟩, ⟨456, true, (152427/1000000)⟩, ⟨137, false, (560507/1000000)⟩, ⟨357, true, (19891/125000)⟩, ⟨134, false, (143713/200000)⟩, ⟨123, true, (339367/1000000)⟩, ⟨137, true, (71661/200000)⟩, ⟨249, true, (487051/1000000)⟩, ⟨239, true, (483857/1000000)⟩, ⟨234, true, (339367/1000000)⟩, ⟨25, true, (41541/100000)⟩, ⟨247, true, (6771/31250)⟩, ⟨167, true, (34461/200000)⟩, ⟨127, true, (51327/200000)⟩, ⟨28, true, (156759/500000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (45473/100000)⟩, ⟨145, false, (45473/100000)⟩, ⟨139, false, (67540130997/100000000000)⟩, ⟨135, false, (868639/1000000)⟩, ⟨129, false, (31050211313/62500000000)⟩, ⟨125, false, (794439463381/1000000000000)⟩, ⟨234, false, (24182038881/40000000000)⟩, ⟨35, false, (868639/1000000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54527/100000)⟩, ⟨345, true, (131361/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (54527/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 17, 20, 26, 27, 28, 42, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [26, 3, 18, 45, 14, 43, 42], ⟨347, true, (204803/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [8, 18, 39, 40, 10, 35], ⟨146, false, (116171/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [23, 4, 35, 36, 16, 12, 15], ⟨237, true, (368917/1000000)⟩⟩, ⟨.polynomial 42, [49, 47, 3], ⟨248, true, (65383/200000)⟩⟩, ⟨.polynomial 3, [3, 40, 37], ⟨349, true, (390803/1000000)⟩⟩, ⟨.polynomial 43, [13, 41, 36], ⟨359, true, (43141/125000)⟩⟩, ⟨.polynomial 44, [45, 43, 10], ⟨139, true, (85959/200000)⟩⟩, ⟨.polynomial 64, [42, 41, 10], ⟨145, true, (281439/1000000)⟩⟩]
def state71 : List Endpoint := [⟨145, true, (281439/1000000)⟩, ⟨139, true, (85959/200000)⟩, ⟨359, true, (43141/125000)⟩, ⟨349, true, (390803/1000000)⟩, ⟨248, true, (65383/200000)⟩, ⟨237, true, (368917/1000000)⟩, ⟨146, false, (116171/250000)⟩, ⟨347, true, (204803/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 45, [42, 41, 10], ⟨149, true, (78761/250000)⟩⟩, ⟨.polynomial 46, [14, 42, 39], ⟨469, true, (65561/200000)⟩⟩, ⟨.polynomial 47, [20, 48, 7, 49, 17], ⟨236, true, (117519/1000000)⟩⟩, ⟨.polynomial 7, [53, 48, 6, 50, 34], ⟨346, true, (128893/1000000)⟩⟩, ⟨.polynomial 8, [52, 49, 6, 51, 35], ⟨356, true, (143083/1000000)⟩⟩, ⟨.polynomial 49, [60, 19, 59, 5, 11], ⟨245, true, (235187/1000000)⟩⟩, ⟨.polynomial 51, [67, 7, 64, 24, 39], ⟨13, true, (8999/62500)⟩⟩, ⟨.polynomial 12, [68, 6, 65, 62, 40], ⟨14, true, (20131/125000)⟩⟩]
def state72 : List Endpoint := [⟨14, true, (20131/125000)⟩, ⟨13, true, (8999/62500)⟩, ⟨245, true, (235187/1000000)⟩, ⟨356, true, (143083/1000000)⟩, ⟨346, true, (128893/1000000)⟩, ⟨236, true, (117519/1000000)⟩, ⟨469, true, (65561/200000)⟩, ⟨149, true, (78761/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 13, [1, 48, 66, 56, 39], ⟨15, true, (57693/500000)⟩⟩, ⟨.polynomial 52, [27, 18, 56, 32, 6, 0, 45], ⟨126, true, (3314/15625)⟩⟩, ⟨.polynomial 16, [57, 34, 56, 65, 29, 64, 45], ⟨167, true, (172331/1000000)⟩⟩, ⟨.polynomial 55, [5, 58, 25, 29, 65, 59, 28], ⟨256, true, (24031/125000)⟩⟩, ⟨.polynomial 57, [66, 13, 10, 30, 32, 59, 29], ⟨269, true, (273479/1000000)⟩⟩, ⟨.polynomial 22, [36, 55, 66, 5, 72, 68, 43], ⟨27, true, (57353/250000)⟩⟩, ⟨.polynomial 58, [69, 52, 4, 55, 68, 24, 20], ⟨279, true, (88701/500000)⟩⟩, ⟨.polynomial 29, [12, 69, 11], ⟨234, true, (84853/250000)⟩⟩]
def state73 : List Endpoint := [⟨234, true, (84853/250000)⟩, ⟨279, true, (88701/500000)⟩, ⟨27, true, (57353/250000)⟩, ⟨269, true, (273479/1000000)⟩, ⟨256, true, (24031/125000)⟩, ⟨167, true, (172331/1000000)⟩, ⟨126, true, (3314/15625)⟩, ⟨15, true, (57693/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨234, true, (84853/250000)⟩, ⟨279, true, (88701/500000)⟩, ⟨27, true, (57353/250000)⟩, ⟨269, true, (273479/1000000)⟩, ⟨256, true, (24031/125000)⟩, ⟨167, true, (172331/1000000)⟩, ⟨13, true, (8999/62500)⟩, ⟨356, true, (143083/1000000)⟩, ⟨236, true, (117519/1000000)⟩, ⟨149, true, (78761/250000)⟩, ⟨145, true, (281439/1000000)⟩, ⟨248, true, (65383/200000)⟩, ⟨237, true, (368917/1000000)⟩, ⟨28, true, (156759/500000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (868639/1000000)⟩, ⟨25, false, (20944183211/31250000000)⟩, ⟨579, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 9, 11, 13, 15, 16, 20, 21, 43, 44, 48, 53, 55, 58, 61, 62, 63, 65, 69, 70, 72, 73, 74, 75, 76, 77] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 30, [8, 4, 7], ⟨235, true, (9057/20000)⟩⟩, ⟨.polynomial 60, [9, 4, 20], ⟨239, true, (241999/500000)⟩⟩, ⟨.polynomial 71, [25, 3, 19], ⟨259, true, (181701/500000)⟩⟩, ⟨.polynomial 36, [3], ⟨123, true, (84853/250000)⟩⟩, ⟨.polynomial 38, [14], ⟨134, false, (718561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [21, 28, 33, 7, 34, 4], ⟨357, true, (79569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [22, 29, 34, 8, 12, 2, 21], ⟨137, false, (112099/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [0, 12, 27, 28, 3, 19], ⟨236, true, (117529/1000000)⟩⟩]
def state74 : List Endpoint := [⟨236, true, (117529/1000000)⟩, ⟨137, false, (112099/200000)⟩, ⟨357, true, (79569/500000)⟩, ⟨134, false, (718561/1000000)⟩, ⟨123, true, (84853/250000)⟩, ⟨259, true, (181701/500000)⟩, ⟨239, true, (241999/500000)⟩, ⟨235, true, (9057/20000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-156759/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-241999/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-65383/200000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-181701/500000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((718561/1000000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-78761/250000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-117529/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-79569/500000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-273479/1000000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-88701/500000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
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

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (156759/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((156759/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨239, true, (241999/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((241999/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (65383/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((65383/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (181701/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((181701/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (718561/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((718561/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (78761/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((78761/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (117529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((117529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (79569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((79569/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (273479/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((273479/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (88701/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((88701/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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

def terminalBox : Box := [((60013/250000),(142211/250000)), ((6449/40000),(37991/100000)), ((160973/250000),(215699/250000)), ((556919/1000000),(809963/1000000)), ((34813/62500),(215699/250000)), ((556919/1000000),(163377/200000)), ((447923/1000000),(710031/1000000)), ((33399/200000),(82567/200000)), ((21081/62500),(35237/50000)), ((323147/500000),(867901/1000000)), ((815867/1000000),1), ((66071/500000),(17007/40000)), ((6449/40000),(250253/500000)), ((434169/500000),1)]

def box0 : Box := [((105627/500000),(17867/31250)), ((147947/1000000),(384641/1000000)), ((126389/200000),(868639/1000000)), ((54527/100000),(836199/1000000)), ((272581/500000),(868639/1000000)), ((54527/100000),(839857/1000000)), ((412361/1000000),(45139/62500)), ((38297/250000),(435311/1000000)), ((157021/500000),(89667/125000)), ((634343/1000000),(871811/1000000)), ((155803/200000),1), ((64521/500000),(11313/25000)), ((147947/1000000),(505237/1000000)), ((854997/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(105627/500000)⟩, ⟨1,1,true,(147947/1000000)⟩, ⟨2,12,true,(147947/1000000)⟩, ⟨3,11,true,(64521/500000)⟩, ⟨4,1,false,(384641/1000000)⟩, ⟨4,2,true,(126389/200000)⟩, ⟨5,11,false,(11313/25000)⟩, ⟨6,12,false,(505237/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((105627/500000),(17867/31250)), ((147947/1000000),(384641/1000000)), ((126389/200000),(108561/125000)), ((54527/100000),(819489/1000000)), ((109697/200000),(868639/1000000)), ((54527/100000),(2069/2500)), ((412361/1000000),(45139/62500)), ((20389/125000),(435311/1000000)), ((157021/500000),(89667/125000)), ((634343/1000000),(435479/500000)), ((19999/25000),1), ((64521/500000),(11313/25000)), ((147947/1000000),(505237/1000000)), ((430157/500000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(108561/125000)⟩, ⟨7,10,true,(19999/25000)⟩, ⟨8,4,true,(109697/200000)⟩, ⟨9,3,false,(819489/1000000)⟩, ⟨10,5,false,(2069/2500)⟩, ⟨10,13,true,(430157/500000)⟩, ⟨11,7,true,(20389/125000)⟩, ⟨12,9,false,(435479/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((105627/500000),(17867/31250)), ((147947/1000000),(384641/1000000)), ((126389/200000),(108561/125000)), ((54527/100000),(819489/1000000)), ((109697/200000),(108561/125000)), ((54527/100000),(2069/2500)), ((17241/40000),(358119/500000)), ((20389/125000),(857/2000)), ((325349/1000000),(354741/500000)), ((63827/100000),(435479/500000)), ((19999/25000),1), ((64521/500000),(11313/25000)), ((147947/1000000),(505237/1000000)), ((430157/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(354741/500000)⟩, ⟨14,6,true,(210713/500000)⟩, ⟨15,8,true,(325349/1000000)⟩, ⟨16,9,true,(63827/100000)⟩, ⟨17,7,false,(857/2000)⟩, ⟨18,6,true,(17241/40000)⟩, ⟨19,6,false,(358119/500000)⟩, ⟨20,4,false,(108561/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((105627/500000),(142523/250000)), ((150889/1000000),(384641/1000000)), ((126389/200000),(8653/10000)), ((549263/1000000),(819489/1000000)), ((109697/200000),(8653/10000)), ((549263/1000000),(2069/2500)), ((17241/40000),(358119/500000)), ((20389/125000),(857/2000)), ((325349/1000000),(354741/500000)), ((63827/100000),(435479/500000)), ((19999/25000),1), ((129069/1000000),(11313/25000)), ((150889/1000000),(505237/1000000)), ((430157/500000),1)]
def cutGroup3 : List Cut := [⟨21,11,true,(129069/1000000)⟩, ⟨22,2,false,(8653/10000)⟩, ⟨23,4,false,(8653/10000)⟩, ⟨24,12,true,(150889/1000000)⟩, ⟨25,1,true,(150889/1000000)⟩, ⟨26,0,false,(142523/250000)⟩, ⟨27,3,true,(549263/1000000)⟩, ⟨28,5,true,(549263/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((28329/125000),(142523/250000)), ((619/4000),(190651/500000)), ((159687/250000),(8653/10000)), ((549263/1000000),(819489/1000000)), ((109697/200000),(8653/10000)), ((549263/1000000),(2069/2500)), ((17241/40000),(358119/500000)), ((20389/125000),(857/2000)), ((325349/1000000),(354741/500000)), ((63827/100000),(435479/500000)), ((19999/25000),1), ((32721/250000),(216361/500000)), ((619/4000),(250949/500000)), ((430157/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(28329/125000)⟩, ⟨1,1,true,(619/4000)⟩, ⟨2,12,true,(619/4000)⟩, ⟨3,11,true,(32721/250000)⟩, ⟨4,1,false,(190651/500000)⟩, ⟨4,2,true,(159687/250000)⟩, ⟨5,11,false,(216361/500000)⟩, ⟨6,12,false,(250949/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((28329/125000),(142523/250000)), ((619/4000),(190651/500000)), ((159687/250000),(172989/200000)), ((549263/1000000),(81431/100000)), ((276859/500000),(8653/10000)), ((549263/1000000),(205421/250000)), ((17241/40000),(358119/500000)), ((10343/62500),(857/2000)), ((325349/1000000),(354741/500000)), ((63827/100000),(217279/250000)), ((80993/100000),1), ((32721/250000),(216361/500000)), ((619/4000),(250949/500000)), ((864307/1000000),1)]
def cutGroup5 : List Cut := [⟨7,2,false,(172989/200000)⟩, ⟨7,10,true,(80993/100000)⟩, ⟨8,4,true,(276859/500000)⟩, ⟨9,3,false,(81431/100000)⟩, ⟨10,5,false,(205421/250000)⟩, ⟨10,13,true,(864307/1000000)⟩, ⟨11,7,true,(10343/62500)⟩, ⟨12,9,false,(217279/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((28329/125000),(142523/250000)), ((619/4000),(190651/500000)), ((159687/250000),(172989/200000)), ((549263/1000000),(81431/100000)), ((276859/500000),(172989/200000)), ((549263/1000000),(205421/250000)), ((110183/250000),(355933/500000)), ((10343/62500),(417883/1000000)), ((41519/125000),(176529/250000)), ((642263/1000000),(217279/250000)), ((80993/100000),1), ((130949/1000000),(216361/500000)), ((619/4000),(250949/500000)), ((864307/1000000),1)]
def cutGroup6 : List Cut := [⟨13,8,false,(176529/250000)⟩, ⟨15,8,true,(41519/125000)⟩, ⟨16,9,true,(642263/1000000)⟩, ⟨17,7,false,(417883/1000000)⟩, ⟨18,6,true,(110183/250000)⟩, ⟨19,6,false,(355933/500000)⟩, ⟨20,4,false,(172989/200000)⟩, ⟨21,11,true,(130949/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((60013/250000),(569399/1000000)), ((2442/15625),(190651/500000)), ((159687/250000),(215977/250000)), ((276647/500000),(81431/100000)), ((276859/500000),(215977/250000)), ((276647/500000),(205421/250000)), ((110183/250000),(355933/500000)), ((10343/62500),(417883/1000000)), ((41519/125000),(176529/250000)), ((642263/1000000),(217279/250000)), ((80993/100000),1), ((130949/1000000),(216361/500000)), ((2442/15625),(250949/500000)), ((864307/1000000),1)]
def cutGroup7 : List Cut := [⟨22,2,false,(215977/250000)⟩, ⟨23,4,false,(215977/250000)⟩, ⟨24,12,true,(2442/15625)⟩, ⟨25,1,true,(2442/15625)⟩, ⟨26,0,false,(569399/1000000)⟩, ⟨27,3,true,(276647/500000)⟩, ⟨28,5,true,(276647/500000)⟩, ⟨0,0,true,(60013/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((60013/250000),(569399/1000000)), ((79947/500000),(37991/100000)), ((160973/250000),(863679/1000000)), ((276647/500000),(81431/100000)), ((276859/500000),(215977/250000)), ((276647/500000),(205421/250000)), ((110183/250000),(355933/500000)), ((10343/62500),(417883/1000000)), ((41519/125000),(176529/250000)), ((642263/1000000),(217279/250000)), ((80993/100000),1), ((132099/1000000),(17007/40000)), ((79947/500000),(250253/500000)), ((864307/1000000),1)]
def cutGroup8 : List Cut := [⟨1,1,true,(79947/500000)⟩, ⟨2,12,true,(79947/500000)⟩, ⟨3,11,true,(132099/1000000)⟩, ⟨4,1,false,(37991/100000)⟩, ⟨4,2,true,(160973/250000)⟩, ⟨5,11,false,(17007/40000)⟩, ⟨6,12,false,(250253/500000)⟩, ⟨7,2,false,(863679/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((60013/250000),(569399/1000000)), ((79947/500000),(37991/100000)), ((160973/250000),(863679/1000000)), ((276647/500000),(809963/1000000)), ((34813/62500),(215977/250000)), ((276647/500000),(163377/200000)), ((110183/250000),(355933/500000)), ((33399/200000),(417883/1000000)), ((41519/125000),(35237/50000)), ((642263/1000000),(867901/1000000)), ((815867/1000000),1), ((132099/1000000),(17007/40000)), ((79947/500000),(250253/500000)), ((434169/500000),1)]
def cutGroup9 : List Cut := [⟨7,10,true,(815867/1000000)⟩, ⟨8,4,true,(34813/62500)⟩, ⟨9,3,false,(809963/1000000)⟩, ⟨10,5,false,(163377/200000)⟩, ⟨10,13,true,(434169/500000)⟩, ⟨11,7,true,(33399/200000)⟩, ⟨12,9,false,(867901/1000000)⟩, ⟨13,8,false,(35237/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((60013/250000),(569399/1000000)), ((79947/500000),(37991/100000)), ((160973/250000),(215699/250000)), ((276647/500000),(809963/1000000)), ((34813/62500),(863679/1000000)), ((276647/500000),(163377/200000)), ((447923/1000000),(710031/1000000)), ((33399/200000),(82567/200000)), ((21081/62500),(35237/50000)), ((323147/500000),(867901/1000000)), ((815867/1000000),1), ((66071/500000),(17007/40000)), ((79947/500000),(250253/500000)), ((434169/500000),1)]
def cutGroup10 : List Cut := [⟨15,8,true,(21081/62500)⟩, ⟨16,9,true,(323147/500000)⟩, ⟨17,7,false,(82567/200000)⟩, ⟨18,6,true,(447923/1000000)⟩, ⟨19,6,false,(710031/1000000)⟩, ⟨20,4,false,(863679/1000000)⟩, ⟨21,11,true,(66071/500000)⟩, ⟨22,2,false,(215699/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,4,false,(215699/250000)⟩, ⟨24,12,true,(6449/40000)⟩, ⟨25,1,true,(6449/40000)⟩, ⟨26,0,false,(142211/250000)⟩, ⟨27,3,true,(556919/1000000)⟩, ⟨28,5,true,(556919/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((11489424849/125000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-30217280153/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((30850982759/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((4623810203/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-159302801987/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-55823939087/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-20373641981/200000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-101320802397/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-202256035399/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-35911699527/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-162270949507/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-19190710001/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((240429899/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht13 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((66102981549/100000000000))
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

def seeds : List Endpoint := [⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨349, false, (747050411321/1000000000000)⟩, ⟨134, false, (101553497447/125000000000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨249, false, (33551/40000)⟩, ⟨248, false, (22741572371/40000000000)⟩, ⟨245, false, (618355927423/1000000000000)⟩, ⟨239, false, (701571/1000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨235, false, (701571/1000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨45, false, (36465659129/62500000000)⟩, ⟨38, false, (119084170063/250000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨34, false, (194220127181/250000000000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨24, false, (66044751929/100000000000)⟩, ⟨23, false, (99771113481/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (21918477793/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (2208731393/12500000000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (292994803703/1000000000000)⟩, ⟨127, true, (202256035399/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (55096176559/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨245, true, (114485103391/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (159302801987/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (107947683651/250000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (111020031591/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (73232472921/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (11645555283/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (443081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((443081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (443081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((443081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (66102981549/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((66102981549/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (14116651617/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((14116651617/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (215699/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((215699/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (747050411321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((747050411321/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (101553497447/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((101553497447/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (23921153173/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((23921153173/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (393237721407/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((393237721407/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (77437233011/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((77437233011/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (33551/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((33551/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (22741572371/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((22741572371/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (618355927423/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((618355927423/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (701571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((701571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (114620565267/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((114620565267/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (701571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((701571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (568246551873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((568246551873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (36465659129/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((36465659129/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (119084170063/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((119084170063/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (215699/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((215699/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (194220127181/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((194220127181/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (21827238619/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((21827238619/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (81824600473/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((81824600473/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (66044751929/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((66044751929/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (99771113481/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((99771113481/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (21918477793/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-21918477793/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (2208731393/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-2208731393/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (556919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-556919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (34301/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-34301/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (292994803703/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-292994803703/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (202256035399/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-202256035399/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (55096176559/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-55096176559/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (556919/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-556919/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (114485103391/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-114485103391/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (159302801987/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-159302801987/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (107947683651/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-107947683651/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (111020031591/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-111020031591/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (73232472921/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-73232472921/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (11645555283/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11645555283/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,6,8⟩
def clause : Clause := [[(-1,[24, 268]), (1,[26, 248]), (-1,[28, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,2,4,5⟩
def clause : Clause := [[(-1,[28, 458]), (1,[48, 258]), (-1,[58, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(-1,[124, 469]), (-1,[246, 149]), (1,[249, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (-1,[469, 123]), (1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(1,[26, 138]), (-1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 67, 53], ⟨25, true, (20779/62500)⟩⟩, ⟨.polynomial 1, [72, 63, 39], ⟨39, true, (172651/500000)⟩⟩, ⟨.polynomial 2, [55, 54, 31], ⟨125, true, (12133/31250)⟩⟩, ⟨.polynomial 3, [50, 40, 33], ⟨349, true, (181349/500000)⟩⟩, ⟨.polynomial 4, [82, 73, 80, 76, 26], ⟨13, true, (11181/100000)⟩⟩, ⟨.polynomial 5, [82, 55, 79, 61, 16], ⟨26, true, (93261/1000000)⟩⟩, ⟨.polynomial 6, [63, 56, 62, 57, 17], ⟨126, true, (69513/500000)⟩⟩, ⟨.polynomial 7, [77, 3, 5, 53, 27], ⟨389, true, (171591/1000000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (171591/1000000)⟩, ⟨126, true, (69513/500000)⟩, ⟨26, true, (93261/1000000)⟩, ⟨13, true, (11181/100000)⟩, ⟨349, true, (181349/500000)⟩, ⟨125, true, (12133/31250)⟩, ⟨39, true, (172651/500000)⟩, ⟨25, true, (20779/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 46, 4, 51, 10], ⟨346, true, (6469/50000)⟩⟩, ⟨.polynomial 9, [54, 47, 53, 52, 11], ⟨356, true, (13689/100000)⟩⟩, ⟨.polynomial 10, [67, 43, 65, 46, 22], ⟨148, true, (209643/1000000)⟩⟩, ⟨.polynomial 11, [68, 41, 65, 43, 11], ⟨247, true, (3272/15625)⟩⟩, ⟨.polynomial 12, [84, 65, 79, 73, 34], ⟨357, true, (34559/250000)⟩⟩, ⟨.polynomial 13, [89, 44, 77, 70, 20], ⟨14, true, (162493/1000000)⟩⟩, ⟨.polynomial 14, [9, 42, 78, 59, 16], ⟨15, true, (113369/1000000)⟩⟩, ⟨.polynomial 15, [89, 48, 81, 70, 23], ⟨48, true, (23271/125000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (23271/125000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨14, true, (162493/1000000)⟩, ⟨357, true, (34559/250000)⟩, ⟨247, true, (3272/15625)⟩, ⟨148, true, (209643/1000000)⟩, ⟨356, true, (13689/100000)⟩, ⟨346, true, (6469/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [59, 4, 56, 73, 58, 72, 32], ⟨167, true, (171079/1000000)⟩⟩, ⟨.polynomial 17, [60, 71, 55, 74, 58, 73, 33], ⟨169, true, (13059/62500)⟩⟩, ⟨.polynomial 18, [67, 11, 54, 78, 63, 74, 24], ⟨256, true, (134859/1000000)⟩⟩, ⟨.polynomial 19, [5, 6, 51, 91, 84, 68, 23], ⟨47, true, (115629/1000000)⟩⟩, ⟨.polynomial 20, [77, 10, 13, 69, 76, 65, 35], ⟨146, true, (4557/20000)⟩⟩, ⟨.polynomial 21, [77, 13, 71, 17, 76, 59, 34], ⟨468, true, (107809/1000000)⟩⟩, ⟨.polynomial 22, [21, 54, 75, 8, 89, 79, 23], ⟨27, true, (110391/500000)⟩⟩, ⟨.polynomial 23, [91, 55, 50, 9, 90, 2, 24], ⟨67, true, (140491/1000000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (140491/1000000)⟩, ⟨27, true, (110391/500000)⟩, ⟨468, true, (107809/1000000)⟩, ⟨146, true, (4557/20000)⟩, ⟨47, true, (115629/1000000)⟩, ⟨256, true, (134859/1000000)⟩, ⟨169, true, (13059/62500)⟩, ⟨167, true, (171079/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨67, true, (140491/1000000)⟩, ⟨27, true, (110391/500000)⟩, ⟨468, true, (107809/1000000)⟩, ⟨47, true, (115629/1000000)⟩, ⟨256, true, (134859/1000000)⟩, ⟨169, true, (13059/62500)⟩, ⟨167, true, (171079/1000000)⟩, ⟨48, true, (23271/125000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨14, true, (162493/1000000)⟩, ⟨357, true, (34559/250000)⟩, ⟨148, true, (209643/1000000)⟩, ⟨356, true, (13689/100000)⟩, ⟨346, true, (6469/50000)⟩, ⟨26, true, (93261/1000000)⟩, ⟨125, true, (12133/31250)⟩, ⟨25, true, (20779/62500)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨349, false, (747050411321/1000000000000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨249, false, (33551/40000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨235, false, (701571/1000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨45, false, (36465659129/62500000000)⟩, ⟨38, false, (119084170063/250000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨24, false, (66044751929/100000000000)⟩, ⟨23, false, (99771113481/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (21918477793/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨127, true, (202256035399/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨245, true, (114485103391/500000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (111020031591/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 69, 70, 72, 73, 74, 76, 77, 80, 81, 82, 83, 84, 87, 88, 91, 95, 96, 97, 100, 102] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [70, 44, 67, 58, 16, 13, 28], ⟨46, true, (33567/200000)⟩⟩, ⟨.polynomial 25, [2, 66, 58], ⟨25, true, (203391/500000)⟩⟩, ⟨.polynomial 26, [68, 2, 51], ⟨37, true, (326491/1000000)⟩⟩, ⟨.polynomial 27, [6, 68, 46], ⟨45, true, (301629/1000000)⟩⟩, ⟨.polynomial 28, [66, 62, 17], ⟨234, true, (15769/50000)⟩⟩, ⟨.polynomial 29, [67, 9, 17], ⟨235, true, (364749/1000000)⟩⟩, ⟨.polynomial 30, [64, 61, 8], ⟨248, true, (293809/1000000)⟩⟩, ⟨.polynomial 31, [17, 53, 45], ⟨359, true, (81059/250000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (81059/250000)⟩, ⟨248, true, (293809/1000000)⟩, ⟨235, true, (364749/1000000)⟩, ⟨234, true, (15769/50000)⟩, ⟨45, true, (301629/1000000)⟩, ⟨37, true, (326491/1000000)⟩, ⟨25, true, (203391/500000)⟩, ⟨46, true, (33567/200000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [58, 57, 14], ⟨137, true, (357079/1000000)⟩⟩, ⟨.polynomial 33, [59, 56, 14], ⟨139, true, (6171/15625)⟩⟩, ⟨.polynomial 34, [5], ⟨123, true, (15769/50000)⟩⟩, ⟨.polynomial 35, [19], ⟨13, true, (113369/1000000)⟩⟩, ⟨.polynomial 36, [57], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 37, [64], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [48, 71, 79, 15, 50, 42], ⟨237, false, (558923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [49, 72, 80, 16, 83, 10, 69], ⟨347, true, (51529/250000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (51529/250000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (113369/1000000)⟩, ⟨123, true, (15769/50000)⟩, ⟨139, true, (6171/15625)⟩, ⟨137, true, (357079/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 73, 81, 17, 83, 10], ⟨357, true, (75209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [51, 74, 82, 18, 5, 6, 38], ⟨137, false, (22269/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 75, 83, 19, 25, 11, 60], ⟨478, true, (26953/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 74, 82, 33, 15, 79, 61], ⟨456, true, (151729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [52, 3, 85, 17, 28, 71], ⟨157, true, (9457/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 4, 86, 18, 85, 11, 60], ⟨179, true, (62773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 70, 85, 88, 31, 75, 33], ⟨146, true, (124353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 71, 86, 89, 26, 7, 4], ⟨467, true, (137031/1000000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (137031/1000000)⟩, ⟨146, true, (124353/500000)⟩, ⟨179, true, (62773/500000)⟩, ⟨157, true, (9457/100000)⟩, ⟨456, true, (151729/1000000)⟩, ⟨478, true, (26953/200000)⟩, ⟨137, false, (22269/40000)⟩, ⟨357, true, (75209/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [54, 67, 89, 27, 38, 82, 28], ⟨267, true, (101337/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 38, 83, 87, 23, 92, 21], ⟨56, true, (194893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 39, 84, 88, 95, 14, 35], ⟨16, true, (53853/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [56, 40, 85, 89, 42, 78, 72], ⟨156, true, (74359/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [13, 77, 3, 90, 21, 80, 9], ⟨468, true, (66681/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 8, 85, 86, 24, 83, 82], ⟨347, true, (20937/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [17, 7, 80, 43, 52, 47], ⟨469, false, (119229/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [52, 3, 81, 43, 101, 29, 100], ⟨26, true, (63411/500000)⟩⟩]
def state6 : List Endpoint := [⟨26, true, (63411/500000)⟩, ⟨469, false, (119229/200000)⟩, ⟨347, true, (20937/100000)⟩, ⟨468, true, (66681/500000)⟩, ⟨156, true, (74359/200000)⟩, ⟨16, true, (53853/500000)⟩, ⟨56, true, (194893/500000)⟩, ⟨267, true, (101337/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [53, 11, 23, 15, 102, 30, 101], ⟨27, true, (111431/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [15, 39, 82, 83, 22, 94], ⟨236, true, (9929/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [16, 40, 83, 84, 21, 75], ⟨146, false, (464581/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [54, 40, 82, 85, 86, 27], ⟨356, true, (28651/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 15, 77, 79, 35, 10, 9], ⟨67, true, (89873/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 16, 78, 80, 32, 31, 26], ⟨237, true, (162871/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 75, 78, 14, 47, 11, 102], ⟨17, true, (21227/200000)⟩⟩, ⟨.polynomial 0, [6, 104, 96], ⟨25, true, (204431/500000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (204431/500000)⟩, ⟨17, true, (21227/200000)⟩, ⟨237, true, (162871/500000)⟩, ⟨67, true, (89873/500000)⟩, ⟨356, true, (28651/200000)⟩, ⟨146, false, (464581/1000000)⟩, ⟨236, true, (9929/100000)⟩, ⟨27, true, (111431/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨25, true, (204431/500000)⟩, ⟨17, true, (21227/200000)⟩, ⟨237, true, (162871/500000)⟩, ⟨67, true, (89873/500000)⟩, ⟨356, true, (28651/200000)⟩, ⟨146, false, (464581/1000000)⟩, ⟨236, true, (9929/100000)⟩, ⟨26, true, (63411/500000)⟩, ⟨347, true, (20937/100000)⟩, ⟨468, true, (66681/500000)⟩, ⟨56, true, (194893/500000)⟩, ⟨467, true, (137031/1000000)⟩, ⟨179, true, (62773/500000)⟩, ⟨157, true, (9457/100000)⟩, ⟨456, true, (151729/1000000)⟩, ⟨137, false, (22269/40000)⟩, ⟨357, true, (75209/500000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (15769/50000)⟩, ⟨139, true, (6171/15625)⟩, ⟨137, true, (357079/1000000)⟩, ⟨45, true, (301629/1000000)⟩, ⟨256, true, (134859/1000000)⟩, ⟨15, true, (113369/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨249, false, (33551/40000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨45, false, (36465659129/62500000000)⟩, ⟨38, false, (119084170063/250000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨24, false, (66044751929/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (111020031591/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 14, 16, 18, 19, 20, 22, 23, 25, 26, 27, 29, 30, 31, 36, 44, 48, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 103, 104, 105, 107, 108, 109, 110] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [7, 63, 59], ⟨28, true, (156411/500000)⟩⟩, ⟨.polynomial 39, [7, 25, 5], ⟨235, true, (94351/250000)⟩⟩, ⟨.polynomial 40, [63, 61, 11], ⟨248, true, (159681/500000)⟩⟩, ⟨.polynomial 3, [11, 53, 49], ⟨349, true, (39537/100000)⟩⟩, ⟨.polynomial 41, [20, 54, 48], ⟨359, true, (168209/500000)⟩⟩, ⟨.polynomial 42, [54, 52, 18], ⟨145, true, (28057/100000)⟩⟩, ⟨.polynomial 43, [53, 52, 18], ⟨149, true, (155773/500000)⟩⟩, ⟨.polynomial 44, [18, 53, 50], ⟨469, true, (323031/1000000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (323031/1000000)⟩, ⟨149, true, (155773/500000)⟩, ⟨145, true, (28057/100000)⟩, ⟨359, true, (168209/500000)⟩, ⟨349, true, (39537/100000)⟩, ⟨248, true, (159681/500000)⟩, ⟨235, true, (94351/250000)⟩, ⟨28, true, (156411/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [77, 33, 76, 74, 49], ⟨13, true, (7169/62500)⟩⟩, ⟨.polynomial 45, [75, 63, 0, 13, 39], ⟨36, true, (1877/20000)⟩⟩, ⟨.polynomial 46, [30, 63, 12, 64, 25], ⟨236, true, (53549/500000)⟩⟩, ⟨.polynomial 8, [68, 62, 7, 65, 39], ⟨346, true, (133977/1000000)⟩⟩, ⟨.polynomial 9, [67, 63, 7, 66, 40], ⟨356, true, (144969/1000000)⟩⟩, ⟨.polynomial 47, [80, 61, 36, 69, 31], ⟨48, true, (226637/1000000)⟩⟩, ⟨.polynomial 48, [76, 28, 75, 8, 19], ⟨245, true, (4761/20000)⟩⟩, ⟨.polynomial 49, [77, 7, 76, 8, 20], ⟨249, true, (281/625)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (281/625)⟩, ⟨245, true, (4761/20000)⟩, ⟨48, true, (226637/1000000)⟩, ⟨356, true, (144969/1000000)⟩, ⟨346, true, (133977/1000000)⟩, ⟨236, true, (53549/500000)⟩, ⟨36, true, (1877/20000)⟩, ⟨13, true, (7169/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [78, 62, 0, 63, 42], ⟨247, true, (105631/500000)⟩⟩, ⟨.polynomial 12, [83, 77, 82, 15, 58], ⟨357, true, (19027/125000)⟩⟩, ⟨.polynomial 50, [43, 0, 83, 73, 57], ⟨157, true, (47403/500000)⟩⟩, ⟨.polynomial 51, [87, 40, 83, 39, 50], ⟨13, true, (69039/500000)⟩⟩, ⟨.polynomial 13, [88, 13, 84, 82, 51], ⟨14, true, (168819/1000000)⟩⟩, ⟨.polynomial 14, [1, 66, 85, 76, 49], ⟨15, true, (14633/125000)⟩⟩, ⟨.polynomial 52, [42, 32, 76, 22, 11, 0, 61], ⟨126, true, (201081/1000000)⟩⟩, ⟨.polynomial 53, [43, 88, 45, 23, 25, 1, 62], ⟨127, true, (247403/1000000)⟩⟩]
def state10 : List Endpoint := [⟨127, true, (247403/1000000)⟩, ⟨126, true, (201081/1000000)⟩, ⟨15, true, (14633/125000)⟩, ⟨14, true, (168819/1000000)⟩, ⟨13, true, (69039/500000)⟩, ⟨157, true, (47403/500000)⟩, ⟨357, true, (19027/125000)⟩, ⟨247, true, (105631/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [9, 87, 72, 31, 21, 34, 56], ⟨46, true, (8057/40000)⟩⟩, ⟨.polynomial 16, [79, 8, 78, 87, 47, 86, 61], ⟨167, true, (184161/1000000)⟩⟩, ⟨.polynomial 17, [80, 10, 77, 88, 47, 87, 62], ⟨169, true, (45873/200000)⟩⟩, ⟨.polynomial 19, [6, 9, 74, 93, 28, 85, 57], ⟨47, true, (60733/500000)⟩⟩, ⟨.polynomial 55, [13, 82, 42, 48, 89, 83, 47], ⟨256, true, (5831/31250)⟩⟩, ⟨.polynomial 56, [90, 51, 40, 49, 12, 83, 48], ⟨267, true, (133249/1000000)⟩⟩, ⟨.polynomial 57, [91, 51, 22, 50, 14, 84, 49], ⟨269, true, (50047/200000)⟩⟩, ⟨.polynomial 22, [31, 78, 91, 10, 96, 93, 58], ⟨27, true, (47629/200000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (47629/200000)⟩, ⟨269, true, (50047/200000)⟩, ⟨267, true, (133249/1000000)⟩, ⟨256, true, (5831/31250)⟩, ⟨47, true, (60733/500000)⟩, ⟨169, true, (45873/200000)⟩, ⟨167, true, (184161/1000000)⟩, ⟨46, true, (8057/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [94, 95, 11, 91, 100, 41, 74], ⟨168, true, (30243/250000)⟩⟩, ⟨.polynomial 59, [95, 76, 10, 79, 94, 45, 38], ⟨279, true, (44217/250000)⟩⟩, ⟨.polynomial 25, [2, 99, 94], ⟨25, true, (84829/200000)⟩⟩, ⟨.polynomial 26, [25, 38, 88], ⟨37, true, (91649/250000)⟩⟩, ⟨.polynomial 27, [8, 101, 85], ⟨45, true, (153733/500000)⟩⟩, ⟨.polynomial 28, [26, 98, 25], ⟨234, true, (13363/40000)⟩⟩, ⟨.polynomial 29, [27, 9, 25], ⟨235, true, (438659/1000000)⟩⟩, ⟨.polynomial 60, [28, 9, 92], ⟨237, true, (333347/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (333347/1000000)⟩, ⟨235, true, (438659/1000000)⟩, ⟨234, true, (13363/40000)⟩, ⟨45, true, (153733/500000)⟩, ⟨37, true, (91649/250000)⟩, ⟨25, true, (84829/200000)⟩, ⟨279, true, (44217/250000)⟩, ⟨168, true, (30243/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [29, 9, 91], ⟨239, true, (450333/1000000)⟩⟩, ⟨.polynomial 62, [24, 7, 87], ⟨249, true, (48113/100000)⟩⟩, ⟨.polynomial 31, [24, 92, 86], ⟨359, true, (42277/125000)⟩⟩, ⟨.polynomial 32, [97, 96, 17], ⟨137, true, (370161/1000000)⟩⟩, ⟨.polynomial 33, [98, 95, 17], ⟨139, true, (83073/200000)⟩⟩, ⟨.polynomial 63, [94, 92, 26], ⟨145, true, (140403/500000)⟩⟩, ⟨.polynomial 34, [8], ⟨123, true, (13363/40000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (359597/500000)⟩⟩]
def state13 : List Endpoint := [⟨134, false, (359597/500000)⟩, ⟨123, true, (13363/40000)⟩, ⟨145, true, (140403/500000)⟩, ⟨139, true, (83073/200000)⟩, ⟨137, true, (370161/1000000)⟩, ⟨359, true, (42277/125000)⟩, ⟨249, true, (48113/100000)⟩, ⟨239, true, (450333/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨134, false, (359597/500000)⟩, ⟨123, true, (13363/40000)⟩, ⟨139, true, (83073/200000)⟩, ⟨137, true, (370161/1000000)⟩, ⟨359, true, (42277/125000)⟩, ⟨249, true, (48113/100000)⟩, ⟨239, true, (450333/1000000)⟩, ⟨237, true, (333347/1000000)⟩, ⟨235, true, (438659/1000000)⟩, ⟨234, true, (13363/40000)⟩, ⟨45, true, (153733/500000)⟩, ⟨37, true, (91649/250000)⟩, ⟨25, true, (84829/200000)⟩, ⟨279, true, (44217/250000)⟩, ⟨168, true, (30243/250000)⟩, ⟨27, true, (47629/200000)⟩, ⟨269, true, (50047/200000)⟩, ⟨267, true, (133249/1000000)⟩, ⟨256, true, (5831/31250)⟩, ⟨47, true, (60733/500000)⟩, ⟨167, true, (184161/1000000)⟩, ⟨46, true, (8057/40000)⟩, ⟨127, true, (247403/1000000)⟩, ⟨126, true, (201081/1000000)⟩, ⟨15, true, (14633/125000)⟩, ⟨14, true, (168819/1000000)⟩, ⟨13, true, (69039/500000)⟩, ⟨247, true, (105631/500000)⟩, ⟨245, true, (4761/20000)⟩, ⟨48, true, (226637/1000000)⟩, ⟨356, true, (144969/1000000)⟩, ⟨346, true, (133977/1000000)⟩, ⟨236, true, (53549/500000)⟩, ⟨36, true, (1877/20000)⟩, ⟨149, true, (155773/500000)⟩, ⟨248, true, (159681/500000)⟩, ⟨28, true, (156411/500000)⟩, ⟨26, true, (63411/500000)⟩, ⟨347, true, (20937/100000)⟩, ⟨56, true, (194893/500000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨249, false, (33551/40000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨45, false, (36465659129/62500000000)⟩, ⟨38, false, (119084170063/250000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (111020031591/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 31, 33, 34, 35, 36, 37, 38, 41, 45, 47, 55, 56, 58, 65, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [57, 75, 80, 15, 81, 8], ⟨357, true, (160919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [58, 76, 81, 16, 27, 2, 47], ⟨137, false, (275279/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [59, 77, 82, 17, 31, 37, 65], ⟨478, true, (28829/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [59, 77, 81, 40, 13, 31, 66], ⟨456, true, (4821/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 34, 43, 37, 83, 6, 64], ⟨169, true, (47727/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 4, 85, 16, 29, 75], ⟨157, true, (96639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [60, 73, 84, 39, 25, 44, 3], ⟨467, true, (17887/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [60, 71, 87, 26, 86, 41, 67], ⟨179, true, (25567/200000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (25567/200000)⟩, ⟨467, true, (17887/125000)⟩, ⟨157, true, (96639/1000000)⟩, ⟨169, true, (47727/200000)⟩, ⟨456, true, (4821/31250)⟩, ⟨478, true, (28829/200000)⟩, ⟨137, false, (275279/500000)⟩, ⟨357, true, (160919/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 39, 84, 40, 20, 89, 18], ⟨56, true, (99559/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [61, 40, 85, 41, 92, 35, 34], ⟨16, true, (114667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [50, 78, 27, 42, 45, 81, 7], ⟨468, true, (8779/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 72, 24, 38, 94, 36, 90], ⟨17, true, (108987/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [61, 6, 34, 87, 21, 85, 84], ⟨347, true, (212179/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 33, 81, 82, 14, 20], ⟨236, true, (5637/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 34, 82, 83, 14, 76], ⟨146, false, (460513/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [60, 29, 82, 84, 99, 98, 51], ⟨26, true, (32301/250000)⟩⟩]
def state15 : List Endpoint := [⟨26, true, (32301/250000)⟩, ⟨146, false, (460513/1000000)⟩, ⟨236, true, (5637/50000)⟩, ⟨347, true, (212179/1000000)⟩, ⟨17, true, (108987/1000000)⟩, ⟨468, true, (8779/62500)⟩, ⟨16, true, (114667/1000000)⟩, ⟨56, true, (99559/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 11, 82, 85, 86, 20], ⟨356, true, (72611/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 11, 79, 81, 38, 8, 7], ⟨67, true, (48277/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [60, 10, 79, 80, 27, 19, 24], ⟨237, true, (89619/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [61, 11, 80, 81, 96, 24], ⟨247, true, (5447/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [62, 12, 81, 82, 96, 43, 36], ⟨267, true, (9293/62500)⟩⟩, ⟨.polynomial 38, [5, 99, 95], ⟨28, true, (78801/250000)⟩⟩, ⟨.polynomial 39, [8, 40, 5], ⟨235, true, (222277/500000)⟩⟩, ⟨.polynomial 40, [99, 97, 12], ⟨248, true, (5101/15625)⟩⟩]
def state16 : List Endpoint := [⟨248, true, (5101/15625)⟩, ⟨235, true, (222277/500000)⟩, ⟨28, true, (78801/250000)⟩, ⟨267, true, (9293/62500)⟩, ⟨247, true, (5447/25000)⟩, ⟨237, true, (89619/250000)⟩, ⟨67, true, (48277/250000)⟩, ⟨356, true, (72611/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨248, true, (5101/15625)⟩, ⟨235, true, (222277/500000)⟩, ⟨28, true, (78801/250000)⟩, ⟨267, true, (9293/62500)⟩, ⟨247, true, (5447/25000)⟩, ⟨237, true, (89619/250000)⟩, ⟨67, true, (48277/250000)⟩, ⟨356, true, (72611/500000)⟩, ⟨26, true, (32301/250000)⟩, ⟨146, false, (460513/1000000)⟩, ⟨347, true, (212179/1000000)⟩, ⟨17, true, (108987/1000000)⟩, ⟨56, true, (99559/250000)⟩, ⟨179, true, (25567/200000)⟩, ⟨467, true, (17887/125000)⟩, ⟨157, true, (96639/1000000)⟩, ⟨169, true, (47727/200000)⟩, ⟨456, true, (4821/31250)⟩, ⟨137, false, (275279/500000)⟩, ⟨357, true, (160919/1000000)⟩, ⟨134, false, (359597/500000)⟩, ⟨123, true, (13363/40000)⟩, ⟨137, true, (370161/1000000)⟩, ⟨45, true, (153733/500000)⟩, ⟨25, true, (84829/200000)⟩, ⟨279, true, (44217/250000)⟩, ⟨15, true, (14633/125000)⟩, ⟨13, true, (69039/500000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨249, false, (33551/40000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨38, false, (119084170063/250000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (111020031591/250000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 34, 36, 37, 48, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 64, [4, 25, 48], ⟨249, true, (121937/250000)⟩⟩, ⟨.polynomial 3, [11, 53, 49], ⟨349, true, (398179/1000000)⟩⟩, ⟨.polynomial 41, [21, 54, 48], ⟨359, true, (346919/1000000)⟩⟩, ⟨.polynomial 65, [59, 56, 19], ⟨139, true, (84927/200000)⟩⟩, ⟨.polynomial 42, [55, 53, 19], ⟨145, true, (282639/1000000)⟩⟩, ⟨.polynomial 43, [54, 53, 18], ⟨149, true, (62767/200000)⟩⟩, ⟨.polynomial 44, [20, 54, 51], ⟨469, true, (41137/125000)⟩⟩, ⟨.polynomial 45, [75, 63, 34, 14, 41], ⟨36, true, (49023/500000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (49023/500000)⟩, ⟨469, true, (41137/125000)⟩, ⟨149, true, (62767/200000)⟩, ⟨145, true, (282639/1000000)⟩, ⟨139, true, (84927/200000)⟩, ⟨359, true, (346919/1000000)⟩, ⟨349, true, (398179/1000000)⟩, ⟨249, true, (121937/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [29, 63, 13, 64, 26], ⟨236, true, (23397/200000)⟩⟩, ⟨.polynomial 8, [68, 62, 7, 65, 41], ⟨346, true, (33593/250000)⟩⟩, ⟨.polynomial 9, [67, 63, 7, 66, 42], ⟨356, true, (73223/500000)⟩⟩, ⟨.polynomial 47, [80, 61, 34, 69, 40], ⟨48, true, (228411/1000000)⟩⟩, ⟨.polynomial 48, [76, 29, 75, 7, 21], ⟨245, true, (121823/500000)⟩⟩, ⟨.polynomial 11, [77, 61, 12, 62, 43], ⟨247, true, (219269/1000000)⟩⟩, ⟨.polynomial 12, [82, 76, 81, 15, 58], ⟨357, true, (40439/250000)⟩⟩, ⟨.polynomial 50, [41, 0, 82, 72, 57], ⟨157, true, (6047/62500)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (6047/62500)⟩, ⟨357, true, (40439/250000)⟩, ⟨247, true, (219269/1000000)⟩, ⟨245, true, (121823/500000)⟩, ⟨48, true, (228411/1000000)⟩, ⟨356, true, (73223/500000)⟩, ⟨346, true, (33593/250000)⟩, ⟨236, true, (23397/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [86, 12, 82, 37, 51], ⟨13, true, (36871/250000)⟩⟩, ⟨.polynomial 13, [87, 11, 83, 81, 52], ⟨14, true, (10579/62500)⟩⟩, ⟨.polynomial 14, [1, 65, 84, 75, 50], ⟨15, true, (29597/250000)⟩⟩, ⟨.polynomial 52, [40, 31, 75, 43, 10, 0, 61], ⟨126, true, (215967/1000000)⟩⟩, ⟨.polynomial 53, [41, 87, 42, 44, 25, 1, 62], ⟨127, true, (133583/500000)⟩⟩, ⟨.polynomial 54, [8, 86, 71, 29, 21, 33, 57], ⟨46, true, (41879/200000)⟩⟩, ⟨.polynomial 16, [78, 8, 77, 86, 44, 85, 62], ⟨167, true, (187613/1000000)⟩⟩, ⟨.polynomial 17, [79, 22, 76, 87, 19, 86, 63], ⟨169, true, (240467/1000000)⟩⟩]
def state19 : List Endpoint := [⟨169, true, (240467/1000000)⟩, ⟨167, true, (187613/1000000)⟩, ⟨46, true, (41879/200000)⟩, ⟨127, true, (133583/500000)⟩, ⟨126, true, (215967/1000000)⟩, ⟨15, true, (29597/250000)⟩, ⟨14, true, (10579/62500)⟩, ⟨13, true, (36871/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 66, [84, 3, 19, 29, 83, 86, 58], ⟨247, true, (109973/500000)⟩⟩, ⟨.polynomial 19, [7, 10, 74, 93, 36, 85, 59], ⟨47, true, (12387/100000)⟩⟩, ⟨.polynomial 67, [87, 9, 91, 47, 28, 82, 59], ⟨26, true, (65613/500000)⟩⟩, ⟨.polynomial 55, [14, 83, 44, 48, 90, 84, 47], ⟨256, true, (192909/1000000)⟩⟩, ⟨.polynomial 57, [91, 24, 21, 49, 27, 84, 48], ⟨269, true, (5417/20000)⟩⟩, ⟨.polynomial 22, [53, 78, 91, 11, 96, 93, 60], ⟨27, true, (120723/500000)⟩⟩, ⟨.polynomial 59, [94, 75, 10, 78, 93, 43, 39], ⟨279, true, (181899/1000000)⟩⟩, ⟨.polynomial 25, [1, 98, 93], ⟨25, true, (213723/500000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (213723/500000)⟩, ⟨279, true, (181899/1000000)⟩, ⟨27, true, (120723/500000)⟩, ⟨269, true, (5417/20000)⟩, ⟨256, true, (192909/1000000)⟩, ⟨26, true, (65613/500000)⟩, ⟨47, true, (12387/100000)⟩, ⟨247, true, (109973/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨25, true, (213723/500000)⟩, ⟨279, true, (181899/1000000)⟩, ⟨27, true, (120723/500000)⟩, ⟨269, true, (5417/20000)⟩, ⟨256, true, (192909/1000000)⟩, ⟨26, true, (65613/500000)⟩, ⟨47, true, (12387/100000)⟩, ⟨247, true, (109973/500000)⟩, ⟨169, true, (240467/1000000)⟩, ⟨167, true, (187613/1000000)⟩, ⟨46, true, (41879/200000)⟩, ⟨127, true, (133583/500000)⟩, ⟨126, true, (215967/1000000)⟩, ⟨15, true, (29597/250000)⟩, ⟨14, true, (10579/62500)⟩, ⟨13, true, (36871/250000)⟩, ⟨157, true, (6047/62500)⟩, ⟨357, true, (40439/250000)⟩, ⟨245, true, (121823/500000)⟩, ⟨48, true, (228411/1000000)⟩, ⟨356, true, (73223/500000)⟩, ⟨346, true, (33593/250000)⟩, ⟨236, true, (23397/200000)⟩, ⟨36, true, (49023/500000)⟩, ⟨248, true, (5101/15625)⟩, ⟨267, true, (9293/62500)⟩, ⟨67, true, (48277/250000)⟩, ⟨347, true, (212179/1000000)⟩, ⟨56, true, (99559/250000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨249, false, (33551/40000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨38, false, (119084170063/250000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 32, 35, 38, 42, 44, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 68, [5, 65, 61], ⟨28, true, (158613/500000)⟩⟩, ⟨.polynomial 26, [24, 27, 56], ⟨37, true, (192077/500000)⟩⟩, ⟨.polynomial 27, [8, 69, 53], ⟨45, true, (30987/100000)⟩⟩, ⟨.polynomial 28, [25, 66, 24], ⟨234, true, (344357/1000000)⟩⟩, ⟨.polynomial 29, [26, 8, 24], ⟨235, true, (22817/50000)⟩⟩, ⟨.polynomial 60, [27, 30, 60], ⟨237, true, (358673/1000000)⟩⟩, ⟨.polynomial 61, [28, 9, 59], ⟨239, true, (96167/200000)⟩⟩, ⟨.polynomial 62, [14, 8, 55], ⟨249, true, (98969/200000)⟩⟩]
def state21 : List Endpoint := [⟨249, true, (98969/200000)⟩, ⟨239, true, (96167/200000)⟩, ⟨237, true, (358673/1000000)⟩, ⟨235, true, (22817/50000)⟩, ⟨234, true, (344357/1000000)⟩, ⟨45, true, (30987/100000)⟩, ⟨37, true, (192077/500000)⟩, ⟨28, true, (158613/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [25, 60, 54], ⟨359, true, (86939/250000)⟩⟩, ⟨.polynomial 32, [65, 64, 18], ⟨137, true, (373613/1000000)⟩⟩, ⟨.polynomial 33, [66, 63, 18], ⟨139, true, (426467/1000000)⟩⟩, ⟨.polynomial 63, [62, 60, 27], ⟨145, true, (4418/15625)⟩⟩, ⟨.polynomial 34, [8], ⟨123, true, (344357/1000000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (11207/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 76, 81, 16, 82, 9], ⟨357, true, (163431/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [59, 77, 82, 17, 30, 2, 49], ⟨137, false, (547761/1000000)⟩⟩]
def state22 : List Endpoint := [⟨137, false, (547761/1000000)⟩, ⟨357, true, (163431/1000000)⟩, ⟨134, false, (11207/15625)⟩, ⟨123, true, (344357/1000000)⟩, ⟨145, true, (4418/15625)⟩, ⟨139, true, (426467/1000000)⟩, ⟨137, true, (373613/1000000)⟩, ⟨359, true, (86939/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 78, 83, 18, 35, 40, 66], ⟨478, true, (72703/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [60, 78, 82, 22, 14, 35, 67], ⟨456, true, (31127/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 38, 46, 41, 84, 7, 65], ⟨169, true, (61729/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [61, 4, 86, 17, 32, 76], ⟨157, true, (9723/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 5, 87, 18, 86, 9, 67], ⟨179, true, (8059/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 75, 86, 44, 27, 48, 4], ⟨467, true, (18193/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [62, 43, 85, 44, 22, 90, 19], ⟨56, true, (20027/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [63, 44, 86, 45, 92, 38, 37], ⟨16, true, (117617/1000000)⟩⟩]
def state23 : List Endpoint := [⟨16, true, (117617/1000000)⟩, ⟨56, true, (20027/50000)⟩, ⟨467, true, (18193/125000)⟩, ⟨179, true, (8059/62500)⟩, ⟨157, true, (9723/100000)⟩, ⟨169, true, (61729/250000)⟩, ⟨456, true, (31127/200000)⟩, ⟨478, true, (72703/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 79, 49, 46, 48, 82, 7], ⟨468, true, (28563/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [63, 73, 26, 32, 94, 39, 91], ⟨17, true, (54769/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 6, 37, 88, 22, 86, 85], ⟨347, true, (10681/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 36, 82, 83, 14, 21], ⟨236, true, (119361/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 37, 83, 84, 14, 77], ⟨146, false, (457907/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 10, 82, 85, 86, 20], ⟨356, true, (36641/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 10, 79, 81, 40, 7, 6], ⟨67, true, (9857/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [61, 10, 79, 80, 27, 18, 24], ⟨237, true, (186501/500000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (186501/500000)⟩, ⟨67, true, (9857/50000)⟩, ⟨356, true, (36641/250000)⟩, ⟨146, false, (457907/1000000)⟩, ⟨236, true, (119361/1000000)⟩, ⟨347, true, (10681/50000)⟩, ⟨17, true, (54769/500000)⟩, ⟨468, true, (28563/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨237, true, (186501/500000)⟩, ⟨67, true, (9857/50000)⟩, ⟨356, true, (36641/250000)⟩, ⟨146, false, (457907/1000000)⟩, ⟨236, true, (119361/1000000)⟩, ⟨347, true, (10681/50000)⟩, ⟨17, true, (54769/500000)⟩, ⟨468, true, (28563/200000)⟩, ⟨56, true, (20027/50000)⟩, ⟨467, true, (18193/125000)⟩, ⟨179, true, (8059/62500)⟩, ⟨157, true, (9723/100000)⟩, ⟨169, true, (61729/250000)⟩, ⟨456, true, (31127/200000)⟩, ⟨137, false, (547761/1000000)⟩, ⟨357, true, (163431/1000000)⟩, ⟨134, false, (11207/15625)⟩, ⟨123, true, (344357/1000000)⟩, ⟨137, true, (373613/1000000)⟩, ⟨249, true, (98969/200000)⟩, ⟨28, true, (158613/500000)⟩, ⟨25, true, (213723/500000)⟩, ⟨279, true, (181899/1000000)⟩, ⟨269, true, (5417/20000)⟩, ⟨256, true, (192909/1000000)⟩, ⟨26, true, (65613/500000)⟩, ⟨126, true, (215967/1000000)⟩, ⟨15, true, (29597/250000)⟩, ⟨13, true, (36871/250000)⟩, ⟨248, true, (5101/15625)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 31, 32, 33, 35, 36, 37, 44, 45, 47, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [31, 10, 47, 48, 62, 19], ⟨247, true, (110379/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [32, 11, 48, 49, 62, 27, 24], ⟨267, true, (156139/1000000)⟩⟩, ⟨.polynomial 69, [31, 44], ⟨48, true, (57537/250000)⟩⟩, ⟨.polynomial 39, [7, 27, 5], ⟨235, true, (229417/500000)⟩⟩, ⟨.polynomial 40, [65, 63, 11], ⟨248, true, (65763/200000)⟩⟩, ⟨.polynomial 64, [4, 27, 52], ⟨249, true, (495657/1000000)⟩⟩, ⟨.polynomial 3, [11, 57, 53], ⟨349, true, (19981/50000)⟩⟩, ⟨.polynomial 41, [22, 58, 52], ⟨359, true, (349431/1000000)⟩⟩]
def state25 : List Endpoint := [⟨359, true, (349431/1000000)⟩, ⟨349, true, (19981/50000)⟩, ⟨249, true, (495657/1000000)⟩, ⟨248, true, (65763/200000)⟩, ⟨235, true, (229417/500000)⟩, ⟨48, true, (57537/250000)⟩, ⟨267, true, (156139/1000000)⟩, ⟨247, true, (110379/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [62, 60, 20], ⟨139, true, (108229/250000)⟩⟩, ⟨.polynomial 42, [59, 57, 20], ⟨145, true, (28323/100000)⟩⟩, ⟨.polynomial 43, [58, 57, 20], ⟨149, true, (4921/15625)⟩⟩, ⟨.polynomial 44, [20, 58, 55], ⟨469, true, (41443/125000)⟩⟩, ⟨.polynomial 45, [78, 66, 40, 14, 47], ⟨36, true, (49929/500000)⟩⟩, ⟨.polynomial 46, [30, 66, 13, 67, 27], ⟨236, true, (60897/500000)⟩⟩, ⟨.polynomial 8, [71, 66, 7, 68, 47], ⟨346, true, (5383/40000)⟩⟩, ⟨.polynomial 9, [70, 67, 7, 69, 48], ⟨356, true, (146799/1000000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (146799/1000000)⟩, ⟨346, true, (5383/40000)⟩, ⟨236, true, (60897/500000)⟩, ⟨36, true, (49929/500000)⟩, ⟨469, true, (41443/125000)⟩, ⟨149, true, (4921/15625)⟩, ⟨145, true, (28323/100000)⟩, ⟨139, true, (108229/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [78, 29, 77, 6, 19], ⟨245, true, (24681/100000)⟩⟩, ⟨.polynomial 11, [79, 64, 11, 65, 48], ⟨247, true, (220929/1000000)⟩⟩, ⟨.polynomial 12, [84, 78, 83, 14, 61], ⟨357, true, (32757/200000)⟩⟩, ⟨.polynomial 50, [46, 0, 84, 74, 60], ⟨157, true, (97279/1000000)⟩⟩, ⟨.polynomial 51, [87, 11, 84, 37, 56], ⟨13, true, (151093/1000000)⟩⟩, ⟨.polynomial 13, [88, 10, 85, 83, 57], ⟨14, true, (4237/25000)⟩⟩, ⟨.polynomial 14, [1, 68, 86, 77, 55], ⟨15, true, (23779/200000)⟩⟩, ⟨.polynomial 52, [40, 31, 77, 44, 9, 0, 64], ⟨126, true, (696/3125)⟩⟩]
def state27 : List Endpoint := [⟨126, true, (696/3125)⟩, ⟨15, true, (23779/200000)⟩, ⟨14, true, (4237/25000)⟩, ⟨13, true, (151093/1000000)⟩, ⟨157, true, (97279/1000000)⟩, ⟨357, true, (32757/200000)⟩, ⟨247, true, (220929/1000000)⟩, ⟨245, true, (24681/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [41, 89, 42, 45, 24, 1, 65], ⟨127, true, (273613/1000000)⟩⟩, ⟨.polynomial 54, [8, 88, 74, 50, 20, 33, 62], ⟨46, true, (106081/500000)⟩⟩, ⟨.polynomial 16, [80, 8, 79, 88, 44, 87, 66], ⟨167, true, (188449/1000000)⟩⟩, ⟨.polynomial 66, [85, 2, 17, 27, 84, 87, 62], ⟨247, true, (45197/200000)⟩⟩, ⟨.polynomial 19, [6, 9, 76, 94, 34, 86, 63], ⟨47, true, (124397/1000000)⟩⟩, ⟨.polynomial 67, [88, 8, 92, 46, 49, 83, 63], ⟨26, true, (133847/1000000)⟩⟩, ⟨.polynomial 55, [13, 84, 43, 47, 91, 85, 46], ⟨256, true, (196709/1000000)⟩⟩, ⟨.polynomial 57, [92, 22, 19, 48, 25, 85, 47], ⟨269, true, (139789/500000)⟩⟩]
def state28 : List Endpoint := [⟨269, true, (139789/500000)⟩, ⟨256, true, (196709/1000000)⟩, ⟨26, true, (133847/1000000)⟩, ⟨47, true, (124397/1000000)⟩, ⟨247, true, (45197/200000)⟩, ⟨167, true, (188449/1000000)⟩, ⟨46, true, (106081/500000)⟩, ⟨127, true, (273613/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨269, true, (139789/500000)⟩, ⟨256, true, (196709/1000000)⟩, ⟨26, true, (133847/1000000)⟩, ⟨47, true, (124397/1000000)⟩, ⟨247, true, (45197/200000)⟩, ⟨167, true, (188449/1000000)⟩, ⟨46, true, (106081/500000)⟩, ⟨127, true, (273613/1000000)⟩, ⟨126, true, (696/3125)⟩, ⟨15, true, (23779/200000)⟩, ⟨14, true, (4237/25000)⟩, ⟨13, true, (151093/1000000)⟩, ⟨157, true, (97279/1000000)⟩, ⟨357, true, (32757/200000)⟩, ⟨245, true, (24681/100000)⟩, ⟨356, true, (146799/1000000)⟩, ⟨346, true, (5383/40000)⟩, ⟨236, true, (60897/500000)⟩, ⟨36, true, (49929/500000)⟩, ⟨139, true, (108229/250000)⟩, ⟨248, true, (65763/200000)⟩, ⟨48, true, (57537/250000)⟩, ⟨267, true, (156139/1000000)⟩, ⟨237, true, (186501/500000)⟩, ⟨67, true, (9857/50000)⟩, ⟨146, false, (457907/1000000)⟩, ⟨56, true, (20027/50000)⟩, ⟨179, true, (8059/62500)⟩, ⟨134, false, (11207/15625)⟩, ⟨25, true, (213723/500000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 27, 29, 30, 32, 33, 35, 40, 42, 48, 53, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 22, [29, 48, 60, 10, 65, 62, 32], ⟨27, true, (48437/200000)⟩⟩, ⟨.polynomial 59, [63, 45, 9, 48, 62, 28, 26], ⟨279, true, (184531/1000000)⟩⟩, ⟨.polynomial 25, [1, 67, 62], ⟨25, true, (85637/200000)⟩⟩, ⟨.polynomial 68, [5, 66, 62], ⟨28, true, (319847/1000000)⟩⟩, ⟨.polynomial 26, [22, 28, 57], ⟨37, true, (194999/500000)⟩⟩, ⟨.polynomial 27, [8, 70, 55], ⟨45, true, (310397/1000000)⟩⟩, ⟨.polynomial 28, [23, 67, 22], ⟨234, true, (349369/1000000)⟩⟩, ⟨.polynomial 29, [24, 8, 22], ⟨235, true, (232651/500000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (232651/500000)⟩, ⟨234, true, (349369/1000000)⟩, ⟨45, true, (310397/1000000)⟩, ⟨37, true, (194999/500000)⟩, ⟨28, true, (319847/1000000)⟩, ⟨25, true, (85637/200000)⟩, ⟨279, true, (184531/1000000)⟩, ⟨27, true, (48437/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 61, [25, 8, 60], ⟨239, true, (123593/250000)⟩⟩, ⟨.polynomial 62, [13, 7, 56], ⟨249, true, (125879/250000)⟩⟩, ⟨.polynomial 70, [38, 29, 41], ⟨349, false, (727413/1000000)⟩⟩, ⟨.polynomial 31, [24, 62, 56], ⟨359, true, (69957/200000)⟩⟩, ⟨.polynomial 32, [66, 65, 17], ⟨137, true, (374449/1000000)⟩⟩, ⟨.polynomial 63, [63, 61, 25], ⟨145, true, (283279/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨123, true, (349369/1000000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (716721/1000000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (716721/1000000)⟩, ⟨123, true, (349369/1000000)⟩, ⟨145, true, (283279/1000000)⟩, ⟨137, true, (374449/1000000)⟩, ⟨359, true, (69957/200000)⟩, ⟨349, false, (727413/1000000)⟩, ⟨249, true, (125879/250000)⟩, ⟨239, true, (123593/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 76, 81, 15, 82, 8], ⟨357, true, (5147/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [60, 77, 82, 16, 28, 2, 52], ⟨137, false, (68317/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 78, 83, 17, 39, 38, 67], ⟨478, true, (145987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [61, 78, 82, 21, 13, 33, 68], ⟨456, true, (19533/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 79, 83, 22, 23, 24, 1], ⟨467, true, (73503/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 36, 47, 39, 85, 40, 67], ⟨169, true, (627/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [63, 5, 87, 17, 31, 77], ⟨157, true, (48751/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 6, 88, 18, 87, 42, 69], ⟨179, true, (129639/1000000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (129639/1000000)⟩, ⟨157, true, (48751/500000)⟩, ⟨169, true, (627/2500)⟩, ⟨467, true, (73503/500000)⟩, ⟨456, true, (19533/125000)⟩, ⟨478, true, (145987/1000000)⟩, ⟨137, false, (68317/125000)⟩, ⟨357, true, (5147/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 40, 85, 41, 21, 90, 18], ⟨56, true, (401073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [65, 41, 86, 42, 92, 36, 35], ⟨16, true, (118899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [56, 79, 48, 43, 46, 82, 7], ⟨468, true, (143783/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [65, 4, 34, 87, 20, 85, 84], ⟨347, true, (53581/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [17, 75, 79, 0, 39, 38, 92], ⟨17, true, (22041/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 34, 82, 83, 14, 52], ⟨236, true, (3073/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 35, 83, 84, 14, 78], ⟨146, false, (228489/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 9, 83, 85, 86, 19], ⟨356, true, (146849/1000000)⟩⟩]
def state32 : List Endpoint := [⟨356, true, (146849/1000000)⟩, ⟨146, false, (228489/500000)⟩, ⟨236, true, (3073/25000)⟩, ⟨17, true, (22041/200000)⟩, ⟨347, true, (53581/250000)⟩, ⟨468, true, (143783/1000000)⟩, ⟨16, true, (118899/1000000)⟩, ⟨56, true, (401073/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 9, 80, 82, 38, 7, 6], ⟨67, true, (24831/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [64, 9, 80, 81, 26, 18, 24], ⟨237, true, (94951/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [65, 10, 81, 82, 95, 42, 34], ⟨267, true, (159389/1000000)⟩⟩, ⟨.polynomial 69, [55, 77], ⟨48, true, (46361/200000)⟩⟩, ⟨.polynomial 39, [6, 37, 4], ⟨235, true, (233239/500000)⟩⟩, ⟨.polynomial 40, [98, 96, 10], ⟨248, true, (329783/1000000)⟩⟩, ⟨.polynomial 3, [10, 89, 85], ⟨349, true, (100081/250000)⟩⟩, ⟨.polynomial 41, [22, 90, 84], ⟨359, true, (21919/62500)⟩⟩]
def state33 : List Endpoint := [⟨359, true, (21919/62500)⟩, ⟨349, true, (100081/250000)⟩, ⟨248, true, (329783/1000000)⟩, ⟨235, true, (233239/500000)⟩, ⟨48, true, (46361/200000)⟩, ⟨267, true, (159389/1000000)⟩, ⟨237, true, (94951/250000)⟩, ⟨67, true, (24831/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨359, true, (21919/62500)⟩, ⟨349, true, (100081/250000)⟩, ⟨248, true, (329783/1000000)⟩, ⟨235, true, (233239/500000)⟩, ⟨48, true, (46361/200000)⟩, ⟨267, true, (159389/1000000)⟩, ⟨237, true, (94951/250000)⟩, ⟨67, true, (24831/125000)⟩, ⟨356, true, (146849/1000000)⟩, ⟨146, false, (228489/500000)⟩, ⟨17, true, (22041/200000)⟩, ⟨56, true, (401073/1000000)⟩, ⟨179, true, (129639/1000000)⟩, ⟨157, true, (48751/500000)⟩, ⟨169, true, (627/2500)⟩, ⟨467, true, (73503/500000)⟩, ⟨456, true, (19533/125000)⟩, ⟨137, false, (68317/125000)⟩, ⟨134, false, (716721/1000000)⟩, ⟨123, true, (349369/1000000)⟩, ⟨137, true, (374449/1000000)⟩, ⟨249, true, (125879/250000)⟩, ⟨28, true, (319847/1000000)⟩, ⟨25, true, (85637/200000)⟩, ⟨26, true, (133847/1000000)⟩, ⟨247, true, (45197/200000)⟩, ⟨15, true, (23779/200000)⟩, ⟨13, true, (151093/1000000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 30, 36, 37, 42, 44, 49, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 65, [52, 50, 14], ⟨139, true, (273/625)⟩⟩, ⟨.polynomial 42, [49, 47, 14], ⟨145, true, (141751/500000)⟩⟩, ⟨.polynomial 43, [48, 47, 14], ⟨149, true, (315639/1000000)⟩⟩, ⟨.polynomial 44, [18, 48, 45], ⟨469, true, (166503/500000)⟩⟩, ⟨.polynomial 45, [68, 56, 31, 12, 37], ⟨36, true, (100521/1000000)⟩⟩, ⟨.polynomial 46, [24, 56, 11, 57, 22], ⟨236, true, (124077/1000000)⟩⟩, ⟨.polynomial 8, [61, 56, 7, 58, 37], ⟨346, true, (67337/500000)⟩⟩, ⟨.polynomial 9, [60, 57, 7, 59, 38], ⟨356, true, (73489/500000)⟩⟩]
def state34 : List Endpoint := [⟨356, true, (73489/500000)⟩, ⟨346, true, (67337/500000)⟩, ⟨236, true, (124077/1000000)⟩, ⟨36, true, (100521/1000000)⟩, ⟨469, true, (166503/500000)⟩, ⟨149, true, (315639/1000000)⟩, ⟨145, true, (141751/500000)⟩, ⟨139, true, (273/625)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [68, 24, 67, 6, 17], ⟨245, true, (124067/500000)⟩⟩, ⟨.polynomial 12, [73, 67, 72, 12, 50], ⟨357, true, (164871/1000000)⟩⟩, ⟨.polynomial 50, [36, 0, 73, 63, 49], ⟨157, true, (3901/40000)⟩⟩, ⟨.polynomial 51, [76, 10, 73, 30, 45], ⟨13, true, (76411/500000)⟩⟩, ⟨.polynomial 13, [77, 9, 74, 72, 46], ⟨14, true, (33923/200000)⟩⟩, ⟨.polynomial 14, [1, 57, 75, 66, 44], ⟨15, true, (119139/1000000)⟩⟩, ⟨.polynomial 52, [33, 25, 66, 37, 8, 0, 53], ⟨126, true, (225691/1000000)⟩⟩, ⟨.polynomial 53, [34, 78, 35, 38, 21, 1, 54], ⟨127, true, (275933/1000000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (275933/1000000)⟩, ⟨126, true, (225691/1000000)⟩, ⟨15, true, (119139/1000000)⟩, ⟨14, true, (33923/200000)⟩, ⟨13, true, (76411/500000)⟩, ⟨157, true, (3901/40000)⟩, ⟨357, true, (164871/1000000)⟩, ⟨245, true, (124067/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [7, 77, 63, 40, 18, 27, 51], ⟨46, true, (42669/200000)⟩⟩, ⟨.polynomial 16, [69, 42, 68, 77, 37, 76, 55], ⟨167, true, (189413/1000000)⟩⟩, ⟨.polynomial 66, [74, 2, 16, 24, 73, 76, 51], ⟨247, true, (228707/1000000)⟩⟩, ⟨.polynomial 19, [6, 9, 65, 83, 29, 75, 52], ⟨47, true, (62371/500000)⟩⟩, ⟨.polynomial 67, [77, 8, 81, 39, 42, 72, 52], ⟨26, true, (33847/250000)⟩⟩, ⟨.polynomial 55, [12, 73, 37, 40, 80, 74, 39], ⟨256, true, (9921/50000)⟩⟩, ⟨.polynomial 57, [81, 21, 18, 41, 43, 74, 40], ⟨269, true, (142169/500000)⟩⟩, ⟨.polynomial 22, [46, 69, 81, 10, 86, 83, 53], ⟨27, true, (3787/15625)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (3787/15625)⟩, ⟨269, true, (142169/500000)⟩, ⟨256, true, (9921/50000)⟩, ⟨26, true, (33847/250000)⟩, ⟨47, true, (62371/500000)⟩, ⟨247, true, (228707/1000000)⟩, ⟨167, true, (189413/1000000)⟩, ⟨46, true, (42669/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [84, 66, 9, 69, 83, 36, 33], ⟨279, true, (46413/250000)⟩⟩, ⟨.polynomial 25, [1, 88, 83], ⟨25, true, (26773/62500)⟩⟩, ⟨.polynomial 68, [5, 87, 83], ⟨28, true, (80347/250000)⟩⟩, ⟨.polynomial 26, [22, 34, 78], ⟨37, true, (392169/1000000)⟩⟩, ⟨.polynomial 27, [8, 91, 76], ⟨45, true, (155371/500000)⟩⟩, ⟨.polynomial 28, [23, 88, 22], ⟨234, true, (351751/1000000)⟩⟩, ⟨.polynomial 29, [24, 8, 22], ⟨235, true, (18779/40000)⟩⟩, ⟨.polynomial 61, [25, 8, 81], ⟨239, true, (100283/200000)⟩⟩]
def state37 : List Endpoint := [⟨239, true, (100283/200000)⟩, ⟨235, true, (18779/40000)⟩, ⟨234, true, (351751/1000000)⟩, ⟨45, true, (155371/500000)⟩, ⟨37, true, (392169/1000000)⟩, ⟨28, true, (80347/250000)⟩, ⟨25, true, (26773/62500)⟩, ⟨279, true, (46413/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [13, 7, 77], ⟨249, true, (507359/1000000)⟩⟩, ⟨.polynomial 70, [51, 32, 62], ⟨349, false, (361501/500000)⟩⟩, ⟨.polynomial 31, [24, 83, 77], ⟨359, true, (350871/1000000)⟩⟩, ⟨.polynomial 32, [87, 86, 17], ⟨137, true, (375413/1000000)⟩⟩, ⟨.polynomial 63, [84, 82, 25], ⟨145, true, (11341/40000)⟩⟩, ⟨.polynomial 34, [7], ⟨123, true, (351751/1000000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (28659/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 97, 102, 15, 103, 8], ⟨357, true, (165297/1000000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (165297/1000000)⟩, ⟨134, false, (28659/40000)⟩, ⟨123, true, (351751/1000000)⟩, ⟨145, true, (11341/40000)⟩, ⟨137, true, (375413/1000000)⟩, ⟨359, true, (350871/1000000)⟩, ⟨349, false, (361501/500000)⟩, ⟨249, true, (507359/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [81, 98, 103, 16, 28, 2, 73], ⟨137, false, (17061/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [82, 99, 104, 17, 45, 43, 88], ⟨478, true, (3659/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 99, 103, 21, 13, 33, 89], ⟨456, true, (39137/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 100, 104, 22, 23, 24, 1], ⟨467, true, (9239/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 36, 55, 39, 106, 43, 88], ⟨169, true, (15801/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [84, 5, 108, 17, 31, 98], ⟨157, true, (9763/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 6, 109, 18, 108, 45, 90], ⟨179, true, (130057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [85, 40, 106, 41, 21, 111, 18], ⟨56, true, (401343/1000000)⟩⟩]
def state39 : List Endpoint := [⟨56, true, (401343/1000000)⟩, ⟨179, true, (130057/1000000)⟩, ⟨157, true, (9763/100000)⟩, ⟨169, true, (15801/62500)⟩, ⟨467, true, (9239/62500)⟩, ⟨456, true, (39137/250000)⟩, ⟨478, true, (3659/25000)⟩, ⟨137, false, (17061/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨56, true, (401343/1000000)⟩, ⟨179, true, (130057/1000000)⟩, ⟨157, true, (9763/100000)⟩, ⟨169, true, (15801/62500)⟩, ⟨467, true, (9239/62500)⟩, ⟨456, true, (39137/250000)⟩, ⟨478, true, (3659/25000)⟩, ⟨137, false, (17061/31250)⟩, ⟨357, true, (165297/1000000)⟩, ⟨134, false, (28659/40000)⟩, ⟨123, true, (351751/1000000)⟩, ⟨137, true, (375413/1000000)⟩, ⟨359, true, (350871/1000000)⟩, ⟨349, false, (361501/500000)⟩, ⟨249, true, (507359/1000000)⟩, ⟨239, true, (100283/200000)⟩, ⟨234, true, (351751/1000000)⟩, ⟨28, true, (80347/250000)⟩, ⟨25, true, (26773/62500)⟩, ⟨269, true, (142169/500000)⟩, ⟨256, true, (9921/50000)⟩, ⟨26, true, (33847/250000)⟩, ⟨247, true, (228707/1000000)⟩, ⟨167, true, (189413/1000000)⟩, ⟨46, true, (42669/200000)⟩, ⟨127, true, (275933/1000000)⟩, ⟨126, true, (225691/1000000)⟩, ⟨15, true, (119139/1000000)⟩, ⟨14, true, (33923/200000)⟩, ⟨13, true, (76411/500000)⟩, ⟨346, true, (67337/500000)⟩, ⟨236, true, (124077/1000000)⟩, ⟨248, true, (329783/1000000)⟩, ⟨267, true, (159389/1000000)⟩, ⟨237, true, (94951/250000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 21, 22, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 41, 42, 50, 53, 54, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [45, 30, 66, 31, 72, 29, 28], ⟨16, true, (119519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [36, 59, 34, 32, 33, 62, 7], ⟨468, true, (36061/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [45, 4, 27, 67, 18, 65, 64], ⟨347, true, (214659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [16, 55, 59, 0, 32, 31, 72], ⟨17, true, (110549/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 27, 62, 63, 14, 38], ⟨236, true, (15577/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 28, 63, 64, 14, 58], ⟨146, false, (228269/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [44, 9, 63, 65, 66, 18], ⟨356, true, (73501/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 9, 60, 62, 31, 7, 6], ⟨67, true, (99673/500000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (99673/500000)⟩, ⟨356, true, (73501/500000)⟩, ⟨146, false, (228269/500000)⟩, ⟨236, true, (15577/125000)⟩, ⟨17, true, (110549/1000000)⟩, ⟨347, true, (214659/1000000)⟩, ⟨468, true, (36061/250000)⟩, ⟨16, true, (119519/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [44, 9, 60, 61, 24, 18, 23], ⟨237, true, (95791/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [45, 10, 61, 62, 75, 35, 28], ⟨267, true, (161011/1000000)⟩⟩, ⟨.polynomial 69, [42, 57], ⟨48, true, (29061/125000)⟩⟩, ⟨.polynomial 39, [6, 31, 4], ⟨235, true, (235019/500000)⟩⟩, ⟨.polynomial 40, [78, 76, 10], ⟨248, true, (82561/250000)⟩⟩, ⟨.polynomial 3, [10, 69, 65], ⟨349, true, (400659/1000000)⟩⟩, ⟨.polynomial 41, [22, 70, 64], ⟨359, true, (351297/1000000)⟩⟩, ⟨.polynomial 65, [74, 72, 18], ⟨139, true, (13713/31250)⟩⟩]
def state41 : List Endpoint := [⟨139, true, (13713/31250)⟩, ⟨359, true, (351297/1000000)⟩, ⟨349, true, (400659/1000000)⟩, ⟨248, true, (82561/250000)⟩, ⟨235, true, (235019/500000)⟩, ⟨48, true, (29061/125000)⟩, ⟨267, true, (161011/1000000)⟩, ⟨237, true, (95791/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [71, 69, 18], ⟨145, true, (28363/100000)⟩⟩, ⟨.polynomial 43, [70, 69, 18], ⟨149, true, (316057/1000000)⟩⟩, ⟨.polynomial 44, [22, 70, 67], ⟨469, true, (5216/15625)⟩⟩, ⟨.polynomial 45, [90, 78, 48, 12, 59], ⟨36, true, (100843/1000000)⟩⟩, ⟨.polynomial 46, [30, 78, 11, 79, 27], ⟨236, true, (31297/250000)⟩⟩, ⟨.polynomial 8, [83, 78, 7, 80, 59], ⟨346, true, (134721/1000000)⟩⟩, ⟨.polynomial 9, [82, 79, 7, 81, 60], ⟨356, true, (73531/500000)⟩⟩, ⟨.polynomial 48, [90, 28, 89, 6, 17], ⟨245, true, (124373/500000)⟩⟩]
def state42 : List Endpoint := [⟨245, true, (124373/500000)⟩, ⟨356, true, (73531/500000)⟩, ⟨346, true, (134721/1000000)⟩, ⟨236, true, (31297/250000)⟩, ⟨36, true, (100843/1000000)⟩, ⟨469, true, (5216/15625)⟩, ⟨149, true, (316057/1000000)⟩, ⟨145, true, (28363/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 12, [95, 89, 94, 12, 72], ⟨357, true, (165377/1000000)⟩⟩, ⟨.polynomial 50, [52, 0, 95, 85, 71], ⟨157, true, (97641/1000000)⟩⟩, ⟨.polynomial 51, [98, 10, 95, 36, 67], ⟨13, true, (153677/1000000)⟩⟩, ⟨.polynomial 13, [99, 9, 96, 94, 68], ⟨14, true, (5303/31250)⟩⟩, ⟨.polynomial 14, [1, 79, 97, 88, 66], ⟨15, true, (119259/1000000)⟩⟩, ⟨.polynomial 52, [39, 29, 88, 47, 8, 0, 75], ⟨126, true, (227099/1000000)⟩⟩, ⟨.polynomial 53, [40, 100, 41, 48, 21, 1, 76], ⟨127, true, (55453/200000)⟩⟩, ⟨.polynomial 54, [7, 99, 85, 52, 18, 31, 73], ⟨46, true, (53487/250000)⟩⟩]
def state43 : List Endpoint := [⟨46, true, (53487/250000)⟩, ⟨127, true, (55453/200000)⟩, ⟨126, true, (227099/1000000)⟩, ⟨15, true, (119259/1000000)⟩, ⟨14, true, (5303/31250)⟩, ⟨13, true, (153677/1000000)⟩, ⟨157, true, (97641/1000000)⟩, ⟨357, true, (165377/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨46, true, (53487/250000)⟩, ⟨127, true, (55453/200000)⟩, ⟨126, true, (227099/1000000)⟩, ⟨15, true, (119259/1000000)⟩, ⟨14, true, (5303/31250)⟩, ⟨13, true, (153677/1000000)⟩, ⟨157, true, (97641/1000000)⟩, ⟨357, true, (165377/1000000)⟩, ⟨245, true, (124373/500000)⟩, ⟨356, true, (73531/500000)⟩, ⟨346, true, (134721/1000000)⟩, ⟨236, true, (31297/250000)⟩, ⟨36, true, (100843/1000000)⟩, ⟨469, true, (5216/15625)⟩, ⟨145, true, (28363/100000)⟩, ⟨139, true, (13713/31250)⟩, ⟨248, true, (82561/250000)⟩, ⟨48, true, (29061/125000)⟩, ⟨267, true, (161011/1000000)⟩, ⟨237, true, (95791/250000)⟩, ⟨67, true, (99673/500000)⟩, ⟨146, false, (228269/500000)⟩, ⟨17, true, (110549/1000000)⟩, ⟨56, true, (401343/1000000)⟩, ⟨179, true, (130057/1000000)⟩, ⟨456, true, (39137/250000)⟩, ⟨134, false, (28659/40000)⟩, ⟨123, true, (351751/1000000)⟩, ⟨137, true, (375413/1000000)⟩, ⟨249, true, (507359/1000000)⟩, ⟨28, true, (80347/250000)⟩, ⟨25, true, (26773/62500)⟩, ⟨247, true, (228707/1000000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 21, 22, 23, 24, 26, 28, 32, 33, 37, 41, 42, 43, 46, 49, 50, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 16, [57, 32, 56, 65, 28, 64, 43], ⟨167, true, (190017/1000000)⟩⟩, ⟨.polynomial 66, [62, 2, 15, 20, 61, 64, 39], ⟨247, true, (719/3125)⟩⟩, ⟨.polynomial 19, [6, 9, 53, 71, 24, 63, 40], ⟨47, true, (7807/62500)⟩⟩, ⟨.polynomial 67, [65, 8, 69, 30, 33, 60, 40], ⟨26, true, (5447/40000)⟩⟩, ⟨.polynomial 55, [12, 61, 29, 31, 68, 62, 30], ⟨256, true, (199227/1000000)⟩⟩, ⟨.polynomial 57, [69, 20, 18, 32, 34, 62, 31], ⟨269, true, (57341/200000)⟩⟩, ⟨.polynomial 22, [37, 57, 69, 10, 74, 71, 41], ⟨27, true, (242423/1000000)⟩⟩, ⟨.polynomial 59, [72, 54, 9, 57, 71, 31, 28], ⟨279, true, (186203/1000000)⟩⟩]
def state44 : List Endpoint := [⟨279, true, (186203/1000000)⟩, ⟨27, true, (242423/1000000)⟩, ⟨269, true, (57341/200000)⟩, ⟨256, true, (199227/1000000)⟩, ⟨26, true, (5447/40000)⟩, ⟨47, true, (7807/62500)⟩, ⟨247, true, (719/3125)⟩, ⟨167, true, (190017/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 25, [1, 76, 71], ⟨25, true, (428423/1000000)⟩⟩, ⟨.polynomial 68, [5, 75, 71], ⟨28, true, (12887/40000)⟩⟩, ⟨.polynomial 26, [22, 30, 66], ⟨37, true, (393189/1000000)⟩⟩, ⟨.polynomial 27, [8, 79, 64], ⟨45, true, (4858/15625)⟩⟩, ⟨.polynomial 28, [23, 76, 22], ⟨234, true, (352909/1000000)⟩⟩, ⟨.polynomial 29, [24, 8, 22], ⟨235, true, (471477/1000000)⟩⟩, ⟨.polynomial 61, [25, 8, 69], ⟨239, true, (504893/1000000)⟩⟩, ⟨.polynomial 62, [13, 7, 65], ⟨249, true, (509283/1000000)⟩⟩]
def state45 : List Endpoint := [⟨249, true, (509283/1000000)⟩, ⟨239, true, (504893/1000000)⟩, ⟨235, true, (471477/1000000)⟩, ⟨234, true, (352909/1000000)⟩, ⟨45, true, (4858/15625)⟩, ⟨37, true, (393189/1000000)⟩, ⟨28, true, (12887/40000)⟩, ⟨25, true, (428423/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 70, [42, 31, 50], ⟨349, false, (36037/50000)⟩⟩, ⟨.polynomial 31, [24, 71, 65], ⟨359, true, (351377/1000000)⟩⟩, ⟨.polynomial 32, [75, 74, 17], ⟨137, true, (376017/1000000)⟩⟩, ⟨.polynomial 63, [72, 70, 25], ⟨145, true, (283641/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨123, true, (352909/1000000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (716359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 85, 90, 15, 91, 8], ⟨357, true, (165581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 86, 91, 16, 28, 2, 61], ⟨137, false, (272833/500000)⟩⟩]
def state46 : List Endpoint := [⟨137, false, (272833/500000)⟩, ⟨357, true, (165581/1000000)⟩, ⟨134, false, (716359/1000000)⟩, ⟨123, true, (352909/1000000)⟩, ⟨145, true, (283641/1000000)⟩, ⟨137, true, (376017/1000000)⟩, ⟨359, true, (351377/1000000)⟩, ⟨349, false, (36037/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 87, 92, 17, 41, 40, 76], ⟨478, true, (146523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 87, 91, 21, 13, 33, 77], ⟨456, true, (78341/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 88, 92, 22, 23, 24, 1], ⟨467, true, (37057/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 36, 50, 39, 94, 42, 76], ⟨169, true, (253861/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 5, 96, 17, 31, 86], ⟨157, true, (24423/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 6, 97, 18, 96, 44, 78], ⟨179, true, (5211/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 40, 94, 41, 21, 99, 18], ⟨56, true, (100367/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [74, 41, 95, 42, 101, 36, 35], ⟨16, true, (119827/1000000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (119827/1000000)⟩, ⟨56, true, (100367/250000)⟩, ⟨179, true, (5211/40000)⟩, ⟨157, true, (24423/250000)⟩, ⟨169, true, (253861/1000000)⟩, ⟨467, true, (37057/250000)⟩, ⟨456, true, (78341/500000)⟩, ⟨478, true, (146523/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [65, 88, 50, 43, 48, 91, 7], ⟨468, true, (144463/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [74, 4, 34, 96, 20, 94, 93], ⟨347, true, (214823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [17, 84, 88, 0, 39, 38, 101], ⟨17, true, (4429/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 34, 91, 92, 14, 54], ⟨236, true, (125451/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 35, 92, 93, 14, 87], ⟨146, false, (18253/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [73, 9, 92, 94, 95, 19], ⟨356, true, (147073/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 9, 89, 91, 38, 7, 6], ⟨67, true, (199693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [73, 9, 89, 90, 26, 18, 24], ⟨237, true, (384809/1000000)⟩⟩]
def state48 : List Endpoint := [⟨237, true, (384809/1000000)⟩, ⟨67, true, (199693/1000000)⟩, ⟨356, true, (147073/1000000)⟩, ⟨146, false, (18253/40000)⟩, ⟨236, true, (125451/1000000)⟩, ⟨17, true, (4429/40000)⟩, ⟨347, true, (214823/1000000)⟩, ⟨468, true, (144463/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨237, true, (384809/1000000)⟩, ⟨67, true, (199693/1000000)⟩, ⟨356, true, (147073/1000000)⟩, ⟨146, false, (18253/40000)⟩, ⟨236, true, (125451/1000000)⟩, ⟨17, true, (4429/40000)⟩, ⟨347, true, (214823/1000000)⟩, ⟨468, true, (144463/1000000)⟩, ⟨56, true, (100367/250000)⟩, ⟨179, true, (5211/40000)⟩, ⟨157, true, (24423/250000)⟩, ⟨169, true, (253861/1000000)⟩, ⟨467, true, (37057/250000)⟩, ⟨456, true, (78341/500000)⟩, ⟨137, false, (272833/500000)⟩, ⟨357, true, (165581/1000000)⟩, ⟨134, false, (716359/1000000)⟩, ⟨123, true, (352909/1000000)⟩, ⟨137, true, (376017/1000000)⟩, ⟨249, true, (509283/1000000)⟩, ⟨28, true, (12887/40000)⟩, ⟨25, true, (428423/1000000)⟩, ⟨269, true, (57341/200000)⟩, ⟨256, true, (199227/1000000)⟩, ⟨26, true, (5447/40000)⟩, ⟨247, true, (719/3125)⟩, ⟨126, true, (227099/1000000)⟩, ⟨15, true, (119259/1000000)⟩, ⟨13, true, (153677/1000000)⟩, ⟨248, true, (82561/250000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 24, 30, 31, 34, 35, 36, 38, 42, 43, 45, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [31, 9, 47, 48, 61, 26, 22], ⟨267, true, (40451/250000)⟩⟩, ⟨.polynomial 69, [30, 43], ⟨48, true, (232813/1000000)⟩⟩, ⟨.polynomial 39, [6, 25, 4], ⟨235, true, (471751/1000000)⟩⟩, ⟨.polynomial 40, [64, 62, 10], ⟨248, true, (330463/1000000)⟩⟩, ⟨.polynomial 3, [10, 55, 51], ⟨349, true, (400823/1000000)⟩⟩, ⟨.polynomial 41, [20, 56, 50], ⟨359, true, (351581/1000000)⟩⟩, ⟨.polynomial 65, [60, 58, 17], ⟨139, true, (439861/1000000)⟩⟩, ⟨.polynomial 42, [57, 55, 17], ⟨145, true, (70923/250000)⟩⟩]
def state49 : List Endpoint := [⟨145, true, (70923/250000)⟩, ⟨139, true, (439861/1000000)⟩, ⟨359, true, (351581/1000000)⟩, ⟨349, true, (400823/1000000)⟩, ⟨248, true, (330463/1000000)⟩, ⟨235, true, (471751/1000000)⟩, ⟨48, true, (232813/1000000)⟩, ⟨267, true, (40451/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 43, [56, 55, 17], ⟨149, true, (12651/40000)⟩⟩, ⟨.polynomial 44, [21, 56, 53], ⟨469, true, (83557/250000)⟩⟩, ⟨.polynomial 45, [76, 64, 38, 12, 45], ⟨36, true, (101001/1000000)⟩⟩, ⟨.polynomial 46, [28, 64, 11, 65, 25], ⟨236, true, (31433/250000)⟩⟩, ⟨.polynomial 8, [69, 64, 7, 66, 45], ⟨346, true, (16843/125000)⟩⟩, ⟨.polynomial 9, [68, 65, 7, 67, 46], ⟨356, true, (73551/500000)⟩⟩, ⟨.polynomial 48, [76, 27, 75, 6, 17], ⟨245, true, (124519/500000)⟩⟩, ⟨.polynomial 12, [81, 75, 80, 12, 58], ⟨357, true, (8281/50000)⟩⟩]
def state50 : List Endpoint := [⟨357, true, (8281/50000)⟩, ⟨245, true, (124519/500000)⟩, ⟨356, true, (73551/500000)⟩, ⟨346, true, (16843/125000)⟩, ⟨236, true, (31433/250000)⟩, ⟨36, true, (101001/1000000)⟩, ⟨469, true, (83557/250000)⟩, ⟨149, true, (12651/40000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [43, 0, 81, 71, 57], ⟨157, true, (48849/500000)⟩⟩, ⟨.polynomial 51, [84, 10, 81, 34, 53], ⟨13, true, (30821/200000)⟩⟩, ⟨.polynomial 13, [85, 9, 82, 80, 54], ⟨14, true, (84869/500000)⟩⟩, ⟨.polynomial 14, [1, 65, 83, 74, 52], ⟨15, true, (119319/1000000)⟩⟩, ⟨.polynomial 52, [37, 28, 74, 41, 8, 0, 61], ⟨126, true, (227779/1000000)⟩⟩, ⟨.polynomial 53, [38, 86, 39, 42, 21, 1, 62], ⟨127, true, (17373/62500)⟩⟩, ⟨.polynomial 54, [7, 85, 71, 46, 18, 30, 59], ⟨46, true, (1339/6250)⟩⟩, ⟨.polynomial 16, [77, 48, 76, 85, 41, 84, 63], ⟨167, true, (9517/50000)⟩⟩]
def state51 : List Endpoint := [⟨167, true, (9517/50000)⟩, ⟨46, true, (1339/6250)⟩, ⟨127, true, (17373/62500)⟩, ⟨126, true, (227779/1000000)⟩, ⟨15, true, (119319/1000000)⟩, ⟨14, true, (84869/500000)⟩, ⟨13, true, (30821/200000)⟩, ⟨157, true, (48849/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 66, [82, 2, 16, 24, 81, 84, 59], ⟨247, true, (5769/25000)⟩⟩, ⟨.polynomial 19, [6, 9, 73, 91, 30, 83, 60], ⟨47, true, (24999/200000)⟩⟩, ⟨.polynomial 67, [85, 8, 89, 43, 46, 80, 60], ⟨26, true, (68283/500000)⟩⟩, ⟨.polynomial 55, [12, 81, 40, 44, 88, 82, 43], ⟨256, true, (3119/15625)⟩⟩, ⟨.polynomial 57, [89, 21, 18, 45, 47, 82, 44], ⟨269, true, (2303/8000)⟩⟩, ⟨.polynomial 22, [50, 77, 89, 10, 94, 91, 61], ⟨27, true, (60611/250000)⟩⟩, ⟨.polynomial 59, [92, 74, 9, 77, 91, 39, 33], ⟨279, true, (186473/1000000)⟩⟩, ⟨.polynomial 25, [1, 96, 91], ⟨25, true, (107111/250000)⟩⟩]
def state52 : List Endpoint := [⟨25, true, (107111/250000)⟩, ⟨279, true, (186473/1000000)⟩, ⟨27, true, (60611/250000)⟩, ⟨269, true, (2303/8000)⟩, ⟨256, true, (3119/15625)⟩, ⟨26, true, (68283/500000)⟩, ⟨47, true, (24999/200000)⟩, ⟨247, true, (5769/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨25, true, (107111/250000)⟩, ⟨279, true, (186473/1000000)⟩, ⟨27, true, (60611/250000)⟩, ⟨269, true, (2303/8000)⟩, ⟨256, true, (3119/15625)⟩, ⟨26, true, (68283/500000)⟩, ⟨47, true, (24999/200000)⟩, ⟨247, true, (5769/25000)⟩, ⟨167, true, (9517/50000)⟩, ⟨46, true, (1339/6250)⟩, ⟨127, true, (17373/62500)⟩, ⟨126, true, (227779/1000000)⟩, ⟨15, true, (119319/1000000)⟩, ⟨14, true, (84869/500000)⟩, ⟨13, true, (30821/200000)⟩, ⟨157, true, (48849/500000)⟩, ⟨357, true, (8281/50000)⟩, ⟨245, true, (124519/500000)⟩, ⟨356, true, (73551/500000)⟩, ⟨346, true, (16843/125000)⟩, ⟨236, true, (31433/250000)⟩, ⟨36, true, (101001/1000000)⟩, ⟨139, true, (439861/1000000)⟩, ⟨248, true, (330463/1000000)⟩, ⟨48, true, (232813/1000000)⟩, ⟨267, true, (40451/250000)⟩, ⟨237, true, (384809/1000000)⟩, ⟨67, true, (199693/1000000)⟩, ⟨56, true, (100367/250000)⟩, ⟨134, false, (716359/1000000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 28, 30, 31, 32, 33, 40, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 68, [5, 63, 59], ⟨28, true, (161283/500000)⟩⟩, ⟨.polynomial 26, [22, 28, 54], ⟨37, true, (196847/500000)⟩⟩, ⟨.polynomial 27, [8, 67, 52], ⟨45, true, (62199/200000)⟩⟩, ⟨.polynomial 28, [23, 64, 22], ⟨234, true, (88369/250000)⟩⟩, ⟨.polynomial 29, [24, 8, 22], ⟨235, true, (9449/20000)⟩⟩, ⟨.polynomial 61, [25, 8, 57], ⟨239, true, (506607/1000000)⟩⟩, ⟨.polynomial 62, [13, 7, 53], ⟨249, true, (510233/1000000)⟩⟩, ⟨.polynomial 70, [36, 29, 38], ⟨349, false, (719579/1000000)⟩⟩]
def state53 : List Endpoint := [⟨349, false, (719579/1000000)⟩, ⟨249, true, (510233/1000000)⟩, ⟨239, true, (506607/1000000)⟩, ⟨235, true, (9449/20000)⟩, ⟨234, true, (88369/250000)⟩, ⟨45, true, (62199/200000)⟩, ⟨37, true, (196847/500000)⟩, ⟨28, true, (161283/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [24, 59, 53], ⟨359, true, (17581/50000)⟩⟩, ⟨.polynomial 32, [63, 62, 17], ⟨137, true, (18817/50000)⟩⟩, ⟨.polynomial 63, [60, 58, 25], ⟨145, true, (141849/500000)⟩⟩, ⟨.polynomial 34, [7], ⟨123, true, (88369/250000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (358151/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 73, 78, 15, 79, 8], ⟨357, true, (4143/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [57, 74, 79, 16, 28, 2, 49], ⟨137, false, (21821/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [58, 75, 80, 17, 39, 38, 64], ⟨478, true, (733/5000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (733/5000)⟩, ⟨137, false, (21821/40000)⟩, ⟨357, true, (4143/25000)⟩, ⟨134, false, (358151/500000)⟩, ⟨123, true, (88369/250000)⟩, ⟨145, true, (141849/500000)⟩, ⟨137, true, (18817/50000)⟩, ⟨359, true, (17581/50000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 75, 79, 21, 13, 33, 65], ⟨456, true, (78373/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 76, 80, 22, 23, 24, 1], ⟨467, true, (148427/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 36, 46, 39, 82, 40, 64], ⟨169, true, (127199/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [60, 5, 84, 17, 31, 74], ⟨157, true, (97723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 6, 85, 18, 84, 42, 66], ⟨179, true, (130387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [61, 40, 82, 41, 21, 87, 18], ⟨56, true, (401527/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [62, 41, 83, 42, 89, 36, 35], ⟨16, true, (119979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [53, 76, 48, 43, 46, 79, 7], ⟨468, true, (144569/1000000)⟩⟩]
def state55 : List Endpoint := [⟨468, true, (144569/1000000)⟩, ⟨16, true, (119979/1000000)⟩, ⟨56, true, (401527/1000000)⟩, ⟨179, true, (130387/1000000)⟩, ⟨157, true, (97723/1000000)⟩, ⟨169, true, (127199/500000)⟩, ⟨467, true, (148427/1000000)⟩, ⟨456, true, (78373/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [62, 4, 34, 84, 20, 82, 81], ⟨347, true, (214903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [17, 72, 76, 0, 39, 38, 89], ⟨17, true, (22163/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 34, 79, 80, 14, 52], ⟨236, true, (125861/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [12, 35, 80, 81, 14, 75], ⟨146, false, (456221/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 9, 80, 82, 83, 19], ⟨356, true, (147107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 9, 77, 79, 38, 7, 6], ⟨67, true, (199863/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [61, 9, 77, 78, 26, 18, 24], ⟨237, true, (385617/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [62, 10, 78, 79, 92, 42, 34], ⟨267, true, (10137/62500)⟩⟩]
def state56 : List Endpoint := [⟨267, true, (10137/62500)⟩, ⟨237, true, (385617/1000000)⟩, ⟨67, true, (199863/1000000)⟩, ⟨356, true, (147107/1000000)⟩, ⟨146, false, (456221/1000000)⟩, ⟨236, true, (125861/1000000)⟩, ⟨17, true, (22163/200000)⟩, ⟨347, true, (214903/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨267, true, (10137/62500)⟩, ⟨237, true, (385617/1000000)⟩, ⟨67, true, (199863/1000000)⟩, ⟨356, true, (147107/1000000)⟩, ⟨146, false, (456221/1000000)⟩, ⟨236, true, (125861/1000000)⟩, ⟨17, true, (22163/200000)⟩, ⟨347, true, (214903/1000000)⟩, ⟨468, true, (144569/1000000)⟩, ⟨56, true, (401527/1000000)⟩, ⟨179, true, (130387/1000000)⟩, ⟨157, true, (97723/1000000)⟩, ⟨169, true, (127199/500000)⟩, ⟨467, true, (148427/1000000)⟩, ⟨456, true, (78373/500000)⟩, ⟨137, false, (21821/40000)⟩, ⟨357, true, (4143/25000)⟩, ⟨134, false, (358151/500000)⟩, ⟨123, true, (88369/250000)⟩, ⟨137, true, (18817/50000)⟩, ⟨249, true, (510233/1000000)⟩, ⟨28, true, (161283/500000)⟩, ⟨25, true, (107111/250000)⟩, ⟨256, true, (3119/15625)⟩, ⟨26, true, (68283/500000)⟩, ⟨247, true, (5769/25000)⟩, ⟨15, true, (119319/1000000)⟩, ⟨13, true, (30821/200000)⟩, ⟨248, true, (330463/1000000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨138, false, (14116651617/25000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨258, false, (393237721407/500000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 31, 32, 36, 37, 39, 44, 46, 55, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 69, [28, 41], ⟨48, true, (232967/1000000)⟩⟩, ⟨.polynomial 39, [6, 24, 4], ⟨235, true, (59073/125000)⟩⟩, ⟨.polynomial 40, [62, 60, 10], ⟨248, true, (330569/1000000)⟩⟩, ⟨.polynomial 3, [10, 53, 49], ⟨349, true, (400903/1000000)⟩⟩, ⟨.polynomial 41, [20, 54, 48], ⟨359, true, (8793/25000)⟩⟩, ⟨.polynomial 65, [58, 56, 17], ⟨139, true, (220199/500000)⟩⟩, ⟨.polynomial 42, [55, 53, 17], ⟨145, true, (283723/1000000)⟩⟩, ⟨.polynomial 43, [54, 53, 17], ⟨149, true, (316387/1000000)⟩⟩]
def state57 : List Endpoint := [⟨149, true, (316387/1000000)⟩, ⟨145, true, (283723/1000000)⟩, ⟨139, true, (220199/500000)⟩, ⟨359, true, (8793/25000)⟩, ⟨349, true, (400903/1000000)⟩, ⟨248, true, (330569/1000000)⟩, ⟨235, true, (59073/125000)⟩, ⟨48, true, (232967/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 44, [21, 54, 51], ⟨469, true, (334427/1000000)⟩⟩, ⟨.polynomial 45, [74, 62, 36, 12, 43], ⟨36, true, (2527/25000)⟩⟩, ⟨.polynomial 46, [28, 62, 11, 63, 25], ⟨236, true, (125999/1000000)⟩⟩, ⟨.polynomial 8, [67, 62, 7, 64, 43], ⟨346, true, (26951/200000)⟩⟩, ⟨.polynomial 9, [66, 63, 7, 65, 44], ⟨356, true, (147121/1000000)⟩⟩, ⟨.polynomial 48, [74, 27, 73, 6, 17], ⟨245, true, (249179/1000000)⟩⟩, ⟨.polynomial 12, [79, 73, 78, 12, 56], ⟨357, true, (165739/1000000)⟩⟩, ⟨.polynomial 50, [41, 0, 79, 69, 55], ⟨157, true, (48863/500000)⟩⟩]
def state58 : List Endpoint := [⟨157, true, (48863/500000)⟩, ⟨357, true, (165739/1000000)⟩, ⟨245, true, (249179/1000000)⟩, ⟨356, true, (147121/1000000)⟩, ⟨346, true, (26951/200000)⟩, ⟨236, true, (125999/1000000)⟩, ⟨36, true, (2527/25000)⟩, ⟨469, true, (334427/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 51, [82, 10, 79, 34, 51], ⟨13, true, (1929/12500)⟩⟩, ⟨.polynomial 13, [83, 9, 80, 78, 52], ⟨14, true, (1061/6250)⟩⟩, ⟨.polynomial 14, [1, 63, 81, 72, 50], ⟨15, true, (119349/1000000)⟩⟩, ⟨.polynomial 52, [37, 28, 72, 41, 8, 0, 59], ⟨126, true, (228111/1000000)⟩⟩, ⟨.polynomial 53, [38, 84, 39, 42, 21, 1, 60], ⟨127, true, (69581/250000)⟩⟩, ⟨.polynomial 54, [7, 83, 69, 45, 18, 30, 57], ⟨46, true, (107191/500000)⟩⟩, ⟨.polynomial 16, [75, 47, 74, 83, 41, 82, 61], ⟨167, true, (23813/125000)⟩⟩, ⟨.polynomial 66, [80, 2, 16, 24, 79, 82, 57], ⟨247, true, (28887/125000)⟩⟩]
def state59 : List Endpoint := [⟨247, true, (28887/125000)⟩, ⟨167, true, (23813/125000)⟩, ⟨46, true, (107191/500000)⟩, ⟨127, true, (69581/250000)⟩, ⟨126, true, (228111/1000000)⟩, ⟨15, true, (119349/1000000)⟩, ⟨14, true, (1061/6250)⟩, ⟨13, true, (1929/12500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 19, [6, 9, 71, 89, 30, 81, 58], ⟨47, true, (125037/1000000)⟩⟩, ⟨.polynomial 67, [83, 8, 87, 43, 46, 78, 58], ⟨26, true, (136759/1000000)⟩⟩, ⟨.polynomial 55, [12, 79, 40, 44, 86, 80, 43], ⟨256, true, (99903/500000)⟩⟩, ⟨.polynomial 57, [87, 21, 18, 45, 47, 80, 44], ⟨269, true, (144227/500000)⟩⟩, ⟨.polynomial 22, [50, 75, 87, 10, 92, 89, 59], ⟨27, true, (242453/1000000)⟩⟩, ⟨.polynomial 59, [90, 72, 9, 75, 89, 39, 33], ⟨279, true, (93303/500000)⟩⟩, ⟨.polynomial 25, [1, 94, 89], ⟨25, true, (428453/1000000)⟩⟩, ⟨.polynomial 26, [21, 33, 83], ⟨37, true, (393943/1000000)⟩⟩]
def state60 : List Endpoint := [⟨37, true, (393943/1000000)⟩, ⟨25, true, (428453/1000000)⟩, ⟨279, true, (93303/500000)⟩, ⟨27, true, (242453/1000000)⟩, ⟨269, true, (144227/500000)⟩, ⟨256, true, (99903/500000)⟩, ⟨26, true, (136759/1000000)⟩, ⟨47, true, (125037/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨37, true, (393943/1000000)⟩, ⟨25, true, (428453/1000000)⟩, ⟨279, true, (93303/500000)⟩, ⟨27, true, (242453/1000000)⟩, ⟨269, true, (144227/500000)⟩, ⟨256, true, (99903/500000)⟩, ⟨26, true, (136759/1000000)⟩, ⟨47, true, (125037/1000000)⟩, ⟨247, true, (28887/125000)⟩, ⟨167, true, (23813/125000)⟩, ⟨46, true, (107191/500000)⟩, ⟨127, true, (69581/250000)⟩, ⟨126, true, (228111/1000000)⟩, ⟨15, true, (119349/1000000)⟩, ⟨14, true, (1061/6250)⟩, ⟨13, true, (1929/12500)⟩, ⟨157, true, (48863/500000)⟩, ⟨357, true, (165739/1000000)⟩, ⟨245, true, (249179/1000000)⟩, ⟨356, true, (147121/1000000)⟩, ⟨346, true, (26951/200000)⟩, ⟨236, true, (125999/1000000)⟩, ⟨36, true, (2527/25000)⟩, ⟨139, true, (220199/500000)⟩, ⟨248, true, (330569/1000000)⟩, ⟨48, true, (232967/1000000)⟩, ⟨267, true, (10137/62500)⟩, ⟨237, true, (385617/1000000)⟩, ⟨56, true, (401527/1000000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨28, false, (21827238619/40000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 29, 31, 32, 33, 41, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 27, [7, 62, 47], ⟨45, true, (311037/1000000)⟩⟩, ⟨.polynomial 28, [22, 59, 21], ⟨234, true, (176877/500000)⟩⟩, ⟨.polynomial 29, [23, 7, 21], ⟨235, true, (236463/500000)⟩⟩, ⟨.polynomial 61, [24, 7, 52], ⟨239, true, (507453/1000000)⟩⟩, ⟨.polynomial 62, [12, 6, 48], ⟨249, true, (255351/500000)⟩⟩, ⟨.polynomial 31, [22, 53, 47], ⟨359, true, (351739/1000000)⟩⟩, ⟨.polynomial 32, [57, 56, 15], ⟨137, true, (47063/125000)⟩⟩, ⟨.polynomial 63, [54, 52, 23], ⟨145, true, (141863/500000)⟩⟩]
def state61 : List Endpoint := [⟨145, true, (141863/500000)⟩, ⟨137, true, (47063/125000)⟩, ⟨359, true, (351739/1000000)⟩, ⟨249, true, (255351/500000)⟩, ⟨239, true, (507453/1000000)⟩, ⟨235, true, (236463/500000)⟩, ⟨234, true, (176877/500000)⟩, ⟨45, true, (311037/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 34, [6], ⟨123, true, (176877/500000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (358137/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [50, 67, 72, 13, 73, 7], ⟨357, true, (165787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [51, 68, 73, 14, 26, 2, 44], ⟨137, false, (109091/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 69, 74, 15, 37, 36, 58], ⟨478, true, (146637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 69, 73, 19, 12, 31, 59], ⟨456, true, (156777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [53, 70, 74, 20, 21, 22, 1], ⟨467, true, (5941/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [53, 34, 43, 37, 76, 38, 58], ⟨169, true, (254671/1000000)⟩⟩]
def state62 : List Endpoint := [⟨169, true, (254671/1000000)⟩, ⟨467, true, (5941/40000)⟩, ⟨456, true, (156777/1000000)⟩, ⟨478, true, (146637/1000000)⟩, ⟨137, false, (109091/200000)⟩, ⟨357, true, (165787/1000000)⟩, ⟨134, false, (358137/500000)⟩, ⟨123, true, (176877/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [54, 5, 78, 16, 29, 68], ⟨157, true, (48869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 6, 79, 17, 78, 40, 60], ⟨179, true, (26089/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 38, 76, 39, 19, 81, 17], ⟨56, true, (401557/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [56, 39, 77, 40, 83, 34, 33], ⟨16, true, (24011/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [49, 70, 46, 41, 44, 73, 7], ⟨468, true, (7231/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [56, 4, 32, 78, 19, 76, 75], ⟨347, true, (107471/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [10, 31, 72, 73, 13, 49], ⟨236, true, (63031/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [11, 32, 73, 74, 13, 68], ⟨146, false, (456169/1000000)⟩⟩]
def state63 : List Endpoint := [⟨146, false, (456169/1000000)⟩, ⟨236, true, (63031/500000)⟩, ⟨347, true, (107471/500000)⟩, ⟨468, true, (7231/50000)⟩, ⟨16, true, (24011/200000)⟩, ⟨56, true, (401557/1000000)⟩, ⟨179, true, (26089/200000)⟩, ⟨157, true, (48869/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 8, 73, 75, 76, 18], ⟨356, true, (36781/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 8, 70, 72, 35, 6, 5], ⟨67, true, (199947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [56, 8, 70, 71, 24, 17, 22], ⟨237, true, (193007/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [57, 9, 71, 72, 85, 39, 31], ⟨267, true, (162383/1000000)⟩⟩, ⟨.polynomial 69, [52, 67], ⟨48, true, (116521/500000)⟩⟩, ⟨.polynomial 39, [6, 34, 4], ⟨235, true, (14781/31250)⟩⟩, ⟨.polynomial 40, [88, 86, 9], ⟨248, true, (16531/50000)⟩⟩, ⟨.polynomial 3, [9, 79, 75], ⟨349, true, (200471/500000)⟩⟩]
def state64 : List Endpoint := [⟨349, true, (200471/500000)⟩, ⟨248, true, (16531/50000)⟩, ⟨235, true, (14781/31250)⟩, ⟨48, true, (116521/500000)⟩, ⟨267, true, (162383/1000000)⟩, ⟨237, true, (193007/500000)⟩, ⟨67, true, (199947/1000000)⟩, ⟨356, true, (36781/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨349, true, (200471/500000)⟩, ⟨248, true, (16531/50000)⟩, ⟨235, true, (14781/31250)⟩, ⟨48, true, (116521/500000)⟩, ⟨267, true, (162383/1000000)⟩, ⟨237, true, (193007/500000)⟩, ⟨67, true, (199947/1000000)⟩, ⟨356, true, (36781/250000)⟩, ⟨146, false, (456169/1000000)⟩, ⟨56, true, (401557/1000000)⟩, ⟨179, true, (26089/200000)⟩, ⟨157, true, (48869/500000)⟩, ⟨169, true, (254671/1000000)⟩, ⟨467, true, (5941/40000)⟩, ⟨456, true, (156777/1000000)⟩, ⟨137, false, (109091/200000)⟩, ⟨357, true, (165787/1000000)⟩, ⟨134, false, (358137/500000)⟩, ⟨123, true, (176877/500000)⟩, ⟨137, true, (47063/125000)⟩, ⟨249, true, (255351/500000)⟩, ⟨25, true, (428453/1000000)⟩, ⟨247, true, (28887/125000)⟩, ⟨15, true, (119349/1000000)⟩, ⟨13, true, (1929/12500)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 33, 40, 45, 47, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 41, [16, 43, 37], ⟨359, true, (351787/1000000)⟩⟩, ⟨.polynomial 65, [47, 45, 13], ⟨139, true, (440671/1000000)⟩⟩, ⟨.polynomial 42, [44, 42, 13], ⟨145, true, (141869/500000)⟩⟩, ⟨.polynomial 43, [43, 42, 13], ⟨149, true, (63289/200000)⟩⟩, ⟨.polynomial 44, [17, 43, 40], ⟨469, true, (13381/40000)⟩⟩, ⟨.polynomial 45, [63, 51, 29, 12, 34], ⟨36, true, (316/3125)⟩⟩, ⟨.polynomial 46, [24, 51, 11, 52, 21], ⟨236, true, (12613/100000)⟩⟩, ⟨.polynomial 8, [56, 51, 7, 53, 35], ⟨346, true, (134761/1000000)⟩⟩]
def state65 : List Endpoint := [⟨346, true, (134761/1000000)⟩, ⟨236, true, (12613/100000)⟩, ⟨36, true, (316/3125)⟩, ⟨469, true, (13381/40000)⟩, ⟨149, true, (63289/200000)⟩, ⟨145, true, (141869/500000)⟩, ⟨139, true, (440671/1000000)⟩, ⟨359, true, (351787/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 9, [55, 52, 7, 54, 36], ⟨356, true, (147131/1000000)⟩⟩, ⟨.polynomial 48, [63, 23, 62, 6, 17], ⟨245, true, (249249/1000000)⟩⟩, ⟨.polynomial 12, [68, 62, 67, 12, 45], ⟨357, true, (165797/1000000)⟩⟩, ⟨.polynomial 50, [34, 0, 68, 58, 45], ⟨157, true, (4887/50000)⟩⟩, ⟨.polynomial 51, [71, 10, 68, 30, 42], ⟨13, true, (154427/1000000)⟩⟩, ⟨.polynomial 13, [72, 9, 69, 67, 43], ⟨14, true, (42443/250000)⟩⟩, ⟨.polynomial 14, [1, 52, 70, 61, 42], ⟨15, true, (29841/250000)⟩⟩, ⟨.polynomial 53, [33, 72, 34, 36, 20, 0, 49], ⟨127, true, (278501/1000000)⟩⟩]
def state66 : List Endpoint := [⟨127, true, (278501/1000000)⟩, ⟨15, true, (29841/250000)⟩, ⟨14, true, (42443/250000)⟩, ⟨13, true, (154427/1000000)⟩, ⟨157, true, (4887/50000)⟩, ⟨357, true, (165797/1000000)⟩, ⟨245, true, (249249/1000000)⟩, ⟨356, true, (147131/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 16, [62, 38, 61, 70, 35, 69, 49], ⟨167, true, (95293/500000)⟩⟩, ⟨.polynomial 66, [67, 1, 14, 22, 66, 69, 46], ⟨247, true, (231261/1000000)⟩⟩, ⟨.polynomial 55, [8, 64, 32, 36, 71, 65, 35], ⟨256, true, (199899/1000000)⟩⟩, ⟨.polynomial 57, [72, 17, 14, 37, 39, 65, 36], ⟨269, true, (14437/50000)⟩⟩, ⟨.polynomial 22, [41, 60, 72, 6, 77, 74, 47], ⟨27, true, (242457/1000000)⟩⟩, ⟨.polynomial 25, [0, 78, 73], ⟨25, true, (428457/1000000)⟩⟩, ⟨.polynomial 26, [16, 28, 67], ⟨37, true, (394067/1000000)⟩⟩, ⟨.polynomial 28, [16, 76, 15], ⟨234, true, (353891/1000000)⟩⟩]
def state67 : List Endpoint := [⟨234, true, (353891/1000000)⟩, ⟨37, true, (394067/1000000)⟩, ⟨25, true, (428457/1000000)⟩, ⟨27, true, (242457/1000000)⟩, ⟨269, true, (14437/50000)⟩, ⟨256, true, (199899/1000000)⟩, ⟨247, true, (231261/1000000)⟩, ⟨167, true, (95293/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 29, [17, 5, 15], ⟨235, true, (11829/25000)⟩⟩, ⟨.polynomial 61, [18, 5, 69], ⟨239, true, (50787/100000)⟩⟩, ⟨.polynomial 32, [72, 71, 9], ⟨137, true, (188293/500000)⟩⟩, ⟨.polynomial 63, [69, 67, 15], ⟨145, true, (14187/50000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (353891/1000000)⟩⟩, ⟨.polynomial 36, [1], ⟨134, false, (35813/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 82, 87, 9, 88, 5], ⟨357, true, (8291/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [66, 83, 88, 10, 18, 2, 60], ⟨137, false, (27271/50000)⟩⟩]
def state68 : List Endpoint := [⟨137, false, (27271/50000)⟩, ⟨357, true, (8291/50000)⟩, ⟨134, false, (35813/50000)⟩, ⟨123, true, (353891/1000000)⟩, ⟨145, true, (14187/50000)⟩, ⟨137, true, (188293/500000)⟩, ⟨239, true, (50787/100000)⟩, ⟨235, true, (11829/25000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨137, false, (27271/50000)⟩, ⟨357, true, (8291/50000)⟩, ⟨134, false, (35813/50000)⟩, ⟨123, true, (353891/1000000)⟩, ⟨137, true, (188293/500000)⟩, ⟨239, true, (50787/100000)⟩, ⟨234, true, (353891/1000000)⟩, ⟨37, true, (394067/1000000)⟩, ⟨25, true, (428457/1000000)⟩, ⟨27, true, (242457/1000000)⟩, ⟨247, true, (231261/1000000)⟩, ⟨127, true, (278501/1000000)⟩, ⟨15, true, (29841/250000)⟩, ⟨356, true, (147131/1000000)⟩, ⟨236, true, (12613/100000)⟩, ⟨36, true, (316/3125)⟩, ⟨139, true, (440671/1000000)⟩, ⟨248, true, (16531/50000)⟩, ⟨48, true, (116521/500000)⟩, ⟨267, true, (162383/1000000)⟩, ⟨56, true, (401557/1000000)⟩, ⟨237, false, (558923/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨139, false, (66102981549/100000000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨129, false, (23921153173/50000000000)⟩, ⟨125, false, (77437233011/100000000000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨234, false, (568246551873/1000000000000)⟩, ⟨35, false, (215699/250000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (556919/1000000)⟩, ⟨345, true, (34301/250000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 14, 16, 17, 23, 25, 26, 30, 33, 35, 36, 41, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [31, 45, 50, 9, 18, 17, 35], ⟨478, true, (29331/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [31, 14, 21, 16, 50, 17, 33], ⟨169, true, (25481/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [32, 3, 52, 9, 14, 42], ⟨157, true, (48873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [33, 4, 53, 10, 52, 19, 35], ⟨179, true, (5219/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [25, 42, 23, 18, 21, 45, 3], ⟨468, true, (72323/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [32, 2, 16, 50, 11, 48, 47], ⟨347, true, (107481/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [28, 2, 39, 40, 12, 9, 11], ⟨237, true, (38621/100000)⟩⟩, ⟨.polynomial 40, [53, 51, 2], ⟨248, true, (165323/500000)⟩⟩]
def state69 : List Endpoint := [⟨248, true, (165323/500000)⟩, ⟨237, true, (38621/100000)⟩, ⟨347, true, (107481/500000)⟩, ⟨468, true, (72323/500000)⟩, ⟨179, true, (5219/40000)⟩, ⟨157, true, (48873/500000)⟩, ⟨169, true, (25481/100000)⟩, ⟨478, true, (29331/200000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 3, [2, 44, 41], ⟨349, true, (200481/500000)⟩⟩, ⟨.polynomial 65, [48, 46, 7], ⟨139, true, (44081/100000)⟩⟩, ⟨.polynomial 43, [44, 43, 6], ⟨149, true, (12659/40000)⟩⟩, ⟨.polynomial 46, [14, 49, 4, 50, 11], ⟨236, true, (25239/200000)⟩⟩, ⟨.polynomial 8, [54, 49, 3, 51, 36], ⟨346, true, (134763/1000000)⟩⟩, ⟨.polynomial 51, [64, 3, 62, 16, 39], ⟨13, true, (1931/12500)⟩⟩, ⟨.polynomial 13, [65, 3, 63, 61, 40], ⟨14, true, (169777/1000000)⟩⟩, ⟨.polynomial 16, [54, 25, 53, 62, 19, 61, 44], ⟨167, true, (190627/1000000)⟩⟩]
def state70 : List Endpoint := [⟨167, true, (190627/1000000)⟩, ⟨14, true, (169777/1000000)⟩, ⟨13, true, (1931/12500)⟩, ⟨346, true, (134763/1000000)⟩, ⟨236, true, (25239/200000)⟩, ⟨149, true, (12659/40000)⟩, ⟨139, true, (44081/100000)⟩, ⟨349, true, (200481/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨167, true, (190627/1000000)⟩, ⟨14, true, (169777/1000000)⟩, ⟨13, true, (1931/12500)⟩, ⟨346, true, (134763/1000000)⟩, ⟨236, true, (25239/200000)⟩, ⟨139, true, (44081/100000)⟩, ⟨248, true, (165323/500000)⟩, ⟨237, true, (38621/100000)⟩, ⟨134, false, (35813/50000)⟩, ⟨25, true, (428457/1000000)⟩, ⟨149, false, (443081/1000000)⟩, ⟨145, false, (443081/1000000)⟩, ⟨135, false, (215699/250000)⟩, ⟨123, false, (114620565267/200000000000)⟩, ⟨25, false, (81824600473/125000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556919/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 6, 8, 9, 18, 24, 38, 39, 41, 44, 47, 50, 53, 54, 55, 57, 60, 61, 62, 63, 64, 66, 67] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 22, [9, 15, 21, 1, 25, 23, 11], ⟨27, true, (242459/1000000)⟩⟩, ⟨.polynomial 28, [5, 23, 4], ⟨234, true, (176979/500000)⟩⟩, ⟨.polynomial 70, [10, 7, 12], ⟨349, false, (718531/1000000)⟩⟩, ⟨.polynomial 34, [1], ⟨123, true, (176979/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [18, 25, 29, 3, 6, 0, 16], ⟨137, false, (545403/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [0, 5, 22, 23, 1, 12], ⟨236, true, (12621/100000)⟩⟩]
def state71 : List Endpoint := [⟨236, true, (12621/100000)⟩, ⟨137, false, (545403/1000000)⟩, ⟨123, true, (176979/500000)⟩, ⟨349, false, (718531/1000000)⟩, ⟨234, true, (176979/500000)⟩, ⟨27, true, (242459/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

namespace CoordinateRelation0
def terms : SignedPoly := [((-2697/5000),[]), (1,[(3,4,9)]), (1,[(3,9,1)]), (1,[(4,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation0
def factor0 : Polynomial := [(1,[13]), (-1,[3, 12]), (1,[2, 3]), (1,[5, 12]), (-1,[2, 5]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8]), (1,[5, 6]), (-1,[5, 8]), ((-2697/5000),[])]
namespace CoordinateRelation1
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation1
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor2 : Polynomial := [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3]), ((718531/1000000),[])]
def factor3 : Polynomial := [(-1,[2, 5]), (1,[1, 5]), ((114620565267/200000000000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-176979/500000),[])]
def factor5 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-165323/500000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-12621/100000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[0]), ((-60013/250000),[])]
def factor15 : Polynomial := [(1,[1]), ((-6449/40000),[])]
def factor16 : Polynomial := [(-1,[0]), ((142211/250000),[])]
def factor17 : Polynomial := [(-1,[1]), ((37991/100000),[])]
def factor18 : Polynomial := [(1,[3]), ((-556919/1000000),[])]
def factor19 : Polynomial := [(-1,[7]), ((82567/200000),[])]
def factor20 : Polynomial := [(-1,[6]), ((710031/1000000),[])]
def factor21 : Polynomial := [(-1,[11]), ((17007/40000),[])]
def factor22 : Polynomial := [(-1,[10]), (1,[])]
def factor23 : Polynomial := [(-1,[2]), ((215699/250000),[])]
def factor24 : Polynomial := [(-1,[5]), ((163377/200000),[])]
def factor25 : Polynomial := [(1,[11]), ((-66071/500000),[])]
def factor26 : Polynomial := [(1,[2]), ((-160973/250000),[])]
def factor27 : Polynomial := [(-1,[13]), (1,[])]
def factor28 : Polynomial := [(1,[12]), ((-6449/40000),[])]
def factor29 : Polynomial := [(-1,[3]), ((809963/1000000),[])]
def factor30 : Polynomial := [(-1,[12]), ((250253/500000),[])]
def factor31 : Polynomial := [(1,[5]), ((-556919/1000000),[])]
def factor32 : Polynomial := [(1,[7]), ((-33399/200000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32], [(54,[14, 15]), (27,[16, 17]), (30,[15, 18]), (33,[15, 19]), (65,[16, 20]), (74,[15, 21]), (65,[14, 22]), (19,[23, 24]), (16,[23, 19]), (19,[23, 25]), (20,[26, 27]), (2,[18, 20]), (29,[18, 22]), (74,[18, 28]), (26,[29, 30]), (100,[31, 20]), (87,[31, 30]), (13,[24, 28]), (20,[20, 27]), (20,[32, 30]), (100,[0]), (81,[1]), (1,[2]), (1,[3]), (1,[4]), (81,[5]), (65,[6]), (101,[7]), (9,[8]), (65,[9]), (19,[10]), (20,[11]), (4,[12]), (100,[13])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have hr := signed_clause hs CoordinateRelation0.terms (by
      have hSpread := p.quad_spread (i := 2) (j := 4) (k := 6) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 3) (b := 4)
          (c := 9) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 3) (b := 4) (c := 9) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 3) (b := 4) (c := 9) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (4,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (4,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (3,9,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (3,9,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 4) (W 6) (W 7))
      norm_num [CoordinateRelation0.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation0.terms) hs (by decide +kernel) hr
    unfold factor0
    norm_num [CoordinateRelation0.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation1.terms (by simpa [CoordinateRelation1.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation1.terms) hs (by decide +kernel) hr
    unfold factor1
    norm_num [CoordinateRelation1.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨349, false, (718531/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,9)) ≤ (((718531/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, false, (114620565267/200000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,1)) ≤ (((114620565267/200000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (176979/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((176979/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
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
  · have he := hb (⟨248, true, (165323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((165323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (12621/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((12621/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (60013/250000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (6449/40000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (142211/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (37991/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (556919/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (82567/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (710031/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (17007/40000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (215699/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (163377/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (66071/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (160973/250000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (6449/40000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (809963/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (250253/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (556919/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (33399/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  exact weighted_false p hbox hs hstate71


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmmpmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpmmm
