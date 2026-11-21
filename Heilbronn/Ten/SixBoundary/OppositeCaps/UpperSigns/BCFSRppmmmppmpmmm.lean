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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmppmpmm

/-! The scalar contradiction of the BC/FS route Rppmmmppmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppmpmmm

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

def facts : List SFact := [Bracket.fact (7,9,4) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,2) false, Bracket.fact (3,7,9) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-108523946501/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-102719417257/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5013657241/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((34923445371/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-60123865167/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-102969705927/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3227484331/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-129162414379/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((180599921/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((4541500011/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨589, false, (2649796703/4000000000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨149, false, (212839/500000)⟩, ⟨148, false, (72929308841/100000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨359, false, (367877/500000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨259, false, (367877/500000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨248, false, (31467179389/50000000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨239, false, (367877/500000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨45, false, (58776128367/100000000000)⟩, ⟨39, false, (398711990723/500000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨25, false, (81804007377/125000000000)⟩, ⟨24, false, (669703058487/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (79508253881/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127491/1000000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (42673999289/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (21106359169/50000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (4852729539/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (2649796703/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((2649796703/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (801604610213/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((801604610213/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (329172492739/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((329172492739/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (212839/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((212839/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (72929308841/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((72929308841/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (162429215279/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((162429215279/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (32105219583/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((32105219583/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (367877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((367877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (872509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((872509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (804148204333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((804148204333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (43647334013/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((43647334013/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (367877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((367877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50873059087/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50873059087/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (31467179389/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((31467179389/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (34938170131/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((34938170131/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (367877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((367877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (320975993393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((320975993393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (680047/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((680047/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (58776128367/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((58776128367/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (398711990723/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((398711990723/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (126105043641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((126105043641/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (872509/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((872509/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (828732797803/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((828732797803/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (104702003767/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((104702003767/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (81804007377/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((81804007377/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (669703058487/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((669703058487/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (12702488259/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-12702488259/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (79508253881/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-79508253881/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (127491/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-127491/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (42673999289/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-42673999289/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (287161/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-287161/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (46634550417/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-46634550417/250000000000))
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
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (21106359169/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-21106359169/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (4852729539/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpmm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-4852729539/50000000000))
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
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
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
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(1,[26, 138]), (-1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 9 2 4 1 8
def clause : Clause := [[(-1,[124, 789]), (1,[148, 279]), (-1,[128, 479]), (-1,[248, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C98

namespace C99
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C50.terms (by simpa [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    signed_clause hs C98.terms (by
      have h := p.upper_area.1
      norm_num [C98.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C99.terms (by
      have h := p.upper_area.2
      norm_num [C99.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 71, 57], ⟨25, true, (141527/500000)⟩⟩, ⟨.polynomial 1, [11, 46, 35], ⟨347, false, (500947/1000000)⟩⟩, ⟨.polynomial 2, [89, 75, 88, 83, 26], ⟨13, true, (55919/500000)⟩⟩, ⟨.polynomial 3, [89, 77, 86, 79, 28], ⟨18, true, (64573/500000)⟩⟩, ⟨.polynomial 4, [85, 73, 1, 74, 23], ⟨15, true, (93981/1000000)⟩⟩, ⟨.polynomial 5, [92, 66, 91, 72, 30], ⟨123, true, (59249/500000)⟩⟩, ⟨.polynomial 6, [57, 46, 55, 52, 11], ⟨346, true, (144861/1000000)⟩⟩, ⟨.polynomial 7, [55, 47, 54, 53, 12], ⟨356, true, (69637/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (69637/500000)⟩, ⟨346, true, (144861/1000000)⟩, ⟨123, true, (59249/500000)⟩, ⟨15, true, (93981/1000000)⟩, ⟨18, true, (64573/500000)⟩, ⟨13, true, (55919/500000)⟩, ⟨347, false, (500947/1000000)⟩, ⟨25, true, (141527/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 65, 79, 74, 32], ⟨357, true, (138271/1000000)⟩⟩, ⟨.polynomial 9, [90, 39, 4, 56, 17], ⟨59, true, (13003/125000)⟩⟩, ⟨.polynomial 10, [4, 44, 71, 55, 20], ⟨127, true, (196181/1000000)⟩⟩, ⟨.polynomial 11, [59, 45, 56, 49, 21], ⟨157, true, (114533/1000000)⟩⟩, ⟨.polynomial 12, [63, 42, 55, 50, 20], ⟨149, true, (114591/1000000)⟩⟩, ⟨.polynomial 13, [92, 47, 88, 58, 11], ⟨17, true, (103591/1000000)⟩⟩, ⟨.polynomial 14, [2, 101, 59, 13, 5, 100, 22], ⟨27, true, (117457/1000000)⟩⟩, ⟨.polynomial 15, [77, 94, 52, 102, 72, 97, 36], ⟨247, true, (22911/200000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (22911/200000)⟩, ⟨27, true, (117457/1000000)⟩, ⟨17, true, (103591/1000000)⟩, ⟨149, true, (114591/1000000)⟩, ⟨157, true, (114533/1000000)⟩, ⟨127, true, (196181/1000000)⟩, ⟨59, true, (13003/125000)⟩, ⟨357, true, (138271/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 94, 52, 103, 75, 97, 38], ⟨258, true, (306877/1000000)⟩⟩, ⟨.polynomial 17, [63, 1, 59, 78, 62, 77, 33], ⟨167, true, (17527/125000)⟩⟩, ⟨.polynomial 18, [64, 76, 58, 79, 61, 78, 34], ⟨169, true, (86539/500000)⟩⟩, ⟨.polynomial 19, [70, 76, 53, 85, 64, 81, 31], ⟨347, true, (43777/250000)⟩⟩, ⟨.polynomial 20, [46, 82, 51, 77, 52, 3, 31], ⟨478, true, (48817/500000)⟩⟩, ⟨.polynomial 21, [73, 106, 98, 86, 102, 81, 43], ⟨256, true, (15437/125000)⟩⟩, ⟨.polynomial 22, [104, 79, 74, 7, 99, 86, 43], ⟨247, true, (37843/250000)⟩⟩, ⟨.polynomial 23, [75, 106, 100, 86, 104, 82, 45], ⟨258, true, (307871/1000000)⟩⟩]
def state2 : List Endpoint := [⟨258, true, (307871/1000000)⟩, ⟨247, true, (37843/250000)⟩, ⟨256, true, (15437/125000)⟩, ⟨478, true, (48817/500000)⟩, ⟨347, true, (43777/250000)⟩, ⟨169, true, (86539/500000)⟩, ⟨167, true, (17527/125000)⟩, ⟨258, true, (306877/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 67, 53, 21, 14, 70, 32], ⟨69, true, (27213/200000)⟩⟩, ⟨.polynomial 25, [3, 68, 54, 19, 81, 71, 33], ⟨269, true, (1339/12500)⟩⟩, ⟨.polynomial 26, [92, 60, 83, 77, 90, 64, 40], ⟨357, true, (144173/1000000)⟩⟩, ⟨.polynomial 27, [84, 60, 81, 65, 3, 61, 41], ⟨578, true, (5153/50000)⟩⟩, ⟨.polynomial 28, [82, 15, 54, 89, 81, 62, 32], ⟨279, true, (76327/500000)⟩⟩, ⟨.polynomial 29, [75, 60, 10, 79, 69, 62, 34], ⟨468, true, (20929/200000)⟩⟩, ⟨.polynomial 30, [91, 98, 106, 85, 116, 0, 55], ⟨168, true, (13303/100000)⟩⟩, ⟨.polynomial 31, [79, 57, 61, 70, 74, 3, 38], ⟨178, true, (69279/500000)⟩⟩]
def state3 : List Endpoint := [⟨178, true, (69279/500000)⟩, ⟨168, true, (13303/100000)⟩, ⟨468, true, (20929/200000)⟩, ⟨279, true, (76327/500000)⟩, ⟨578, true, (5153/50000)⟩, ⟨357, true, (144173/1000000)⟩, ⟨269, true, (1339/12500)⟩, ⟨69, true, (27213/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨178, true, (69279/500000)⟩, ⟨168, true, (13303/100000)⟩, ⟨468, true, (20929/200000)⟩, ⟨279, true, (76327/500000)⟩, ⟨578, true, (5153/50000)⟩, ⟨357, true, (144173/1000000)⟩, ⟨269, true, (1339/12500)⟩, ⟨69, true, (27213/200000)⟩, ⟨247, true, (37843/250000)⟩, ⟨256, true, (15437/125000)⟩, ⟨478, true, (48817/500000)⟩, ⟨347, true, (43777/250000)⟩, ⟨169, true, (86539/500000)⟩, ⟨167, true, (17527/125000)⟩, ⟨27, true, (117457/1000000)⟩, ⟨17, true, (103591/1000000)⟩, ⟨149, true, (114591/1000000)⟩, ⟨157, true, (114533/1000000)⟩, ⟨127, true, (196181/1000000)⟩, ⟨356, true, (69637/500000)⟩, ⟨346, true, (144861/1000000)⟩, ⟨18, true, (64573/500000)⟩, ⟨589, false, (2649796703/4000000000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨149, false, (212839/500000)⟩, ⟨148, false, (72929308841/100000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨259, false, (367877/500000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨248, false, (31467179389/50000000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨239, false, (367877/500000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨14, false, (680047/1000000)⟩, ⟨45, false, (58776128367/100000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨25, false, (81804007377/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 28, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 62, 64, 66, 67, 68, 69, 70, 72, 73, 74, 76, 78, 80, 82, 83, 84, 87, 89, 92, 93, 94, 95, 96, 97, 100, 101, 103, 104, 107, 109, 110, 111, 112, 113, 115, 117, 118, 119] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 45, 58, 49, 61, 46, 26], ⟨379, true, (135937/1000000)⟩⟩, ⟨.polynomial 33, [15, 75, 66], ⟨25, true, (303457/1000000)⟩⟩, ⟨.polynomial 34, [82, 9, 57], ⟨39, true, (64413/200000)⟩⟩, ⟨.polynomial 35, [79, 18, 53], ⟨14, true, (289591/1000000)⟩⟩, ⟨.polynomial 36, [75, 70, 24], ⟨234, true, (330861/1000000)⟩⟩, ⟨.polynomial 37, [76, 14, 24], ⟨235, true, (35577/100000)⟩⟩, ⟨.polynomial 38, [72, 70, 8], ⟨248, true, (58129/200000)⟩⟩, ⟨.polynomial 39, [15, 10, 56], ⟨249, true, (198513/500000)⟩⟩]
def state4 : List Endpoint := [⟨249, true, (198513/500000)⟩, ⟨248, true, (58129/200000)⟩, ⟨235, true, (35577/100000)⟩, ⟨234, true, (330861/1000000)⟩, ⟨14, true, (289591/1000000)⟩, ⟨39, true, (64413/200000)⟩, ⟨25, true, (303457/1000000)⟩, ⟨379, true, (135937/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [73, 11, 55], ⟨259, true, (169327/500000)⟩⟩, ⟨.polynomial 41, [20, 8, 58], ⟨349, true, (80809/200000)⟩⟩, ⟨.polynomial 42, [15, 9, 57], ⟨359, true, (37311/100000)⟩⟩, ⟨.polynomial 43, [70, 68, 24], ⟨137, true, (40777/125000)⟩⟩, ⟨.polynomial 44, [71, 68, 13], ⟨138, true, (31903/100000)⟩⟩, ⟨.polynomial 45, [72, 68, 25], ⟨139, true, (179539/500000)⟩⟩, ⟨.polynomial 46, [64, 24, 14], ⟨148, true, (41149/125000)⟩⟩, ⟨.polynomial 47, [25, 64, 60], ⟨489, true, (141817/500000)⟩⟩]
def state5 : List Endpoint := [⟨489, true, (141817/500000)⟩, ⟨148, true, (41149/125000)⟩, ⟨139, true, (179539/500000)⟩, ⟨138, true, (31903/100000)⟩, ⟨137, true, (40777/125000)⟩, ⟨359, true, (37311/100000)⟩, ⟨349, true, (80809/200000)⟩, ⟨259, true, (169327/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [12, 55], ⟨15, true, (123207/1000000)⟩⟩, ⟨.polynomial 49, [12], ⟨123, true, (330861/1000000)⟩⟩, ⟨.polynomial 50, [1], ⟨13, true, (123207/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 84, 93, 33, 100, 13], ⟨357, true, (7459/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 84, 92, 103, 97, 88, 72], ⟨456, true, (142659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 40, 96, 101, 94, 7, 69], ⟨169, true, (178083/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 2, 96, 101, 95, 8, 70], ⟨179, true, (121361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 79, 95, 103, 19, 85, 8], ⟨146, true, (371453/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (371453/1000000)⟩, ⟨179, true, (121361/1000000)⟩, ⟨169, true, (178083/1000000)⟩, ⟨456, true, (142659/1000000)⟩, ⟨357, true, (7459/50000)⟩, ⟨13, true, (123207/1000000)⟩, ⟨123, true, (330861/1000000)⟩, ⟨15, true, (123207/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 80, 96, 104, 39, 12, 24], ⟨167, true, (151083/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [64, 78, 99, 101, 108, 91, 34], ⟨267, true, (3913/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [64, 76, 41, 102, 104, 87, 13], ⟨378, true, (149347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 47, 93, 98, 25, 108, 104], ⟨56, true, (1077/3125)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 48, 94, 99, 93, 8, 81], ⟨567, true, (50569/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 4,8, true⟩, [65, 84, 35, 100, 22, 90, 13], ⟨468, true, (71039/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 80, 48, 38, 21, 81, 78], ⟨579, true, (23831/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [65, 1, 95, 97, 115, 27, 52], ⟨16, true, (3981/31250)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (3981/31250)⟩, ⟨579, true, (23831/200000)⟩, ⟨468, true, (71039/500000)⟩, ⟨567, true, (50569/500000)⟩, ⟨56, true, (1077/3125)⟩, ⟨378, true, (149347/1000000)⟩, ⟨267, true, (3913/40000)⟩, ⟨167, true, (151083/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [65, 49, 50, 97, 27, 95, 94], ⟨347, true, (220833/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 50, 51, 98, 99, 12, 9], ⟨467, true, (136783/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 4,8, true⟩, [66, 3, 37, 99, 27, 86, 18], ⟨478, true, (9319/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, true⟩, [66, 11, 94, 55, 17, 102], ⟨126, true, (50493/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [67, 86, 24, 3, 67], ⟨137, false, (279557/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [68, 87, 25, 4, 97, 91], ⟨157, true, (30351/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [69, 88, 26, 5, 27, 89, 86], ⟨579, true, (122841/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 1, 27, 19, 124, 37, 123], ⟨27, true, (85843/500000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (85843/500000)⟩, ⟨579, true, (122841/1000000)⟩, ⟨157, true, (30351/250000)⟩, ⟨137, false, (279557/500000)⟩, ⟨126, true, (50493/250000)⟩, ⟨478, true, (9319/62500)⟩, ⟨467, true, (136783/1000000)⟩, ⟨347, true, (220833/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨27, true, (85843/500000)⟩, ⟨579, true, (122841/1000000)⟩, ⟨157, true, (30351/250000)⟩, ⟨137, false, (279557/500000)⟩, ⟨126, true, (50493/250000)⟩, ⟨478, true, (9319/62500)⟩, ⟨467, true, (136783/1000000)⟩, ⟨16, true, (3981/31250)⟩, ⟨567, true, (50569/500000)⟩, ⟨56, true, (1077/3125)⟩, ⟨378, true, (149347/1000000)⟩, ⟨267, true, (3913/40000)⟩, ⟨167, true, (151083/1000000)⟩, ⟨146, true, (371453/1000000)⟩, ⟨179, true, (121361/1000000)⟩, ⟨169, true, (178083/1000000)⟩, ⟨456, true, (142659/1000000)⟩, ⟨357, true, (7459/50000)⟩, ⟨13, true, (123207/1000000)⟩, ⟨123, true, (330861/1000000)⟩, ⟨489, true, (141817/500000)⟩, ⟨148, true, (41149/125000)⟩, ⟨139, true, (179539/500000)⟩, ⟨138, true, (31903/100000)⟩, ⟨359, true, (37311/100000)⟩, ⟨349, true, (80809/200000)⟩, ⟨249, true, (198513/500000)⟩, ⟨14, true, (289591/1000000)⟩, ⟨39, true, (64413/200000)⟩, ⟨379, true, (135937/1000000)⟩, ⟨178, true, (69279/500000)⟩, ⟨168, true, (13303/100000)⟩, ⟨578, true, (5153/50000)⟩, ⟨149, true, (114591/1000000)⟩, ⟨589, false, (2649796703/4000000000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨149, false, (212839/500000)⟩, ⟨148, false, (72929308841/100000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 32, 36, 37, 39, 40, 41, 44, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 77, 80, 81, 82, 83, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117, 118, 121, 122, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 12, 61, 62, 19, 73], ⟨236, true, (317/3125)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [41, 32, 61, 63, 84, 83, 82], ⟨26, true, (119939/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [42, 33, 62, 64, 31, 16, 53], ⟨679, true, (106003/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [42, 18, 62, 65, 68, 28], ⟨346, true, (157173/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [43, 19, 63, 66, 67, 28], ⟨356, true, (30549/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [44, 20, 64, 67, 48, 38], ⟨146, false, (606639/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [45, 21, 65, 68, 70, 27, 26], ⟨468, true, (30819/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [46, 22, 66, 69, 49, 44], ⟨469, false, (63487/100000)⟩⟩]
def state9 : List Endpoint := [⟨469, false, (63487/100000)⟩, ⟨468, true, (30819/200000)⟩, ⟨146, false, (606639/1000000)⟩, ⟨356, true, (30549/200000)⟩, ⟨346, true, (157173/1000000)⟩, ⟨679, true, (106003/1000000)⟩, ⟨26, true, (119939/1000000)⟩, ⟨236, true, (317/3125)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [47, 23, 67, 70, 49, 60], ⟨156, false, (609417/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 6, 62, 15, 36, 16, 84], ⟨17, true, (65431/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [46, 61, 63, 15, 75, 33, 32], ⟨137, true, (381069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [47, 62, 64, 16, 7, 71, 70], ⟨367, true, (20413/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [48, 63, 65, 17, 25, 43, 27], ⟨167, true, (88457/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 0, 21, 15, 79, 78, 9], ⟨347, true, (227421/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 65, 15, 46, 94, 93, 42], ⟨37, true, (8599/25000)⟩⟩, ⟨.polynomial 51, [3, 23], ⟨35, true, (710053/1000000)⟩⟩]
def state10 : List Endpoint := [⟨35, true, (710053/1000000)⟩, ⟨37, true, (8599/25000)⟩, ⟨347, true, (227421/1000000)⟩, ⟨167, true, (88457/500000)⟩, ⟨367, true, (20413/200000)⟩, ⟨137, true, (381069/1000000)⟩, ⟨17, true, (65431/500000)⟩, ⟨156, false, (609417/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [4, 22], ⟨134, true, (372849/500000)⟩⟩, ⟨.polynomial 53, [5, 25], ⟨135, true, (710053/1000000)⟩⟩, ⟨.polynomial 0, [18, 94, 86], ⟨25, true, (178843/500000)⟩⟩, ⟨.polynomial 54, [17, 93, 86], ⟨28, true, (305939/1000000)⟩⟩, ⟨.polynomial 55, [97, 10, 74], ⟨14, true, (158431/500000)⟩⟩, ⟨.polynomial 56, [20, 32, 9], ⟨237, true, (30133/100000)⟩⟩, ⟨.polynomial 57, [91, 89, 15], ⟨248, true, (68019/200000)⟩⟩, ⟨.polynomial 58, [27, 90, 54], ⟨128, true, (214001/500000)⟩⟩]
def state11 : List Endpoint := [⟨128, true, (214001/500000)⟩, ⟨248, true, (68019/200000)⟩, ⟨237, true, (30133/100000)⟩, ⟨14, true, (158431/500000)⟩, ⟨28, true, (305939/1000000)⟩, ⟨25, true, (178843/500000)⟩, ⟨135, true, (710053/1000000)⟩, ⟨134, true, (372849/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨128, true, (214001/500000)⟩, ⟨248, true, (68019/200000)⟩, ⟨237, true, (30133/100000)⟩, ⟨14, true, (158431/500000)⟩, ⟨28, true, (305939/1000000)⟩, ⟨25, true, (178843/500000)⟩, ⟨135, true, (710053/1000000)⟩, ⟨134, true, (372849/500000)⟩, ⟨35, true, (710053/1000000)⟩, ⟨37, true, (8599/25000)⟩, ⟨347, true, (227421/1000000)⟩, ⟨167, true, (88457/500000)⟩, ⟨367, true, (20413/200000)⟩, ⟨137, true, (381069/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨468, true, (30819/200000)⟩, ⟨146, false, (606639/1000000)⟩, ⟨356, true, (30549/200000)⟩, ⟨579, true, (122841/1000000)⟩, ⟨478, true, (9319/62500)⟩, ⟨567, true, (50569/500000)⟩, ⟨56, true, (1077/3125)⟩, ⟨378, true, (149347/1000000)⟩, ⟨179, true, (121361/1000000)⟩, ⟨169, true, (178083/1000000)⟩, ⟨456, true, (142659/1000000)⟩, ⟨357, true, (7459/50000)⟩, ⟨13, true, (123207/1000000)⟩, ⟨123, true, (330861/1000000)⟩, ⟨138, true, (31903/100000)⟩, ⟨249, true, (198513/500000)⟩, ⟨379, true, (135937/1000000)⟩, ⟨178, true, (69279/500000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨148, false, (72929308841/100000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (287161/500000)⟩, ⟨245, true, (46634550417/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 25, 29, 32, 33, 34, 38, 39, 40, 41, 42, 43, 47, 50, 53, 54, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 106, 107] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [40, 13, 50], ⟨347, false, (199439/500000)⟩⟩, ⟨.polynomial 1, [41, 11, 51], ⟨137, false, (276263/500000)⟩⟩, ⟨.polynomial 59, [28, 33, 20], ⟨359, true, (203979/500000)⟩⟩, ⟨.polynomial 60, [60, 58, 27], ⟨139, true, (364083/1000000)⟩⟩, ⟨.polynomial 61, [54, 23, 36], ⟨148, true, (190331/500000)⟩⟩, ⟨.polynomial 62, [13, 62, 32, 22, 43], ⟨36, true, (97253/1000000)⟩⟩, ⟨.polynomial 63, [34, 18, 8, 63, 4], ⟨236, true, (111837/1000000)⟩⟩, ⟨.polynomial 64, [14, 19, 17, 64, 5], ⟨346, true, (176027/1000000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (176027/1000000)⟩, ⟨236, true, (111837/1000000)⟩, ⟨36, true, (97253/1000000)⟩, ⟨148, true, (190331/500000)⟩, ⟨139, true, (364083/1000000)⟩, ⟨359, true, (203979/500000)⟩, ⟨137, false, (276263/500000)⟩, ⟨347, false, (199439/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [14, 63, 5, 65, 44], ⟨356, true, (160031/1000000)⟩⟩, ⟨.polynomial 65, [80, 16, 12, 37, 51], ⟨13, true, (199423/1000000)⟩⟩, ⟨.polynomial 10, [38, 60, 73, 23, 50], ⟨127, true, (142979/500000)⟩⟩, ⟨.polynomial 11, [17, 61, 24, 65, 51], ⟨157, true, (16387/125000)⟩⟩, ⟨.polynomial 12, [19, 61, 8, 66, 50], ⟨149, true, (16561/125000)⟩⟩, ⟨.polynomial 13, [22, 63, 82, 26, 12], ⟨17, true, (169043/1000000)⟩⟩, ⟨.polynomial 66, [63, 23, 10, 82, 11, 0, 52], ⟨79, true, (38627/250000)⟩⟩, ⟨.polynomial 18, [72, 45, 70, 78, 11, 77, 58], ⟨169, true, (24183/125000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (24183/125000)⟩, ⟨79, true, (38627/250000)⟩, ⟨17, true, (169043/1000000)⟩, ⟨149, true, (16561/125000)⟩, ⟨157, true, (16387/125000)⟩, ⟨127, true, (142979/500000)⟩, ⟨13, true, (199423/1000000)⟩, ⟨356, true, (160031/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [21, 29, 77, 6, 84, 44, 54], ⟨27, true, (106371/500000)⟩⟩, ⟨.polynomial 68, [77, 7, 83, 45, 21, 74, 54], ⟨26, true, (24223/200000)⟩⟩, ⟨.polynomial 69, [82, 75, 43, 46, 80, 24, 58], ⟨256, true, (149589/1000000)⟩⟩, ⟨.polynomial 70, [83, 32, 72, 47, 80, 26, 57], ⟨247, true, (9811/50000)⟩⟩, ⟨.polynomial 71, [1, 33, 40, 48, 81, 77, 58], ⟨267, true, (56799/500000)⟩⟩, ⟨.polynomial 72, [12, 71, 41, 28, 33, 75, 37], ⟨357, true, (85113/500000)⟩⟩, ⟨.polynomial 73, [71, 32, 18, 75, 19, 72, 60], ⟨479, true, (106531/1000000)⟩⟩, ⟨.polynomial 74, [18, 84, 23, 76, 24, 11, 65], ⟨578, true, (68573/500000)⟩⟩]
def state14 : List Endpoint := [⟨578, true, (68573/500000)⟩, ⟨479, true, (106531/1000000)⟩, ⟨357, true, (85113/500000)⟩, ⟨267, true, (56799/500000)⟩, ⟨247, true, (9811/50000)⟩, ⟨256, true, (149589/1000000)⟩, ⟨26, true, (24223/200000)⟩, ⟨27, true, (106371/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [31, 90, 27, 80, 14, 39, 70], ⟨168, true, (977/6250)⟩⟩, ⟨.polynomial 76, [32, 73, 12, 47, 21, 44, 64], ⟨178, true, (178353/1000000)⟩⟩, ⟨.polynomial 77, [89, 74, 26, 3, 27, 49, 61], ⟨279, true, (6011/31250)⟩⟩, ⟨.polynomial 32, [34, 75, 56, 4, 85, 50, 62], ⟨379, true, (15717/100000)⟩⟩, ⟨.polynomial 33, [11, 96, 89], ⟨25, true, (199371/500000)⟩⟩, ⟨.polynomial 35, [98, 15, 79], ⟨14, true, (355043/1000000)⟩⟩, ⟨.polynomial 36, [23, 92, 22], ⟨234, true, (5951/15625)⟩⟩, ⟨.polynomial 78, [24, 10, 43], ⟨237, true, (131/400)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (131/400)⟩, ⟨234, true, (5951/15625)⟩, ⟨14, true, (355043/1000000)⟩, ⟨25, true, (199371/500000)⟩, ⟨379, true, (15717/100000)⟩, ⟨279, true, (6011/31250)⟩, ⟨178, true, (178353/1000000)⟩, ⟨168, true, (977/6250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [12, 21, 82], ⟨124, true, (287589/500000)⟩⟩, ⟨.polynomial 42, [11, 5, 51], ⟨359, true, (450237/1000000)⟩⟩, ⟨.polynomial 44, [91, 90, 9], ⟨138, true, (4279/12500)⟩⟩, ⟨.polynomial 45, [92, 90, 19], ⟨139, true, (47433/125000)⟩⟩, ⟨.polynomial 46, [86, 55, 10], ⟨148, true, (420457/1000000)⟩⟩, ⟨.polynomial 47, [56, 14, 85], ⟨489, true, (69727/200000)⟩⟩, ⟨.polynomial 80, [26, 58, 49], ⟨156, true, (102287/250000)⟩⟩, ⟨.polynomial 49, [8], ⟨123, true, (5951/15625)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (5951/15625)⟩, ⟨156, true, (102287/250000)⟩, ⟨489, true, (69727/200000)⟩, ⟨148, true, (420457/1000000)⟩, ⟨139, true, (47433/125000)⟩, ⟨138, true, (4279/12500)⟩, ⟨359, true, (450237/1000000)⟩, ⟨124, true, (287589/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨123, true, (5951/15625)⟩, ⟨156, true, (102287/250000)⟩, ⟨489, true, (69727/200000)⟩, ⟨148, true, (420457/1000000)⟩, ⟨139, true, (47433/125000)⟩, ⟨138, true, (4279/12500)⟩, ⟨359, true, (450237/1000000)⟩, ⟨124, true, (287589/500000)⟩, ⟨237, true, (131/400)⟩, ⟨234, true, (5951/15625)⟩, ⟨14, true, (355043/1000000)⟩, ⟨25, true, (199371/500000)⟩, ⟨379, true, (15717/100000)⟩, ⟨279, true, (6011/31250)⟩, ⟨178, true, (178353/1000000)⟩, ⟨578, true, (68573/500000)⟩, ⟨479, true, (106531/1000000)⟩, ⟨357, true, (85113/500000)⟩, ⟨267, true, (56799/500000)⟩, ⟨247, true, (9811/50000)⟩, ⟨256, true, (149589/1000000)⟩, ⟨26, true, (24223/200000)⟩, ⟨79, true, (38627/250000)⟩, ⟨17, true, (169043/1000000)⟩, ⟨157, true, (16387/125000)⟩, ⟨127, true, (142979/500000)⟩, ⟨13, true, (199423/1000000)⟩, ⟨356, true, (160031/1000000)⟩, ⟨346, true, (176027/1000000)⟩, ⟨236, true, (111837/1000000)⟩, ⟨36, true, (97253/1000000)⟩, ⟨248, true, (68019/200000)⟩, ⟨135, true, (710053/1000000)⟩, ⟨134, true, (372849/500000)⟩, ⟨35, true, (710053/1000000)⟩, ⟨367, true, (20413/200000)⟩, ⟨137, true, (381069/1000000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨56, true, (1077/3125)⟩, ⟨456, true, (142659/1000000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨139, false, (162429215279/250000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 31, 32, 33, 34, 41, 46, 47, 48, 52, 53, 54, 61, 65, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 112] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [53, 66, 70, 21, 22, 13, 54], ⟨679, true, (15197/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 28, 39, 31, 72, 5, 56], ⟨169, true, (25769/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 64, 72, 32, 12, 35, 5], ⟨146, true, (1374/3125)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 65, 73, 33, 26, 39, 17], ⟨167, true, (209929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [53, 32, 72, 33, 15, 38, 78], ⟨56, true, (9357/25000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [54, 33, 73, 34, 80, 31, 15], ⟨16, true, (154069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [55, 34, 74, 35, 73, 23, 65], ⟨567, true, (104187/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 31, 32, 74, 16, 72, 40], ⟨347, true, (238931/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (238931/1000000)⟩, ⟨567, true, (104187/1000000)⟩, ⟨16, true, (154069/1000000)⟩, ⟨56, true, (9357/25000)⟩, ⟨167, true, (209929/1000000)⟩, ⟨146, true, (1374/3125)⟩, ⟨169, true, (25769/125000)⟩, ⟨679, true, (15197/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [55, 32, 33, 75, 76, 47, 5], ⟨467, true, (30011/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [56, 33, 34, 76, 40, 67, 12], ⟨478, true, (17021/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [56, 7, 73, 38, 75, 54], ⟨356, false, (163257/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [57, 67, 47, 3, 37, 21], ⟨17, true, (176233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [58, 68, 48, 4, 12, 19], ⟨127, true, (291659/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [59, 69, 49, 5, 59], ⟨137, false, (67627/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [60, 70, 50, 6, 60], ⟨147, false, (252947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 71, 51, 7, 21, 72, 70], ⟨579, true, (65529/500000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (65529/500000)⟩, ⟨147, false, (252947/1000000)⟩, ⟨137, false, (67627/125000)⟩, ⟨127, true, (291659/1000000)⟩, ⟨17, true, (176233/1000000)⟩, ⟨356, false, (163257/500000)⟩, ⟨478, true, (17021/100000)⟩, ⟨467, true, (30011/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [60, 17, 79, 43, 92, 27, 91], ⟨26, true, (31397/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 18, 80, 44, 51, 43], ⟨36, true, (112261/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 42, 54, 35, 94, 29, 93], ⟨27, true, (226533/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [5, 15, 54, 82, 19, 27], ⟨236, true, (32037/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [6, 16, 55, 83, 53, 12], ⟨346, true, (181751/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [7, 17, 56, 84, 67, 6], ⟨146, false, (120337/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 20, 83, 85, 54, 28], ⟨356, true, (166083/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 21, 84, 86, 87, 26, 25], ⟨468, true, (176463/1000000)⟩⟩]
def state19 : List Endpoint := [⟨468, true, (176463/1000000)⟩, ⟨356, true, (166083/1000000)⟩, ⟨146, false, (120337/200000)⟩, ⟨346, true, (181751/1000000)⟩, ⟨236, true, (32037/250000)⟩, ⟨27, true, (226533/1000000)⟩, ⟨36, true, (112261/1000000)⟩, ⟨26, true, (31397/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨468, true, (176463/1000000)⟩, ⟨356, true, (166083/1000000)⟩, ⟨146, false, (120337/200000)⟩, ⟨346, true, (181751/1000000)⟩, ⟨236, true, (32037/250000)⟩, ⟨27, true, (226533/1000000)⟩, ⟨36, true, (112261/1000000)⟩, ⟨26, true, (31397/250000)⟩, ⟨579, true, (65529/500000)⟩, ⟨127, true, (291659/1000000)⟩, ⟨17, true, (176233/1000000)⟩, ⟨356, false, (163257/500000)⟩, ⟨478, true, (17021/100000)⟩, ⟨467, true, (30011/200000)⟩, ⟨567, true, (104187/1000000)⟩, ⟨16, true, (154069/1000000)⟩, ⟨56, true, (9357/25000)⟩, ⟨167, true, (209929/1000000)⟩, ⟨169, true, (25769/125000)⟩, ⟨679, true, (15197/125000)⟩, ⟨123, true, (5951/15625)⟩, ⟨139, true, (47433/125000)⟩, ⟨138, true, (4279/12500)⟩, ⟨379, true, (15717/100000)⟩, ⟨178, true, (178353/1000000)⟩, ⟨578, true, (68573/500000)⟩, ⟨479, true, (106531/1000000)⟩, ⟨357, true, (85113/500000)⟩, ⟨267, true, (56799/500000)⟩, ⟨247, true, (9811/50000)⟩, ⟨256, true, (149589/1000000)⟩, ⟨157, true, (16387/125000)⟩, ⟨13, true, (199423/1000000)⟩, ⟨134, true, (372849/500000)⟩, ⟨156, false, (609417/1000000)⟩, ⟨158, false, (801604610213/1000000000000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 28, 29, 36, 38, 39, 40, 41, 42, 43, 44, 48, 50, 57, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [2, 17, 13, 50, 57, 22, 55], ⟨378, true, (77589/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [37, 49, 27, 13, 34, 23, 22], ⟨137, true, (81781/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [38, 50, 28, 14, 5, 57, 56], ⟨367, true, (105537/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [37, 20, 17, 34, 61, 36, 6], ⟨347, true, (244853/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [39, 28, 29, 35, 20, 19, 67], ⟨67, true, (166031/1000000)⟩⟩, ⟨.polynomial 51, [2, 19], ⟨35, true, (358287/500000)⟩⟩, ⟨.polynomial 52, [3, 19], ⟨134, true, (381221/500000)⟩⟩, ⟨.polynomial 0, [12, 71, 67], ⟨25, true, (412533/1000000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (412533/1000000)⟩, ⟨134, true, (381221/500000)⟩, ⟨35, true, (358287/500000)⟩, ⟨67, true, (166031/1000000)⟩, ⟨347, true, (244853/1000000)⟩, ⟨367, true, (105537/1000000)⟩, ⟨137, true, (81781/200000)⟩, ⟨378, true, (77589/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [15, 71, 67], ⟨28, true, (77897/250000)⟩⟩, ⟨.polynomial 81, [15, 4, 6], ⟨37, true, (383829/1000000)⟩⟩, ⟨.polynomial 55, [75, 20, 60], ⟨14, true, (362233/1000000)⟩⟩, ⟨.polynomial 82, [15, 72, 14], ⟨234, true, (402899/1000000)⟩⟩, ⟨.polynomial 83, [16, 42, 13], ⟨235, true, (22191/50000)⟩⟩, ⟨.polynomial 56, [17, 41, 10], ⟨237, true, (347283/1000000)⟩⟩, ⟨.polynomial 84, [43, 23, 64], ⟨124, true, (580879/1000000)⟩⟩, ⟨.polynomial 57, [76, 74, 15], ⟨248, true, (362463/1000000)⟩⟩]
def state21 : List Endpoint := [⟨248, true, (362463/1000000)⟩, ⟨124, true, (580879/1000000)⟩, ⟨237, true, (347283/1000000)⟩, ⟨235, true, (22191/50000)⟩, ⟨234, true, (402899/1000000)⟩, ⟨14, true, (362233/1000000)⟩, ⟨37, true, (383829/1000000)⟩, ⟨28, true, (77897/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 1, [56, 14, 66], ⟨347, false, (185521/500000)⟩⟩, ⟨.polynomial 1, [57, 13, 67], ⟨137, false, (267547/500000)⟩⟩, ⟨.polynomial 59, [45, 41, 26], ⟨359, true, (229227/500000)⟩⟩, ⟨.polynomial 60, [75, 73, 37], ⟨139, true, (49019/125000)⟩⟩, ⟨.polynomial 85, [51, 34, 37], ⟨156, true, (111303/250000)⟩⟩, ⟨.polynomial 86, [35, 29, 40], ⟨569, true, (356821/1000000)⟩⟩, ⟨.polynomial 62, [16, 78, 54, 23, 60], ⟨36, true, (114339/1000000)⟩⟩, ⟨.polynomial 63, [43, 20, 9, 79, 5], ⟨236, true, (33869/250000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (33869/250000)⟩, ⟨36, true, (114339/1000000)⟩, ⟨569, true, (356821/1000000)⟩, ⟨156, true, (111303/250000)⟩, ⟨139, true, (49019/125000)⟩, ⟨359, true, (229227/500000)⟩, ⟨137, false, (267547/500000)⟩, ⟨347, false, (185521/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨236, true, (33869/250000)⟩, ⟨36, true, (114339/1000000)⟩, ⟨569, true, (356821/1000000)⟩, ⟨156, true, (111303/250000)⟩, ⟨139, true, (49019/125000)⟩, ⟨359, true, (229227/500000)⟩, ⟨137, false, (267547/500000)⟩, ⟨347, false, (185521/500000)⟩, ⟨248, true, (362463/1000000)⟩, ⟨124, true, (580879/1000000)⟩, ⟨235, true, (22191/50000)⟩, ⟨234, true, (402899/1000000)⟩, ⟨14, true, (362233/1000000)⟩, ⟨37, true, (383829/1000000)⟩, ⟨28, true, (77897/250000)⟩, ⟨25, true, (412533/1000000)⟩, ⟨134, true, (381221/500000)⟩, ⟨347, true, (244853/1000000)⟩, ⟨367, true, (105537/1000000)⟩, ⟨137, true, (81781/200000)⟩, ⟨378, true, (77589/500000)⟩, ⟨468, true, (176463/1000000)⟩, ⟨356, false, (163257/500000)⟩, ⟨478, true, (17021/100000)⟩, ⟨467, true, (30011/200000)⟩, ⟨123, true, (5951/15625)⟩, ⟨138, true, (4279/12500)⟩, ⟨357, true, (85113/500000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨138, false, (32105219583/50000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨349, false, (804148204333/1000000000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨35, false, (872509/1000000)⟩, ⟨34, false, (828732797803/1000000000000)⟩, ⟨28, false, (104702003767/200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (12702488259/100000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 35, 36, 37, 44, 46, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [16, 18, 17, 47, 6], ⟨346, true, (48233/250000)⟩⟩, ⟨.polynomial 87, [48, 21, 27, 19, 7], ⟨368, true, (47243/500000)⟩⟩, ⟨.polynomial 88, [17, 51, 58, 12, 39], ⟨245, true, (101099/500000)⟩⟩, ⟨.polynomial 65, [60, 19, 15, 28, 37], ⟨13, true, (239129/1000000)⟩⟩, ⟨.polynomial 10, [29, 46, 13, 23, 36], ⟨127, true, (31267/100000)⟩⟩, ⟨.polynomial 12, [21, 46, 9, 50, 35], ⟨149, true, (138359/1000000)⟩⟩, ⟨.polynomial 89, [53, 8, 52, 9, 28], ⟨169, true, (5711/25000)⟩⟩, ⟨.polynomial 13, [20, 49, 62, 26, 14], ⟨17, true, (39739/200000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (39739/200000)⟩, ⟨169, true, (5711/25000)⟩, ⟨149, true, (138359/1000000)⟩, ⟨127, true, (31267/100000)⟩, ⟨13, true, (239129/1000000)⟩, ⟨245, true, (101099/500000)⟩, ⟨368, true, (47243/500000)⟩, ⟨346, true, (48233/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 90, [35, 50, 27, 52, 15], ⟨157, true, (36289/250000)⟩⟩, ⟨.polynomial 68, [59, 5, 63, 34, 23, 56, 38], ⟨26, true, (67463/500000)⟩⟩, ⟨.polynomial 70, [7, 29, 54, 35, 61, 26, 40], ⟨247, true, (13539/62500)⟩⟩, ⟨.polynomial 91, [63, 30, 35, 36, 0, 58, 43], ⟨267, true, (132109/1000000)⟩⟩, ⟨.polynomial 73, [53, 29, 16, 56, 17, 54, 42], ⟨479, true, (29191/250000)⟩⟩, ⟨.polynomial 92, [24, 4, 29, 64, 38, 57, 47], ⟨357, true, (11793/62500)⟩⟩, ⟨.polynomial 75, [30, 68, 26, 12, 10, 35, 52], ⟨168, true, (88889/500000)⟩⟩, ⟨.polynomial 76, [31, 55, 9, 35, 19, 38, 46], ⟨178, true, (4947/25000)⟩⟩]
def state24 : List Endpoint := [⟨178, true, (4947/25000)⟩, ⟨168, true, (88889/500000)⟩, ⟨357, true, (11793/62500)⟩, ⟨479, true, (29191/250000)⟩, ⟨267, true, (132109/1000000)⟩, ⟨247, true, (13539/62500)⟩, ⟨26, true, (67463/500000)⟩, ⟨157, true, (36289/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [16, 68, 15], ⟨234, true, (13169/31250)⟩⟩, ⟨.polynomial 78, [17, 5, 35], ⟨237, true, (186561/500000)⟩⟩, ⟨.polynomial 93, [48, 4, 37], ⟨157, false, (68729/250000)⟩⟩, ⟨.polynomial 44, [66, 17, 4], ⟨138, true, (22829/62500)⟩⟩, ⟨.polynomial 45, [67, 66, 13], ⟨139, true, (10361/25000)⟩⟩, ⟨.polynomial 46, [63, 44, 5], ⟨148, true, (46109/100000)⟩⟩, ⟨.polynomial 49, [5], ⟨123, true, (13169/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 73, 77, 13, 79, 20, 66], ⟨456, true, (145441/1000000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (145441/1000000)⟩, ⟨123, true, (13169/31250)⟩, ⟨148, true, (46109/100000)⟩, ⟨139, true, (10361/25000)⟩, ⟨138, true, (22829/62500)⟩, ⟨157, false, (68729/250000)⟩, ⟨237, true, (186561/500000)⟩, ⟨234, true, (13169/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨456, true, (145441/1000000)⟩, ⟨123, true, (13169/31250)⟩, ⟨148, true, (46109/100000)⟩, ⟨139, true, (10361/25000)⟩, ⟨138, true, (22829/62500)⟩, ⟨157, false, (68729/250000)⟩, ⟨237, true, (186561/500000)⟩, ⟨234, true, (13169/31250)⟩, ⟨178, true, (4947/25000)⟩, ⟨357, true, (11793/62500)⟩, ⟨479, true, (29191/250000)⟩, ⟨247, true, (13539/62500)⟩, ⟨157, true, (36289/250000)⟩, ⟨17, true, (39739/200000)⟩, ⟨127, true, (31267/100000)⟩, ⟨368, true, (47243/500000)⟩, ⟨346, true, (48233/250000)⟩, ⟨236, true, (33869/250000)⟩, ⟨36, true, (114339/1000000)⟩, ⟨248, true, (362463/1000000)⟩, ⟨134, true, (381221/500000)⟩, ⟨367, true, (105537/1000000)⟩, ⟨137, true, (81781/200000)⟩, ⟨489, false, (329172492739/500000000000)⟩, ⟨135, false, (872509/1000000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨125, false, (50873059087/62500000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨234, false, (320975993393/500000000000)⟩, ⟨38, false, (126105043641/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (127491/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 19, 22, 23, 24, 25, 32, 40, 42, 43, 52, 54, 56, 57, 58, 59, 60, 64, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [29, 15, 41, 18, 13, 22, 8], ⟨167, true, (236939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [29, 17, 40, 18, 39, 10, 34], ⟨567, true, (53431/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [29, 33, 16, 13, 3, 27], ⟨137, false, (259317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [30, 34, 17, 14, 43, 39, 7], ⟨378, true, (160523/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [30, 16, 18, 42, 11, 41, 24], ⟨347, true, (252451/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [31, 17, 19, 43, 24, 37, 7], ⟨478, true, (183109/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 5, 27, 41, 7, 12], ⟨236, true, (152659/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 6, 28, 42, 27, 2], ⟨346, true, (100209/500000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (100209/500000)⟩, ⟨236, true, (152659/1000000)⟩, ⟨478, true, (183109/1000000)⟩, ⟨347, true, (252451/1000000)⟩, ⟨378, true, (160523/1000000)⟩, ⟨137, false, (259317/500000)⟩, ⟨567, true, (53431/500000)⟩, ⟨167, true, (236939/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [5, 7, 29, 43, 12, 4], ⟨368, true, (12889/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [6, 8, 30, 44, 33, 14], ⟨156, false, (146951/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [33, 40, 20, 4, 30, 14, 13], ⟨137, true, (54381/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [34, 41, 21, 5, 3, 2, 45], ⟨367, true, (109967/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 10, 24, 49, 32, 4], ⟨347, true, (260933/1000000)⟩⟩, ⟨.polynomial 82, [6, 52, 5], ⟨234, true, (446077/1000000)⟩⟩, ⟨.polynomial 1, [1, 3, 45], ⟨134, true, (788981/1000000)⟩⟩, ⟨.polynomial 1, [40, 4, 46], ⟨347, false, (344899/1000000)⟩⟩]
def state27 : List Endpoint := [⟨347, false, (344899/1000000)⟩, ⟨134, true, (788981/1000000)⟩, ⟨234, true, (446077/1000000)⟩, ⟨347, true, (260933/1000000)⟩, ⟨367, true, (109967/1000000)⟩, ⟨137, true, (54381/125000)⟩, ⟨156, false, (146951/250000)⟩, ⟨368, true, (12889/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨347, false, (344899/1000000)⟩, ⟨134, true, (788981/1000000)⟩, ⟨234, true, (446077/1000000)⟩, ⟨367, true, (109967/1000000)⟩, ⟨156, false, (146951/250000)⟩, ⟨137, false, (259317/500000)⟩, ⟨567, true, (53431/500000)⟩, ⟨167, true, (236939/1000000)⟩, ⟨456, true, (145441/1000000)⟩, ⟨123, true, (13169/31250)⟩, ⟨357, true, (11793/62500)⟩, ⟨157, true, (36289/250000)⟩, ⟨134, false, (43647334013/50000000000)⟩, ⟨124, false, (34938170131/40000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 4, 6, 13, 14, 15, 16, 17, 25, 28, 41, 43, 47, 49, 51, 54] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 94, [16, 3, 7], ⟨137, true, (219953/500000)⟩⟩, ⟨.polynomial 94, [6, 17, 4], ⟨167, false, (315667/1000000)⟩⟩, ⟨.polynomial 85, [13, 8, 9], ⟨156, true, (488957/1000000)⟩⟩, ⟨.polynomial 95, [19, 9, 6, 0, 1], ⟨356, true, (100909/500000)⟩⟩, ⟨.polynomial 90, [14, 18, 3, 19, 4], ⟨157, true, (21187/125000)⟩⟩, ⟨.polynomial 96, [6, 11, 19, 1, 4, 13, 9], ⟨347, true, (71053/250000)⟩⟩, ⟨.polynomial 92, [8, 1, 7, 23, 15, 21, 19], ⟨357, true, (215437/1000000)⟩⟩, ⟨.polynomial 97, [1, 6, 21], ⟨134, true, (408559/500000)⟩⟩]
def state28 : List Endpoint := [⟨134, true, (408559/500000)⟩, ⟨357, true, (215437/1000000)⟩, ⟨347, true, (71053/250000)⟩, ⟨157, true, (21187/125000)⟩, ⟨356, true, (100909/500000)⟩, ⟨156, true, (488957/1000000)⟩, ⟨167, false, (315667/1000000)⟩, ⟨137, true, (219953/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 93, [1, 7, 3], ⟨135, true, (824839/1000000)⟩⟩, ⟨.polynomial 98, [1], ⟨145, false, (91441/500000)⟩⟩, ⟨.polynomial 99, [1], ⟨345, false, (175161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [23, 25, 10, 5, 0, 1], ⟨457, false, (899/10000)⟩⟩]
def state29 : List Endpoint := [⟨457, false, (899/10000)⟩, ⟨345, false, (175161/1000000)⟩, ⟨145, false, (91441/500000)⟩, ⟨135, true, (824839/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS hQRS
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  exact false_of_endpoints (index := areaIndex (4,5,7))
    (l := 27) (u := 0) (low := (93/1000)) (high := (899/10000))
    hstate29 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmppmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmppmpmmm
