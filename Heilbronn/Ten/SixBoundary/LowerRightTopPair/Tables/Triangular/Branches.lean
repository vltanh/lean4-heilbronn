module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage105Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage108Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage113Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage114Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage115Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage122Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage141Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage144Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage155Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage156Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage157Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage161Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage162Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage163Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage164Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage27Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage36Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage39Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage54Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage57Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage58Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage61Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage62Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage68Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage73Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage81Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage82Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage88Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage89Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage8Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage98Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage99Areas

/-! Exhaustive BRTT determinant splits for the triangular top hull. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Branches

open Cover SignTrace
open LowerUpperPairSide (pointAt)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)
open OneCorner.Pentagon (triangleCost σ)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X

theorem node141 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (5,8,9) true]) : False := by
  exact Stage141Coordinates.excluded S ht (by
      have hh : (Context52.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (5,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node142 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (5,8,9) false]) : False := by
  exact Stage144Weighted.excluded S ht (by
      have hh : (Context53.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (5,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false,
    Bracket.fact (1,6,9) true]) : False := by
  exact Stage54Weighted.excluded S ht (by
      have hh : (Context16.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false,
    Bracket.fact (1,6,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false,
    Bracket.fact (1,6,9) false]) : False := by
  exact Stage57Weighted.excluded S ht (by
      have hh : (Context17.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false,
    Bracket.fact (1,6,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node138 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true]) : False := by
  have hn := S.domain.nonzero (a := 5) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) false hc,hg⟩
    exact node142 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (5,8,9) false]).all (([Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) true hc,hg⟩
    exact node141 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (5,8,9) true]).all (([Bracket.fact (5,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node145 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) false]) : False := by
  exact Stage155Weighted.excluded S ht (by
      have hh : (Context54.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) true]) : False := by
  exact Stage39Coordinates.excluded S ht (by
      have hh : (Context14.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) false hc,hg⟩
    exact node55 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false,
    Bracket.fact (1,6,9) false]).all (([Bracket.fact (1,6,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) true hc,hg⟩
    exact node43 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false,
    Bracket.fact (1,6,9) true]).all (([Bracket.fact (1,6,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (2,8,9) true]) : False := by
  exact Stage81Weighted.excluded S ht (by
      have hh : (Context27.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (2,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (2,8,9) false]) : False := by
  exact Stage82Coordinates.excluded S ht (by
      have hh : (Context28.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (2,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,8,9) true]) : False := by
  exact Stage88Weighted.excluded S ht (by
      have hh : (Context30.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,8,9) false]) : False := by
  exact Stage89Coordinates.excluded S ht (by
      have hh : (Context31.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node134 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,8,9) false hc,hg⟩
    exact node145 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) false]).all (([Bracket.fact (0,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,8,9) true hc,hg⟩
    exact node138 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (0,8,9) true]).all (([Bracket.fact (0,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node156 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) false]) : False := by
  exact Stage156Coordinates.excluded S ht (by
      have hh : (Context55.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem force33_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]) : SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (5,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 5) (W 8) (W 9) < 0) at hneg
  have hn : sarea (W 5) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 5) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (5,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context11.given :=
    (by
      have hh : (Context11.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context11.facts_hold S ht hg'
  let facts := (Bracket.fact (5,8,9) true)::Context11.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (4,5,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  have hu := Stage33Areas.bound205 S ht hg'
  rw [signed_areaVars_index (4,5,8) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]) : False := by
  have forced0 := force33_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  exact Stage36Coordinates.excluded S ht (by
      have hh : (Context12.given).all (([Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hforce0 f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]) : False := by
  have hn := S.domain.nonzero (a := 5) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) false hc,hg⟩
    exact node40 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) false]).all (([Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) true hc,hg⟩
    exact node39 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (5,8,9) true]).all (([Bracket.fact (5,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem force73_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true]) : SFact.Holds W (Bracket.fact (7,8,9) true) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds true (Bracket.eval W (7,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (0 < sarea (W 7) (W 8) (W 9)) at hneg
  have hn : sarea (W 7) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 7) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds false (Bracket.eval W (7,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn
  have hg' : AllHold (SFact.Holds W) Context25.given :=
    (by
      have hh : (Context25.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context25.facts_hold S ht hg'
  let facts := (Bracket.fact (7,8,9) false)::Context25.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (3,7,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  have hu := Stage73Areas.bound193 S ht hg'
  rw [signed_areaVars_index (3,7,8) false hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true]) : False := by
  have forced0 := force73_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  have hn := S.domain.nonzero (a := 2) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (2,8,9) false,
    Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,8,9) false hc,hforce0⟩
    exact node82 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (2,8,9) false]).all (([Bracket.fact (2,8,9) false,
    Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (2,8,9) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,8,9) true hc,hforce0⟩
    exact node77 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (2,8,9) true]).all (([Bracket.fact (2,8,9) true,
    Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 2) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (2,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,8,9) false hc,hg⟩
    exact node89 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,8,9) false]).all (([Bracket.fact (2,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (2,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,8,9) true hc,hg⟩
    exact node86 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (2,8,9) true]).all (([Bracket.fact (2,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node131 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,9) false hc,hg⟩
    exact node156 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) false]).all (([Bracket.fact (1,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,9) true hc,hg⟩
    exact node134 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true,
    Bracket.fact (1,8,9) true]).all (([Bracket.fact (1,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node157 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) false]) : False := by
  exact Stage157Coordinates.excluded S ht (by
      have hh : (Context56.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem force16_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) true]) : SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (5,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 5) (W 8) (W 9) < 0) at hneg
  have hn : sarea (W 5) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 5) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (5,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context8.given :=
    (by
      have hh : (Context8.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context8.facts_hold S ht hg'
  let facts := (Bracket.fact (5,8,9) true)::Context8.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (4,5,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  have hu := Stage24Areas.bound205 S ht hg'
  rw [signed_areaVars_index (4,5,8) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) true]) : False := by
  have forced0 := force16_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) true] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  exact Stage27Coordinates.excluded S ht (by
      have hh : (Context9.given).all (([Bracket.fact (5,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hforce0 f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hc,hg⟩
    exact node37 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).all (([Bracket.fact (1,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hc,hg⟩
    exact node33 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).all (([Bracket.fact (1,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) true]) : False := by
  exact Stage68Weighted.excluded S ht (by
      have hh : (Context23.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node83 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node73 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem force103_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]) : SFact.Holds W (Bracket.fact (1,8,9) true) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds true (Bracket.eval W (1,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (0 < sarea (W 1) (W 8) (W 9)) at hneg
  have hn : sarea (W 1) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 1) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds false (Bracket.eval W (1,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn
  have hg' : AllHold (SFact.Holds W) Context38.given :=
    (by
      have hh : (Context38.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context38.facts_hold S ht hg'
  let facts := (Bracket.fact (1,8,9) false)::Context38.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,9) false hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (1,3,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  have hu := Stage105Areas.bound93 S ht hg'
  rw [signed_areaVars_index (1,3,8) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node103 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]) : False := by
  have forced0 := force103_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (1,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  exact Stage108Weighted.excluded S ht (by
      have hh : (Context39.given).all (([Bracket.fact (1,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hforce0 f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node109 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]) : False := by
  exact Stage113Weighted.excluded S ht (by
      have hh : (Context40.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node126 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) false hc,hg⟩
    exact node157 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) false]).all (([Bracket.fact (1,6,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) true hc,hg⟩
    exact node131 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,9) true]).all (([Bracket.fact (1,6,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node158 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]) : False := by
  exact Stage161Weighted.excluded S ht (by
      have hh : (Context57.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node28 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node16 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) false]) : False := by
  exact Stage58Coordinates.excluded S ht (by
      have hh : (Context18.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem force61_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true]) : SFact.Holds W (Bracket.fact (1,4,6) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (1,4,6))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 1) (W 4) (W 6) < 0) at hneg
  have hn : sarea (W 1) (W 4) (W 6) ≠ 0 := S.domain.nonzero
    (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (1,4,6)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context20.given :=
    (by
      have hh : (Context20.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context20.facts_hold S ht hg'
  let facts := (Bracket.fact (1,4,6) true)::Context20.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (0,1,4)) (sg := true)
    (ps := [6]) (by decide +kernel)
  have hu := Stage61Areas.bound5 S ht hg'
  rw [signed_areaVars_index (0,1,4) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem force61_1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true]) : SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (5,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 5) (W 8) (W 9) < 0) at hneg
  have hn : sarea (W 5) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 5) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (5,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context20.given :=
    (by
      have hh : (Context20.given).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context20.facts_hold S ht hg'
  let facts := (Bracket.fact (5,8,9) true)::Context20.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (4,5,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  have hu := Stage61Areas.bound199 S ht hg'
  rw [signed_areaVars_index (4,5,8) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true]) : False := by
  have forced0 := force61_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  have forced1 := force61_1 S ht hforce0
  have hforce1 : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true] :=
    List.forall_mem_cons.mpr ⟨forced1,hforce0⟩
  exact Stage62Coordinates.excluded S ht (by
      have hh : (Context21.given).all (([Bracket.fact (5,8,9) false,
    Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hforce1 f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,9) false hc,hg⟩
    exact node69 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) false]).all (([Bracket.fact (1,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,9) true hc,hg⟩
    exact node65 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false,
    Bracket.fact (1,8,9) true]).all (([Bracket.fact (1,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem force98_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]) : SFact.Holds W (Bracket.fact (7,8,9) true) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds true (Bracket.eval W (7,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (0 < sarea (W 7) (W 8) (W 9)) at hneg
  have hn : sarea (W 7) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 7) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds false (Bracket.eval W (7,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn
  have hg' : AllHold (SFact.Holds W) Context35.given :=
    (by
      have hh : (Context35.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context35.facts_hold S ht hg'
  let facts := (Bracket.fact (7,8,9) false)::Context35.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (3,7,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  have hu := Stage98Areas.bound189 S ht hg'
  rw [signed_areaVars_index (3,7,8) false hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem force98_1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]) : SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (5,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 5) (W 8) (W 9) < 0) at hneg
  have hn : sarea (W 5) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 5) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (5,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context35.given :=
    (by
      have hh : (Context35.given).all (([Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context35.facts_hold S ht hg'
  let facts := (Bracket.fact (5,8,9) true)::Context35.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (4,5,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  have hu := Stage98Areas.bound199 S ht hg'
  rw [signed_areaVars_index (4,5,8) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node98 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]) : False := by
  have forced0 := force98_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  have forced1 := force98_1 S ht hforce0
  have hforce1 : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) false,
    Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true] :=
    List.forall_mem_cons.mpr ⟨forced1,hforce0⟩
  exact Stage99Areas.excluded S ht (by
      have hh : (Context36.given).all (([Bracket.fact (5,8,9) false,
    Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hforce1 f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node100 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hc,hg⟩
    exact node109 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).all (([Bracket.fact (1,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hc,hg⟩
    exact node103 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).all (([Bracket.fact (1,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem force121_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]) : SFact.Holds W (Bracket.fact (7,8,9) true) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds true (Bracket.eval W (7,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (0 < sarea (W 7) (W 8) (W 9)) at hneg
  have hn : sarea (W 7) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 7) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds false (Bracket.eval W (7,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn
  have hg' : AllHold (SFact.Holds W) Context45.given :=
    (by
      have hh : (Context45.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context45.facts_hold S ht hg'
  let facts := (Bracket.fact (7,8,9) false)::Context45.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (3,7,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  have hu := Stage121Areas.bound189 S ht hg'
  rw [signed_areaVars_index (3,7,8) false hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node121 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]) : False := by
  have forced0 := force121_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  exact Stage122Areas.excluded S ht (by
      have hh : (Context46.given).all (([Bracket.fact (7,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hforce0 f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node123 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hc,hg⟩
    exact node158 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).all (([Bracket.fact (1,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hc,hg⟩
    exact node126 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).all (([Bracket.fact (1,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,8,9) false hc,hg⟩
    exact node58 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) false]).all (([Bracket.fact (0,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,8,9) true hc,hg⟩
    exact node13 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (0,8,9) true]).all (([Bracket.fact (0,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,8,9) false hc,hg⟩
    exact node63 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) false]).all (([Bracket.fact (0,8,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,8,9) true hc,hg⟩
    exact node61 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,8,9) true]).all (([Bracket.fact (0,8,9) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node100 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node98 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem force114_0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]) : SFact.Holds W (Bracket.fact (1,6,7) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (1,6,7))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 1) (W 6) (W 7) < 0) at hneg
  have hn : sarea (W 1) (W 6) (W 7) ≠ 0 := S.domain.nonzero
    (a := 1) (b := 6) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (1,6,7)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context41.given :=
    (by
      have hh : (Context41.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context41.facts_hold S ht hg'
  let facts := (Bracket.fact (1,6,7) true)::Context41.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,7) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (1,2,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  have hu := Stage114Areas.bound79 S ht hg'
  rw [signed_areaVars_index (1,2,7) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem force114_1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]) : SFact.Holds W (Bracket.fact (7,8,9) true) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds true (Bracket.eval W (7,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (0 < sarea (W 7) (W 8) (W 9)) at hneg
  have hn : sarea (W 7) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 7) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds false (Bracket.eval W (7,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn
  have hg' : AllHold (SFact.Holds W) Context41.given :=
    (by
      have hh : (Context41.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context41.facts_hold S ht hg'
  let facts := (Bracket.fact (7,8,9) false)::Context41.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (3,7,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  have hu := Stage114Areas.bound187 S ht hg'
  rw [signed_areaVars_index (3,7,8) false hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem force114_2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (7,8,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]) : SFact.Holds W (Bracket.fact (5,8,9) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (5,8,9))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 5) (W 8) (W 9) < 0) at hneg
  have hn : sarea (W 5) (W 8) (W 9) ≠ 0 := S.domain.nonzero
    (a := 5) (b := 8) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (5,8,9)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context41.given :=
    (by
      have hh : (Context41.given).all (([Bracket.fact (7,8,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context41.facts_hold S ht hg'
  let facts := (Bracket.fact (5,8,9) true)::Context41.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,8,9) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (4,5,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  have hu := Stage114Areas.bound197 S ht hg'
  rw [signed_areaVars_index (4,5,8) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node114 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]) : False := by
  have forced0 := force114_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  have forced1 := force114_1 S ht hforce0
  have hforce1 : AllHold (SFact.Holds W) [Bracket.fact (7,8,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false] :=
    List.forall_mem_cons.mpr ⟨forced1,hforce0⟩
  have forced2 := force114_2 S ht hforce1
  have hforce2 : AllHold (SFact.Holds W) [Bracket.fact (5,8,9) false,
    Bracket.fact (7,8,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false] :=
    List.forall_mem_cons.mpr ⟨forced2,hforce1⟩
  exact Stage115Coordinates.excluded S ht (by
      have hh : (Context42.given).all (([Bracket.fact (5,8,9) false,
    Bracket.fact (7,8,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hforce2 f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node119 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node123 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node121 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node162 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) false]) : False := by
  exact Stage162Coordinates.excluded S ht (by
      have hh : (Context58.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) true]) : False := by
  exact Stage8Areas.excluded S ht (by
      have hh : (Context4.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hc,hg⟩
    exact node59 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]).all (([Bracket.fact (0,6,8) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hc,hg⟩
    exact node11 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]).all (([Bracket.fact (0,6,8) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 3) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) false hc,hg⟩
    exact node114 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]).all (([Bracket.fact (1,3,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) true hc,hg⟩
    exact node96 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]).all (([Bracket.fact (1,3,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node116 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 3) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) false hc,hg⟩
    exact node162 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) false]).all (([Bracket.fact (1,3,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) true hc,hg⟩
    exact node119 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false,
    Bracket.fact (1,3,6) true]).all (([Bracket.fact (1,3,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hc,hg⟩
    exact node9 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]).all (([Bracket.fact (0,4,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hc,hg⟩
    exact node8 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) true]).all (([Bracket.fact (0,4,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 6) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,7) false hc,hg⟩
    exact node116 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) false]).all (([Bracket.fact (0,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,7) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,7) true hc,hg⟩
    exact node92 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false,
    Bracket.fact (0,6,7) true]).all (([Bracket.fact (0,6,7) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 3) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,3,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hc,hg⟩
    exact node90 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) false]).all (([Bracket.fact (0,3,6) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,3,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hc,hg⟩
    exact node6 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,3,6) true]).all (([Bracket.fact (0,3,6) true,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node163 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) false]) : False := by
  exact Stage163Coordinates.excluded S ht (by
      have hh : (Context59.given).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true]) : False := by
  have hn := S.domain.nonzero (a := 5) (b := 1) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,1,6) false,
    Bracket.fact (0,2,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,1,6) false hc,hg⟩
    exact node163 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) false]).all (([Bracket.fact (5,1,6) false,
    Bracket.fact (0,2,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,1,6) true,
    Bracket.fact (0,2,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,1,6) true hc,hg⟩
    exact node4 S ht (by
      have hh : ([Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]).all (([Bracket.fact (5,1,6) true,
    Bracket.fact (0,2,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node164 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) false]) : False := by
  exact Stage164Coordinates.excluded S ht (by
      have hh : (Context60.given).all (([Bracket.fact (0,2,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) []) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,2,6) false hc,hg⟩
    exact node164 S ht (by
      have hh : ([Bracket.fact (0,2,6) false]).all (([Bracket.fact (0,2,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,2,6) true hc,hg⟩
    exact node2 S ht (by
      have hh : ([Bracket.fact (0,2,6) true]).all (([Bracket.fact (0,2,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3))) : False :=
  node0 S ht (List.forall_mem_nil _)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Branches
