module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage0Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage104Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage124Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage125Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage126Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage127Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage12Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage21Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage30Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage35Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage36Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage41Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage47Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage59Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage68Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage72Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage76Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage83Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage92Weighted
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage98Coordinates

/-! Exhaustive BRTT determinant splits for the convex top hull. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Branches

open Cover SignTrace
open LowerUpperPairSide (pointAt)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)
open OneCorner.Pentagon (triangleCost σ)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X

theorem node72 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,9) true]) : False := by
  exact Stage72Coordinates.excluded S ht (by
      have hh : (Context24.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node73 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,9) false]) : False := by
  exact Stage76Weighted.excluded S ht (by
      have hh : (Context25.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node68 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) true]) : False := by
  exact Stage68Coordinates.excluded S ht (by
      have hh : (Context22.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node69 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) false hc,hg⟩
    exact node73 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,9) false]).all (([Bracket.fact (1,6,9) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) true hc,hg⟩
    exact node72 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,9) true]).all (([Bracket.fact (1,6,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node83 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false,
    Bracket.fact (1,4,6) true]) : False := by
  exact Stage83Coordinates.excluded S ht (by
      have hh : (Context27.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node84 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false,
    Bracket.fact (1,4,6) false]) : False := by
  exact Stage92Weighted.excluded S ht (by
      have hh : (Context28.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,9) true]) : False := by
  exact Stage30Coordinates.excluded S ht (by
      have hh : (Context10.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node31 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,9) false]) : False := by
  exact Stage35Coordinates.excluded S ht (by
      have hh : (Context11.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node47 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (1,4,6) true]) : False := by
  exact Stage47Coordinates.excluded S ht (by
      have hh : (Context18.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node48 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (1,4,6) false]) : False := by
  exact Stage59Weighted.excluded S ht (by
      have hh : (Context19.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node62 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node69 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node68 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node77 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node84 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node83 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node101 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]) : False := by
  exact Stage104Coordinates.excluded S ht (by
      have hh : (Context33.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node105 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]) : False := by
  exact Stage124Coordinates.excluded S ht (by
      have hh : (Context34.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]) : False := by
  exact Stage21Coordinates.excluded S ht (by
      have hh : (Context8.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) false hc,hg⟩
    exact node31 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,9) false]).all (([Bracket.fact (1,6,9) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,9) true hc,hg⟩
    exact node24 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,9) true]).all (([Bracket.fact (1,6,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node44 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node48 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node47 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node60 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 6) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,9) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) false hc,hg⟩
    exact node77 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) false]).all (([Bracket.fact (0,6,9) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hc,hg⟩
    exact node62 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false,
    Bracket.fact (0,6,9) true]).all (([Bracket.fact (0,6,9) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node98 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]) : False := by
  exact Stage98Coordinates.excluded S ht (by
      have hh : (Context31.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node99 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hc,hg⟩
    exact node105 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).all (([Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hc,hg⟩
    exact node101 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).all (([Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]) : False := by
  exact Stage12Coordinates.excluded S ht (by
      have hh : (Context6.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hc,hg⟩
    exact node22 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) false]).all (([Bracket.fact (1,6,8) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hc,hg⟩
    exact node15 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,8) true]).all (([Bracket.fact (1,6,8) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node41 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) true]) : False := by
  exact Stage41Coordinates.excluded S ht (by
      have hh : (Context15.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node42 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 6) (c := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,8) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hc,hg⟩
    exact node60 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) false]).all (([Bracket.fact (0,6,8) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,8) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hc,hg⟩
    exact node44 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,6,8) true]).all (([Bracket.fact (0,6,8) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node96 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node99 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node98 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node125 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) false]) : False := by
  exact Stage125Coordinates.excluded S ht (by
      have hh : (Context35.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) false hc,hg⟩
    exact node13 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) false]).all (([Bracket.fact (1,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,4,6) true hc,hg⟩
    exact node12 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true,
    Bracket.fact (1,4,6) true]).all (([Bracket.fact (1,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]) : False := by
  exact Stage36Coordinates.excluded S ht (by
      have hh : (Context12.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node39 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 4) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hc,hg⟩
    exact node42 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) false]).all (([Bracket.fact (0,4,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hc,hg⟩
    exact node41 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,4,6) true]).all (([Bracket.fact (0,4,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node93 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 3) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) false hc,hg⟩
    exact node125 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) false]).all (([Bracket.fact (1,3,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) true hc,hg⟩
    exact node96 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false,
    Bracket.fact (1,3,6) true]).all (([Bracket.fact (1,3,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true]) : False := by
  have hn := S.domain.nonzero (a := 1) (b := 3) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) false hc,hg⟩
    exact node36 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) false]).all (([Bracket.fact (1,3,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (1,3,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,3,6) true hc,hg⟩
    exact node10 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (1,3,6) true]).all (([Bracket.fact (1,3,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node37 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 3) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,3,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hc,hg⟩
    exact node93 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) false]).all (([Bracket.fact (0,3,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,3,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hc,hg⟩
    exact node39 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false,
    Bracket.fact (0,3,6) true]).all (([Bracket.fact (0,3,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]) : False := by
  have hn := S.domain.nonzero (a := 0) (b := 6) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,7) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,7) false hc,hg⟩
    exact node37 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) false]).all (([Bracket.fact (0,6,7) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,6,7) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,7) true hc,hg⟩
    exact node7 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,6,7) true]).all (([Bracket.fact (0,6,7) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node126 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) false]) : False := by
  exact Stage126Coordinates.excluded S ht (by
      have hh : (Context36.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem node3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true]) : False := by
  have hn := S.domain.nonzero (a := 5) (b := 1) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,1,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,1,6) false hc,hg⟩
    exact node126 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) false]).all (([Bracket.fact (5,1,6) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (5,1,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,1,6) true hc,hg⟩
    exact node5 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (5,1,6) true]).all (([Bracket.fact (5,1,6) true,
    Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem node127 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) false]) : False := by
  exact Stage127Coordinates.excluded S ht (by
      have hh : (Context37.given).all (([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) false]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))

theorem force0_0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) []) : SFact.Holds W (Bracket.fact (1,6,7) false) := by
  apply Bracket.fact_intro
  by_cases hgood : OrientHolds false (Bracket.eval W (1,6,7))
  · exact hgood
  have hneg := hgood
  change ¬ (sarea (W 1) (W 6) (W 7) < 0) at hneg
  have hn : sarea (W 1) (W 6) (W 7) ≠ 0 := S.domain.nonzero
    (a := 1) (b := 6) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbad : OrientHolds true (Bracket.eval W (1,6,7)) := lt_of_le_of_ne (le_of_not_gt hneg) hn.symm
  have hg' : AllHold (SFact.Holds W) Context0.given :=
    (by
      have hh : (Context0.given).all (([]).contains) = true := by decide +kernel
      exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  have hs := Context0.facts_hold S ht hg'
  let facts := (Bracket.fact (1,6,7) true)::Context0.facts
  have hsigns : AllHold (SFact.Holds W) facts :=
    List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,7) true hbad,hs⟩
  have hc := S.domain.triangle_checked hsigns (t := (1,2,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  have hu := Stage0Areas.bound69 S ht hg'
  rw [signed_areaVars_index (1,2,7) true hsigns (by decide) (by decide +kernel)] at hc
  simp [Endpoint.Holds] at hu
  norm_num [triangleCost,σ] at hc hu
  exfalso
  linarith only [hc,hu]

theorem node0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) []) : False := by
  have forced0 := force0_0 S ht hg
  have hforce0 : AllHold (SFact.Holds W) [Bracket.fact (1,6,7) false] :=
    List.forall_mem_cons.mpr ⟨forced0,hg⟩
  have hn := S.domain.nonzero (a := 0) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hc | hc
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) false,
    Bracket.fact (1,6,7) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,2,6) false hc,hforce0⟩
    exact node127 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) false]).all (([Bracket.fact (0,2,6) false,
    Bracket.fact (1,6,7) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))
  · have hs : AllHold (SFact.Holds W) [Bracket.fact (0,2,6) true,
    Bracket.fact (1,6,7) false] :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,2,6) true hc,hforce0⟩
    exact node3 S ht (by
      have hh : ([Bracket.fact (1,6,7) false,
    Bracket.fact (0,2,6) true]).all (([Bracket.fact (0,2,6) true,
    Bracket.fact (1,6,7) false]).contains) = true := by decide +kernel
      exact fun f hf => hs f (List.contains_iff_mem.mp (List.all_eq_true.mp hh f hf)))


theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3))) : False :=
  node0 S ht (List.forall_mem_nil _)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Branches
