module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage101Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage102Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 102 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage102Areas

open Cover SignTrace IntervalCertificate LowerUpperPairSide.AreaReplay LowerUpperPairSide.FastAreaReplay
open LowerUpperPairSide (physical cloud pointAt)
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index Relation SignedPoly)
open OneCorner.Pentagon (triangleCost quadCost σ)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X
local notation "facts" => Context33.facts

theorem previous101 (hg : AllHold (SFact.Holds W) Context33.given) :
    AllHold (SFact.Holds W) Context33.given := by
  have hn : Context33.given.all (Context33.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound488 S ht (previous101 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound532 S ht (previous101 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound36 S ht (previous101 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound566 S ht (previous101 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(1023/8000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound481 S ht (previous101 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(308673/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound567 S ht (previous101 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound568 S ht (previous101 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,3),true,(61477/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound468 S ht (previous101 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound538 S ht (previous101 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound539 S ht (previous101 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(311431/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound581 S ht (previous101 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(1551/5000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound570 S ht (previous101 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(314189/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound571 S ht (previous101 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(3163/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound582 S ht (previous101 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given)
    (hbox : Box.Holds Stage102Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(100929/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage101Areas.bound576 S ht (previous101 hg)

def seeds : List Endpoint := [⟨areaIndex (2,3,9),true,(100929/1000000)⟩,
    ⟨areaIndex (2,3,8),true,(3163/31250)⟩,
    ⟨areaIndex (1,4,7),true,(314189/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(1551/5000)⟩,
    ⟨areaIndex (1,3,8),true,(311431/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(61277/200000)⟩,
    ⟨areaIndex (1,2,8),true,(61277/200000)⟩,
    ⟨areaIndex (1,2,3),true,(61477/500000)⟩,
    ⟨areaIndex (0,7,9),true,(43633/125000)⟩,
    ⟨areaIndex (0,7,8),true,(308673/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(1023/8000)⟩,
    ⟨areaIndex (0,4,7),true,(43633/125000)⟩,
    ⟨areaIndex (0,3,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,9),true,(2511/8000)⟩,
    ⟨areaIndex (0,2,5),true,(2511/8000)⟩]

def clauses : List Clause := []

def bounds : List Endpoint := seeds

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage102Coordinates.final_holds S ht hg
  have hs := Context33.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed14 S ht hg hbox hs,
      seed13 S ht hg hbox hs,
      seed12 S ht hg hbox hs,
      seed11 S ht hg hbox hs,
      seed10 S ht hg hbox hs,
      seed9 S ht hg hbox hs,
      seed8 S ht hg hbox hs,
      seed7 S ht hg hbox hs,
      seed6 S ht hg hbox hs,
      seed5 S ht hg hbox hs,
      seed4 S ht hg hbox hs,
      seed3 S ht hg hbox hs,
      seed2 S ht hg hbox hs,
      seed1 S ht hg hbox hs,
      seed0 S ht hg hbox hs,
      List.forall_mem_nil _⟩
  have hc : ∀ c ∈ clauses, c.Holds (areaVars W) := by
    exact List.forall_mem_nil _

  exact h0

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,2,5),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,2,9),true,(2511/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound36 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,3,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,4,7),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,5,6),true,(1023/8000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound66 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,7,8),true,(308673/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound68 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (0,7,9),true,(43633/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound72 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,2,3),true,(61477/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound82 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,2,8),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,2,9),true,(61277/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,3,8),true,(311431/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound96 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,3,9),true,(1551/5000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (1,4,7),true,(314189/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound136 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (2,3,8),true,(3163/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound138 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context33.given) :
    (⟨areaIndex (2,3,9),true,(100929/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage102Areas
