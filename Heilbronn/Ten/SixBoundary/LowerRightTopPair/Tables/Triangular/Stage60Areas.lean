module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage59Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage60Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 60 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage60Areas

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
local notation "facts" => Context19.facts

theorem previous59 (hg : AllHold (SFact.Holds W) Context19.given) :
    AllHold (SFact.Holds W) Context19.given := by
  have hn : Context19.given.all (Context19.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound30 S ht (previous59 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound46 S ht (previous59 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(323403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound276 S ht (previous59 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound72 S ht (previous59 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound75 S ht (previous59 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(51363/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound80 S ht (previous59 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound277 S ht (previous59 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound104 S ht (previous59 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(51363/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound116 S ht (previous59 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),false,(820897/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound231 S ht (previous59 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound160 S ht (previous59 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound196 S ht (previous59 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(137403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound273 S ht (previous59 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(9547/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound265 S ht (previous59 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hbox : Box.Holds Stage60Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage59Areas.bound207 S ht (previous59 hg)

def seeds : List Endpoint := [⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,6,9),true,(9547/100000)⟩,
    ⟨areaIndex (4,6,8),true,(137403/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(120273/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(120273/1000000)⟩,
    ⟨areaIndex (2,6,8),false,(820897/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(51363/500000)⟩,
    ⟨areaIndex (1,5,7),true,(301201/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(301201/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(51363/500000)⟩,
    ⟨areaIndex (1,2,6),false,(541239/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(301201/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(323403/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(306273/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(306273/1000000)⟩]

def clauses : List Clause := []

def bounds : List Endpoint := seeds

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage60Coordinates.final_holds S ht hg
  have hs := Context19.facts_hold S ht hg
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

theorem bound30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (0,3,4),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (0,4,7),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (0,4,8),true,(323403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (1,2,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (1,2,6),false,(541239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (1,2,9),true,(51363/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (1,3,5),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound104 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (1,5,7),true,(301201/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound116 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (1,7,9),true,(51363/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound151 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (2,6,8),false,(820897/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound160 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (3,4,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound196 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (4,6,7),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound198 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (4,6,8),true,(137403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound200 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (4,6,9),true,(9547/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound207 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage60Areas
