module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage69Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage70Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 70 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage70Areas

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
local notation "facts" => Context23.facts

theorem previous69 (hg : AllHold (SFact.Holds W) Context23.given) :
    AllHold (SFact.Holds W) Context23.given := by
  have hn : Context23.given.all (Context23.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound435 S ht (previous69 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound437 S ht (previous69 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(155707/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound483 S ht (previous69 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound48 S ht (previous69 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound431 S ht (previous69 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound440 S ht (previous69 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound441 S ht (previous69 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound68 S ht (previous69 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(78201/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound491 S ht (previous69 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(7593/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound380 S ht (previous69 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(6873/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound492 S ht (previous69 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(6873/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound494 S ht (previous69 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound241 S ht (previous69 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(25649/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound480 S ht (previous69 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(25649/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound481 S ht (previous69 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound208 S ht (previous69 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(5931/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound210 S ht (previous69 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hbox : Box.Holds Stage70Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage69Areas.bound232 S ht (previous69 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,9),true,(5931/62500)⟩,
    ⟨areaIndex (4,6,8),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,7),true,(25649/200000)⟩,
    ⟨areaIndex (3,4,6),true,(25649/200000)⟩,
    ⟨areaIndex (1,4,8),true,(154123/500000)⟩,
    ⟨areaIndex (1,4,7),true,(6873/20000)⟩,
    ⟨areaIndex (1,3,4),true,(6873/20000)⟩,
    ⟨areaIndex (1,2,4),true,(7593/25000)⟩,
    ⟨areaIndex (0,8,9),true,(78201/250000)⟩,
    ⟨areaIndex (0,7,9),true,(154123/500000)⟩,
    ⟨areaIndex (0,5,8),true,(154123/500000)⟩,
    ⟨areaIndex (0,5,7),true,(154123/500000)⟩,
    ⟨areaIndex (0,5,6),true,(61123/500000)⟩,
    ⟨areaIndex (0,4,8),true,(154123/500000)⟩,
    ⟨areaIndex (0,3,9),true,(155707/500000)⟩,
    ⟨areaIndex (0,3,5),true,(154123/500000)⟩,
    ⟨areaIndex (0,2,5),true,(154123/500000)⟩]

def clauses : List Clause := []

def bounds : List Endpoint := seeds

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage70Coordinates.final_holds S ht hg
  have hs := Context23.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed17 S ht hg hbox hs,
      seed16 S ht hg hbox hs,
      seed15 S ht hg hbox hs,
      seed14 S ht hg hbox hs,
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
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,2,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound32 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,5),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound40 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,3,9),true,(155707/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,6),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound54 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,7),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound56 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,5,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound68 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,7,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound70 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (0,8,9),true,(78201/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound74 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,2,4),true,(7593/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,3,4),true,(6873/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,4,7),true,(6873/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound104 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (1,4,8),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound170 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (3,4,6),true,(25649/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,7),true,(25649/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound208 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,8),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound210 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (4,6,9),true,(5931/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound232 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) :
    (⟨areaIndex (6,7,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage70Areas
