module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage84Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage85Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 85 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage85Areas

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
local notation "facts" => Context28.facts

theorem previous84 (hg : AllHold (SFact.Holds W) Context28.given) :
    AllHold (SFact.Holds W) Context28.given := by
  have hn : Context28.given.all (Context28.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound490 S ht (previous84 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(1439/12500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound28 S ht (previous84 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(79487/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound610 S ht (previous84 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(131191/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound619 S ht (previous84 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound50 S ht (previous84 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(12341/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound489 S ht (previous84 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound496 S ht (previous84 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound497 S ht (previous84 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(111741/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound514 S ht (previous84 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(182877/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound624 S ht (previous84 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(163403/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound625 S ht (previous84 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(70403/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound622 S ht (previous84 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(25827/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound629 S ht (previous84 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound244 S ht (previous84 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,8),true,(161507/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound594 S ht (previous84 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(68507/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound580 S ht (previous84 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(55603/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound600 S ht (previous84 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,7),true,(23801/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound585 S ht (previous84 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(98831/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound577 S ht (previous84 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(129167/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound583 S ht (previous84 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound212 S ht (previous84 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),false,(222343/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound225 S ht (previous84 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hbox : Box.Holds Stage85Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(95691/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage84Areas.bound555 S ht (previous84 hg)

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(95691/1000000)⟩,
    ⟨areaIndex (5,6,9),false,(222343/500000)⟩,
    ⟨areaIndex (4,6,9),true,(61123/500000)⟩,
    ⟨areaIndex (4,6,8),true,(129167/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(98831/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(23801/250000)⟩,
    ⟨areaIndex (1,8,9),true,(55603/500000)⟩,
    ⟨areaIndex (1,6,8),true,(68507/500000)⟩,
    ⟨areaIndex (1,5,8),true,(161507/500000)⟩,
    ⟨areaIndex (1,4,9),true,(154123/500000)⟩,
    ⟨areaIndex (1,3,9),true,(25827/200000)⟩,
    ⟨areaIndex (1,3,6),true,(70403/500000)⟩,
    ⟨areaIndex (1,3,5),true,(163403/500000)⟩,
    ⟨areaIndex (1,3,4),true,(182877/500000)⟩,
    ⟨areaIndex (1,2,9),true,(111741/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(30941/100000)⟩,
    ⟨areaIndex (0,5,8),true,(30941/100000)⟩,
    ⟨areaIndex (0,5,6),true,(12341/100000)⟩,
    ⟨areaIndex (0,4,9),true,(154123/500000)⟩,
    ⟨areaIndex (0,3,9),true,(131191/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(79487/250000)⟩,
    ⟨areaIndex (0,2,9),true,(1439/12500)⟩,
    ⟨areaIndex (0,2,5),true,(30941/100000)⟩]

def clauses : List Clause := []

def bounds : List Endpoint := seeds

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage85Coordinates.final_holds S ht hg
  have hs := Context28.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed22 S ht hg hbox hs,
      seed21 S ht hg hbox hs,
      seed20 S ht hg hbox hs,
      seed19 S ht hg hbox hs,
      seed18 S ht hg hbox hs,
      seed17 S ht hg hbox hs,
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
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,2,5),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,2,9),true,(1439/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound30 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,3,4),true,(79487/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound40 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,3,9),true,(131191/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound50 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,5,6),true,(12341/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound56 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,5,8),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound58 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (0,5,9),true,(30941/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,2,9),true,(111741/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,4),true,(182877/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound88 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,5),true,(163403/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound90 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,6),true,(70403/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound96 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,3,9),true,(25827/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound106 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,4,9),true,(154123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound112 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,5,8),true,(161507/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound118 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,6,8),true,(68507/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound126 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (1,8,9),true,(55603/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound158 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (2,6,7),true,(23801/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound192 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (3,6,9),true,(98831/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound210 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (4,6,8),true,(129167/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound212 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (4,6,9),true,(61123/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound225 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (5,6,9),false,(222343/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound236 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) :
    (⟨areaIndex (6,8,9),true,(95691/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage85Areas
