module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage37Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage38Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 38 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage38Areas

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
local notation "facts" => Context13.facts

theorem previous37 (hg : AllHold (SFact.Holds W) Context13.given) :
    AllHold (SFact.Holds W) Context13.given := by
  have hn : Context13.given.all (Context13.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,3),true,(21081/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound325 S ht (previous37 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound20 S ht (previous37 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound32 S ht (previous37 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(13321/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound38 S ht (previous37 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(12419/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound435 S ht (previous37 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound52 S ht (previous37 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(28293/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound431 S ht (previous37 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(20603/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound421 S ht (previous37 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(153897/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound437 S ht (previous37 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound74 S ht (previous37 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound76 S ht (previous37 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound78 S ht (previous37 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound425 S ht (previous37 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound433 S ht (previous37 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound85 S ht (previous37 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound260 S ht (previous37 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound428 S ht (previous37 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound102 S ht (previous37 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(2878/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound294 S ht (previous37 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound107 S ht (previous37 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound110 S ht (previous37 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound116 S ht (previous37 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound438 S ht (previous37 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound434 S ht (previous37 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(56691/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound254 S ht (previous37 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(276133/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound416 S ht (previous37 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound126 S ht (previous37 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(2439/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound287 S ht (previous37 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound267 S ht (previous37 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound147 S ht (previous37 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(20657/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound432 S ht (previous37 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound270 S ht (previous37 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(689/6250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound255 S ht (previous37 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound237 S ht (previous37 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),false,(289197/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound305 S ht (previous37 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound206 S ht (previous37 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),true,(290661/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound347 S ht (previous37 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound211 S ht (previous37 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound217 S ht (previous37 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound276 S ht (previous37 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(47789/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound369 S ht (previous37 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(6461/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound395 S ht (previous37 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given)
    (hbox : Box.Holds Stage38Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage37Areas.bound277 S ht (previous37 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,8),false,(2423/4000)⟩,
    ⟨areaIndex (5,7,9),true,(6461/62500)⟩,
    ⟨areaIndex (5,6,9),true,(47789/500000)⟩,
    ⟨areaIndex (5,6,8),false,(351923/500000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,6,9),false,(458581/1000000)⟩,
    ⟨areaIndex (4,6,8),true,(290661/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(124231/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(289197/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(9109/20000)⟩,
    ⟨areaIndex (3,4,7),true,(689/6250)⟩,
    ⟨areaIndex (3,4,6),false,(556937/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(20657/200000)⟩,
    ⟨areaIndex (2,4,9),false,(311079/500000)⟩,
    ⟨areaIndex (2,4,6),false,(98149/200000)⟩,
    ⟨areaIndex (2,3,6),true,(2439/25000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(276133/500000)⟩,
    ⟨areaIndex (1,8,9),true,(56691/500000)⟩,
    ⟨areaIndex (1,7,9),true,(75491/500000)⟩,
    ⟨areaIndex (1,7,8),true,(119497/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(23999/200000)⟩,
    ⟨areaIndex (1,5,7),true,(61199/200000)⟩,
    ⟨areaIndex (1,4,9),false,(677023/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(2878/15625)⟩,
    ⟨areaIndex (1,4,7),true,(168613/500000)⟩,
    ⟨areaIndex (1,3,8),true,(125493/1000000)⟩,
    ⟨areaIndex (1,3,4),true,(10617/31250)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(141847/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(28641/250000)⟩,
    ⟨areaIndex (1,2,6),true,(58057/500000)⟩,
    ⟨areaIndex (1,2,5),true,(151057/500000)⟩,
    ⟨areaIndex (1,2,4),true,(151057/500000)⟩,
    ⟨areaIndex (0,7,9),true,(153897/500000)⟩,
    ⟨areaIndex (0,7,8),true,(20603/62500)⟩,
    ⟨areaIndex (0,5,9),true,(28293/200000)⟩,
    ⟨areaIndex (0,5,6),true,(120273/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(12419/40000)⟩,
    ⟨areaIndex (0,3,8),true,(13321/40000)⟩,
    ⟨areaIndex (0,3,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(306273/1000000)⟩,
    ⟨areaIndex (0,2,3),true,(21081/200000)⟩]

def clauses : List Clause := []

def bounds : List Endpoint := seeds

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage38Coordinates.final_holds S ht hg
  have hs := Context13.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed42 S ht hg hbox hs,
      seed41 S ht hg hbox hs,
      seed40 S ht hg hbox hs,
      seed39 S ht hg hbox hs,
      seed38 S ht hg hbox hs,
      seed37 S ht hg hbox hs,
      seed36 S ht hg hbox hs,
      seed35 S ht hg hbox hs,
      seed34 S ht hg hbox hs,
      seed33 S ht hg hbox hs,
      seed32 S ht hg hbox hs,
      seed31 S ht hg hbox hs,
      seed30 S ht hg hbox hs,
      seed29 S ht hg hbox hs,
      seed28 S ht hg hbox hs,
      seed27 S ht hg hbox hs,
      seed26 S ht hg hbox hs,
      seed25 S ht hg hbox hs,
      seed24 S ht hg hbox hs,
      seed23 S ht hg hbox hs,
      seed22 S ht hg hbox hs,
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

theorem bound16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,2,3),true,(21081/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,2,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,3,5),true,(306273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,3,8),true,(13321/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,3,9),true,(12419/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,5,6),true,(120273/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,5,9),true,(28293/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,7,8),true,(20603/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (0,7,9),true,(153897/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound106 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,4,9),true,(2878/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound107 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound116 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound120 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,8,9),true,(56691/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound125 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (1,8,9),false,(276133/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound126 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound130 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (2,3,6),true,(2439/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound141 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound147 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound154 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (2,5,9),true,(20657/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound171 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound172 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (3,4,7),true,(689/6250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound205 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (4,5,9),false,(289197/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound208 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (4,6,8),true,(290661/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound221 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound222 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (5,6,9),true,(47789/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (5,7,9),true,(6461/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context13.given) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage38Areas
