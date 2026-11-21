module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage40Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage41Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 41 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage41Areas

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
local notation "facts" => Context15.facts

theorem previous40 (hg : AllHold (SFact.Holds W) Context15.given) :
    AllHold (SFact.Holds W) Context15.given := by
  have hn : Context15.given.all (Context15.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(333547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound405 S ht (previous40 hg)

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(310477/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound406 S ht (previous40 hg)

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,8),true,(7581/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound580 S ht (previous40 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(2931/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound576 S ht (previous40 hg)

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(122539/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound584 S ht (previous40 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(188377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound583 S ht (previous40 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(95377/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound582 S ht (previous40 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),false,(17153/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound239 S ht (previous40 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(170029/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound573 S ht (previous40 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound74 S ht (previous40 hg)

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound76 S ht (previous40 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound78 S ht (previous40 hg)

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound82 S ht (previous40 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound84 S ht (previous40 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound85 S ht (previous40 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound86 S ht (previous40 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(13109/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound574 S ht (previous40 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound94 S ht (previous40 hg)

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound102 S ht (previous40 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),true,(2878/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound106 S ht (previous40 hg)

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound107 S ht (previous40 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound110 S ht (previous40 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),true,(241869/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound565 S ht (previous40 hg)

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,9),false,(77681/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound257 S ht (previous40 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound116 S ht (previous40 hg)

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound120 S ht (previous40 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound122 S ht (previous40 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(56691/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound124 S ht (previous40 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),false,(276133/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound125 S ht (previous40 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound126 S ht (previous40 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound561 S ht (previous40 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,9),true,(2501/25000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound543 S ht (previous40 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound141 S ht (previous40 hg)

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound147 S ht (previous40 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound552 S ht (previous40 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound540 S ht (previous40 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,9),false,(14469/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound268 S ht (previous40 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(47259/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound395 S ht (previous40 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),true,(28673/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound559 S ht (previous40 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound171 S ht (previous40 hg)

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(689/6250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound172 S ht (previous40 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound560 S ht (previous40 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,6),false,(578783/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound255 S ht (previous40 hg)

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,9),false,(397597/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound242 S ht (previous40 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(147547/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound379 S ht (previous40 hg)

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound189 S ht (previous40 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(124477/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound386 S ht (previous40 hg)

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(48839/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound433 S ht (previous40 hg)

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),false,(289197/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound205 S ht (previous40 hg)

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound206 S ht (previous40 hg)

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),true,(106369/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound536 S ht (previous40 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound211 S ht (previous40 hg)

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound217 S ht (previous40 hg)

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound554 S ht (previous40 hg)

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound221 S ht (previous40 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound541 S ht (previous40 hg)

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,8),true,(323407/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound575 S ht (previous40 hg)

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(137407/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound566 S ht (previous40 hg)

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound267 S ht (previous40 hg)

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound231 S ht (previous40 hg)

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given)
    (hbox : Box.Holds Stage41Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(1981/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage40Areas.bound532 S ht (previous40 hg)

def seeds : List Endpoint := [⟨areaIndex (6,7,9),true,(1981/15625)⟩,
    ⟨areaIndex (6,7,8),false,(2423/4000)⟩,
    ⟨areaIndex (5,8,9),false,(358807/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(137407/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(323407/1000000)⟩,
    ⟨areaIndex (5,6,9),true,(143959/1000000)⟩,
    ⟨areaIndex (5,6,8),false,(351923/500000)⟩,
    ⟨areaIndex (5,6,8),true,(329959/1000000)⟩,
    ⟨areaIndex (4,8,9),false,(67073/200000)⟩,
    ⟨areaIndex (4,6,9),false,(458581/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(106369/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(124231/1000000)⟩,
    ⟨areaIndex (4,5,9),false,(289197/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(48839/500000)⟩,
    ⟨areaIndex (3,6,9),true,(124477/1000000)⟩,
    ⟨areaIndex (3,6,8),false,(9109/20000)⟩,
    ⟨areaIndex (3,6,8),true,(147547/1000000)⟩,
    ⟨areaIndex (3,5,9),false,(397597/1000000)⟩,
    ⟨areaIndex (3,5,6),false,(578783/1000000)⟩,
    ⟨areaIndex (3,5,6),true,(5669/40000)⟩,
    ⟨areaIndex (3,4,7),true,(689/6250)⟩,
    ⟨areaIndex (3,4,6),false,(556937/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(28673/200000)⟩,
    ⟨areaIndex (2,6,9),true,(47259/500000)⟩,
    ⟨areaIndex (2,5,9),false,(14469/20000)⟩,
    ⟨areaIndex (2,5,9),true,(143959/1000000)⟩,
    ⟨areaIndex (2,5,8),true,(329959/1000000)⟩,
    ⟨areaIndex (2,4,9),false,(311079/500000)⟩,
    ⟨areaIndex (2,4,6),false,(98149/200000)⟩,
    ⟨areaIndex (2,3,9),true,(2501/25000)⟩,
    ⟨areaIndex (2,3,5),true,(5669/40000)⟩,
    ⟨areaIndex (2,3,4),true,(136809/1000000)⟩,
    ⟨areaIndex (1,8,9),false,(276133/500000)⟩,
    ⟨areaIndex (1,8,9),true,(56691/500000)⟩,
    ⟨areaIndex (1,7,9),true,(75491/500000)⟩,
    ⟨areaIndex (1,7,8),true,(119497/1000000)⟩,
    ⟨areaIndex (1,6,7),true,(23999/200000)⟩,
    ⟨areaIndex (1,5,9),false,(77681/100000)⟩,
    ⟨areaIndex (1,5,9),true,(241869/1000000)⟩,
    ⟨areaIndex (1,5,7),true,(61199/200000)⟩,
    ⟨areaIndex (1,4,9),false,(677023/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(2878/15625)⟩,
    ⟨areaIndex (1,4,7),true,(168613/500000)⟩,
    ⟨areaIndex (1,3,8),true,(125493/1000000)⟩,
    ⟨areaIndex (1,3,5),true,(13109/40000)⟩,
    ⟨areaIndex (1,3,4),true,(10617/31250)⟩,
    ⟨areaIndex (1,2,9),false,(651533/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(141847/1000000)⟩,
    ⟨areaIndex (1,2,8),true,(28641/250000)⟩,
    ⟨areaIndex (1,2,6),true,(58057/500000)⟩,
    ⟨areaIndex (1,2,5),true,(151057/500000)⟩,
    ⟨areaIndex (1,2,4),true,(151057/500000)⟩,
    ⟨areaIndex (0,7,8),true,(170029/500000)⟩,
    ⟨areaIndex (0,5,9),false,(17153/25000)⟩,
    ⟨areaIndex (0,5,9),true,(95377/500000)⟩,
    ⟨areaIndex (0,5,8),true,(188377/500000)⟩,
    ⟨areaIndex (0,5,6),true,(122539/1000000)⟩,
    ⟨areaIndex (0,4,9),true,(2931/25000)⟩,
    ⟨areaIndex (0,4,8),true,(7581/25000)⟩,
    ⟨areaIndex (0,3,9),true,(310477/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(333547/1000000)⟩]

def clauses : List Clause := []

def bounds : List Endpoint := seeds

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage41Coordinates.final_holds S ht hg
  have hs := Context15.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed60 S ht hg hbox hs,
      seed59 S ht hg hbox hs,
      seed58 S ht hg hbox hs,
      seed57 S ht hg hbox hs,
      seed56 S ht hg hbox hs,
      seed55 S ht hg hbox hs,
      seed54 S ht hg hbox hs,
      seed53 S ht hg hbox hs,
      seed52 S ht hg hbox hs,
      seed51 S ht hg hbox hs,
      seed50 S ht hg hbox hs,
      seed49 S ht hg hbox hs,
      seed48 S ht hg hbox hs,
      seed47 S ht hg hbox hs,
      seed46 S ht hg hbox hs,
      seed45 S ht hg hbox hs,
      seed44 S ht hg hbox hs,
      seed43 S ht hg hbox hs,
      seed42 S ht hg hbox hs,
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

theorem bound38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,3,8),true,(333547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,3,9),true,(310477/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,4,8),true,(7581/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,4,9),true,(2931/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,6),true,(122539/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,8),true,(188377/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,9),true,(95377/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,5,9),false,(17153/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (0,7,8),true,(170029/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,4),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,5),true,(151057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,6),true,(58057/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,8),true,(28641/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,9),true,(141847/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,2,9),false,(651533/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,3,4),true,(10617/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,3,5),true,(13109/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,3,8),true,(125493/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,4,7),true,(168613/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound106 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,4,9),true,(2878/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound107 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,4,9),false,(677023/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,5,7),true,(61199/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound114 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,5,9),true,(241869/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound115 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,5,9),false,(77681/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound116 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,6,7),true,(23999/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound120 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,7,8),true,(119497/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,7,9),true,(75491/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,8,9),true,(56691/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound125 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (1,8,9),false,(276133/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound126 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,3,4),true,(136809/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound128 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,3,5),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound136 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,3,9),true,(2501/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound141 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,4,6),false,(98149/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound147 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,4,9),false,(311079/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound152 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,5,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound154 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,5,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound155 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,5,9),false,(14469/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound160 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (2,6,9),true,(47259/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound170 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,4,6),true,(28673/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound171 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,4,6),false,(556937/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound172 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,4,7),true,(689/6250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound178 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,5,6),true,(5669/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound179 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,5,6),false,(578783/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound185 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,5,9),false,(397597/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound188 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,6,8),true,(147547/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound189 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,6,8),false,(9109/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound190 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,6,9),true,(124477/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound194 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (3,7,9),true,(48839/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound205 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,5,9),false,(289197/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound206 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,6,7),true,(124231/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound210 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,6,9),true,(106369/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound211 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,6,9),false,(458581/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (4,8,9),false,(67073/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound220 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,6,8),true,(329959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound221 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,6,8),false,(351923/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound222 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,6,9),true,(143959/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound224 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,7,8),true,(323407/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound226 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,7,9),true,(137407/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (5,8,9),false,(358807/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound231 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (6,7,8),false,(2423/4000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound232 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context15.given) :
    (⟨areaIndex (6,7,9),true,(1981/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage41Areas
