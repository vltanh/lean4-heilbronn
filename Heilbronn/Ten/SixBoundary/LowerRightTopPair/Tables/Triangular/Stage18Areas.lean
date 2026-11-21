module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage17Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage18Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 18 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage18Areas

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
local notation "facts" => Context8.facts

theorem previous17 (hg : AllHold (SFact.Holds W) Context8.given) :
    AllHold (SFact.Holds W) Context8.given := by
  have hn : Context8.given.all (Context8.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),false,(93247079/200000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,4) true false [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4])] (93247079/200000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),true,(144053/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound14 S ht (previous17 hg)

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,9),false,(596790823151/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,9) true false [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12])] (596790823151/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (34948624513/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(93397/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound420 S ht (previous17 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,9),true,(41827/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound421 S ht (previous17 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,4),true,(73503/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound476 S ht (previous17 hg)

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),true,(18761/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound458 S ht (previous17 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,8) true false [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10])] (2547412821/3906250000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,9),true,(165229/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound459 S ht (previous17 hg)

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,6),true,(51439/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound465 S ht (previous17 hg)

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(162617/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound477 S ht (previous17 hg)

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),true,(185873/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound462 S ht (previous17 hg)

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,9),true,(329021/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound428 S ht (previous17 hg)

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound76 S ht (previous17 hg)

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),true,(53163/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound84 S ht (previous17 hg)

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound86 S ht (previous17 hg)

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(6109/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound94 S ht (previous17 hg)

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),true,(1744/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound96 S ht (previous17 hg)

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,5),true,(156651/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound429 S ht (previous17 hg)

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(73837/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound102 S ht (previous17 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (23584897877/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound110 S ht (previous17 hg)

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(51053/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound120 S ht (previous17 hg)

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(46559/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound122 S ht (previous17 hg)

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,9),true,(106403/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound124 S ht (previous17 hg)

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound128 S ht (previous17 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(8961/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound146 S ht (previous17 hg)

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(6297/62500)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound148 S ht (previous17 hg)

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(733/3125)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage17Areas.bound199 S ht (previous17 hg)

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given)
    (hbox : Box.Holds Stage18Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,5,9),true,(93/1000)⟩,
    ⟨areaIndex (4,5,8),true,(93/1000)⟩,
    ⟨areaIndex (3,8,9),false,(733/3125)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(6297/62500)⟩,
    ⟨areaIndex (2,4,8),true,(8961/31250)⟩,
    ⟨areaIndex (2,4,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,4),true,(168867/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(106403/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(46559/500000)⟩,
    ⟨areaIndex (1,6,9),true,(51053/500000)⟩,
    ⟨areaIndex (1,5,7),true,(6027/20000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(23584897877/31250000000)⟩,
    ⟨areaIndex (1,4,7),true,(73837/500000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,5),true,(156651/500000)⟩,
    ⟨areaIndex (1,3,9),true,(1744/15625)⟩,
    ⟨areaIndex (1,3,8),true,(6109/62500)⟩,
    ⟨areaIndex (1,3,4),true,(168867/1000000)⟩,
    ⟨areaIndex (1,2,9),true,(53163/500000)⟩,
    ⟨areaIndex (1,2,8),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(6027/20000)⟩,
    ⟨areaIndex (0,8,9),true,(93/1000)⟩,
    ⟨areaIndex (0,7,9),true,(329021/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(185873/500000)⟩,
    ⟨areaIndex (0,6,9),true,(93/1000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,6),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),true,(162617/500000)⟩,
    ⟨areaIndex (0,4,6),true,(51439/500000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,9),true,(165229/500000)⟩,
    ⟨areaIndex (0,3,8),false,(2547412821/3906250000)⟩,
    ⟨areaIndex (0,3,8),true,(18761/50000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,4),true,(73503/200000)⟩,
    ⟨areaIndex (0,2,9),true,(41827/125000)⟩,
    ⟨areaIndex (0,2,8),true,(93397/250000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(34948624513/50000000000)⟩,
    ⟨areaIndex (0,1,9),false,(596790823151/1000000000000)⟩,
    ⟨areaIndex (0,1,9),true,(144053/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),false,(93247079/200000000)⟩]

def relation0 : Relation := .affine (0,2,6,8)
def clause0 : Clause := [(relation0.index facts false).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel)

def relation1 : Relation := .affine (0,2,6,9)
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .affine (0,3,6,8)
def clause2 : Clause := [(relation2.index facts false).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel)

def relation3 : Relation := .affine (0,3,6,9)
def clause3 : Clause := [(relation3.index facts false).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,6,7,8)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (0,6,7,9)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .affine (1,4,5,6)
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨9,0,3,4,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def relation8 : Relation := .plucker ⟨4,1,3,5,8⟩
def clause8 : Clause := [(relation8.index facts false).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 :=
  UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel)

def relation9 : Relation := .plucker ⟨4,1,5,7,8⟩
def clause9 : Clause := [(relation9.index facts true).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 :=
  UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel)

def relation10 : Relation := .affine (0,3,4,6)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,4,8,9)
def clause11 : Clause := [(relation11.index facts false).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel)

def relation12 : Relation := .affine (4,6,8,9)
def clause12 : Clause := [(relation12.index facts true).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel)

def relation13 : Relation := .plucker ⟨0,3,4,6,8⟩
def clause13 : Clause := [(relation13.index facts false).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel)

def relation14 : Relation := .affine (0,4,6,7)
def clause14 : Clause := [(relation14.index facts true).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6,
    clause7,
    clause8,
    clause9,
    clause10,
    clause11,
    clause12,
    clause13,
    clause14]

def steps0 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[51,
    21,
    37,
    50,
    45,
    27,
    11],⟨areaIndex (2,6,8),true,(5863/31250)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[52,
    22,
    38,
    51,
    45,
    27,
    11],⟨areaIndex (2,6,9),true,(14863/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[53,
    23,
    39,
    52,
    43,
    26,
    10],⟨areaIndex (3,6,8),true,(189247/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[54,
    24,
    40,
    53,
    42,
    26,
    10],⟨areaIndex (3,6,9),true,(144473/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[55,
    25,
    41,
    54,
    35,
    19,
    7],⟨areaIndex (6,7,8),true,(185773/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[56,
    26,
    42,
    55,
    35,
    19,
    7],⟨areaIndex (6,7,9),true,(35759/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[54,
    22,
    38,
    56,
    44,
    28,
    10],⟨areaIndex (4,5,6),true,(12733/100000)⟩⟩,
    .regular ⟨.polynomial 0,[53,
    40,
    6],⟨areaIndex (0,2,8),true,(23351/62500)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,8),true,(23351/62500)⟩,
    ⟨areaIndex (4,5,6),true,(12733/100000)⟩,
    ⟨areaIndex (6,7,9),true,(35759/250000)⟩,
    ⟨areaIndex (6,7,8),true,(185773/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(144473/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(189247/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(14863/100000)⟩,
    ⟨areaIndex (2,6,8),true,(5863/31250)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 1,[54,
    40,
    6],⟨areaIndex (0,2,9),true,(33463/100000)⟩⟩,
    .regular ⟨.polynomial 2,[51,
    42,
    6],⟨areaIndex (0,3,8),true,(375247/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[52,
    42,
    6],⟨areaIndex (0,3,9),true,(330473/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[45,
    44,
    6],⟨areaIndex (0,7,8),true,(371773/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[46,
    44,
    6],⟨areaIndex (0,7,9),true,(82259/250000)⟩⟩,
    .regular ⟨.polynomial 6,[31,
    34,
    6],⟨areaIndex (1,4,5),true,(31333/100000)⟩⟩,
    .regular ⟨.polynomial 7,[3,
    15,
    43,
    21,
    20],⟨areaIndex (0,4,9),true,(167901/1000000)⟩⟩,
    .regular ⟨.polynomial 8,[40,
    20,
    1,
    23,
    34],⟨areaIndex (3,4,5),true,(68319/500000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (3,4,5),true,(68319/500000)⟩,
    ⟨areaIndex (0,4,9),true,(167901/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(31333/100000)⟩,
    ⟨areaIndex (0,7,9),true,(82259/250000)⟩,
    ⟨areaIndex (0,7,8),true,(371773/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(330473/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(375247/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(33463/100000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.polynomial 9,[2,
    19,
    36,
    21,
    35],⟨areaIndex (4,5,7),true,(134027/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[68,
    38,
    54,
    67,
    9,
    44,
    28],⟨areaIndex (2,6,8),true,(93811/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[69,
    39,
    55,
    68,
    9,
    44,
    28],⟨areaIndex (2,6,9),true,(148633/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[70,
    40,
    56,
    69,
    9,
    43,
    27],⟨areaIndex (3,6,8),true,(47313/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[71,
    41,
    57,
    70,
    9,
    43,
    27],⟨areaIndex (3,6,9),true,(36119/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[72,
    42,
    58,
    71,
    9,
    36,
    24],⟨areaIndex (6,7,8),true,(185779/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[73,
    43,
    59,
    72,
    9,
    36,
    24],⟨areaIndex (6,7,9),true,(143039/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[71,
    39,
    55,
    73,
    61,
    9,
    27],⟨areaIndex (4,5,6),true,(63667/500000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (4,5,6),true,(63667/500000)⟩,
    ⟨areaIndex (6,7,9),true,(143039/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(185779/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(36119/250000)⟩,
    ⟨areaIndex (3,6,8),true,(47313/250000)⟩,
    ⟨areaIndex (2,6,9),true,(148633/1000000)⟩,
    ⟨areaIndex (2,6,8),true,(93811/500000)⟩,
    ⟨areaIndex (4,5,7),true,(134027/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[71,
    33,
    59,
    70,
    67,
    37,
    8],⟨areaIndex (3,4,6),true,(42911/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,7,true⟩,[72,
    34,
    60,
    71,
    61,
    37,
    8],⟨areaIndex (4,6,7),true,(64679/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,4,9,true⟩,[73,
    35,
    61,
    72,
    11,
    36,
    30],⟨areaIndex (4,6,9),true,(103997/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[73,
    60,
    9],⟨areaIndex (0,2,8),true,(186811/500000)⟩⟩,
    .regular ⟨.polynomial 1,[74,
    60,
    9],⟨areaIndex (0,2,9),true,(334633/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[66,
    71,
    4],⟨areaIndex (0,3,4),true,(183761/500000)⟩⟩,
    .regular ⟨.polynomial 2,[72,
    63,
    10],⟨areaIndex (0,3,8),true,(93813/250000)⟩⟩,
    .regular ⟨.polynomial 3,[73,
    63,
    10],⟨areaIndex (0,3,9),true,(82619/250000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,3,9),true,(82619/250000)⟩,
    ⟨areaIndex (0,3,8),true,(93813/250000)⟩,
    ⟨areaIndex (0,3,4),true,(183761/500000)⟩,
    ⟨areaIndex (0,2,9),true,(334633/1000000)⟩,
    ⟨areaIndex (0,2,8),true,(186811/500000)⟩,
    ⟨areaIndex (4,6,9),true,(103997/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(64679/500000)⟩,
    ⟨areaIndex (3,4,6),true,(42911/250000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 11,[61,
    17,
    33],⟨areaIndex (0,4,8),true,(353901/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[67,
    66,
    11],⟨areaIndex (0,7,8),true,(371779/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[68,
    66,
    11],⟨areaIndex (0,7,9),true,(329039/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[53,
    56,
    11],⟨areaIndex (1,4,5),true,(156667/500000)⟩⟩,
    .regular ⟨.polynomial 12,[37,
    9,
    36],⟨areaIndex (4,6,8),true,(289997/1000000)⟩⟩,
    .regular ⟨.polynomial 13,[7,
    70,
    79,
    4,
    77],⟨areaIndex (0,4,6),true,(643/6250)⟩⟩,
    .regular ⟨.polynomial 7,[6,
    39,
    67,
    45,
    44],⟨areaIndex (0,4,9),true,(83951/500000)⟩⟩,
    .regular ⟨.polynomial 8,[64,
    44,
    3,
    47,
    58],⟨areaIndex (3,4,5),true,(427/3125)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (3,4,5),true,(427/3125)⟩,
    ⟨areaIndex (0,4,9),true,(83951/500000)⟩,
    ⟨areaIndex (0,4,6),true,(643/6250)⟩,
    ⟨areaIndex (4,6,8),true,(289997/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(156667/500000)⟩,
    ⟨areaIndex (0,7,9),true,(329039/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(371779/1000000)⟩,
    ⟨areaIndex (0,4,8),true,(353901/1000000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.barycentric ⟨(0,1,4),6,2,8,false⟩,[91,
    61,
    2,
    90,
    12,
    67,
    51],⟨areaIndex (2,6,8),true,(187623/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,2,9,false⟩,[92,
    62,
    3,
    91,
    12,
    67,
    51],⟨areaIndex (2,6,9),true,(74317/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,8,false⟩,[93,
    63,
    4,
    92,
    11,
    66,
    50],⟨areaIndex (3,6,8),true,(189253/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,3,9,false⟩,[94,
    64,
    5,
    93,
    11,
    66,
    50],⟨areaIndex (3,6,9),true,(144477/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,8,false⟩,[95,
    65,
    6,
    94,
    10,
    59,
    47],⟨areaIndex (6,7,8),true,(9289/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,4),6,7,9,false⟩,[96,
    66,
    7,
    95,
    10,
    59,
    47],⟨areaIndex (6,7,9),true,(447/3125)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,9),6,4,5,false⟩,[94,
    62,
    78,
    96,
    84,
    10,
    50],⟨areaIndex (4,5,6),true,(25467/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[94,
    56,
    82,
    93,
    17,
    60,
    7],⟨areaIndex (3,4,6),true,(171647/1000000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,4,6),true,(171647/1000000)⟩,
    ⟨areaIndex (4,5,6),true,(25467/200000)⟩,
    ⟨areaIndex (6,7,9),true,(447/3125)⟩,
    ⟨areaIndex (6,7,8),true,(9289/50000)⟩,
    ⟨areaIndex (3,6,9),true,(144477/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(189253/1000000)⟩,
    ⟨areaIndex (2,6,9),true,(74317/500000)⟩,
    ⟨areaIndex (2,6,8),true,(187623/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.polynomial 0,[94,
    81,
    7],⟨areaIndex (0,2,8),true,(373623/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[95,
    81,
    7],⟨areaIndex (0,2,9),true,(167317/500000)⟩⟩,
    .regular ⟨.polynomial 10,[12,
    92,
    2],⟨areaIndex (0,3,4),true,(367527/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[93,
    84,
    8],⟨areaIndex (0,3,8),true,(375253/1000000)⟩⟩,
    .regular ⟨.polynomial 3,[94,
    84,
    8],⟨areaIndex (0,3,9),true,(330477/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[82,
    14,
    54],⟨areaIndex (0,4,8),true,(176951/500000)⟩⟩,
    .regular ⟨.polynomial 4,[88,
    87,
    9],⟨areaIndex (0,7,8),true,(18589/50000)⟩⟩,
    .regular ⟨.polynomial 5,[89,
    87,
    9],⟨areaIndex (0,7,9),true,(4113/12500)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,7,9),true,(4113/12500)⟩,
    ⟨areaIndex (0,7,8),true,(18589/50000)⟩,
    ⟨areaIndex (0,4,8),true,(176951/500000)⟩,
    ⟨areaIndex (0,3,9),true,(330477/1000000)⟩,
    ⟨areaIndex (0,3,8),true,(375253/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(367527/1000000)⟩,
    ⟨areaIndex (0,2,9),true,(167317/500000)⟩,
    ⟨areaIndex (0,2,8),true,(373623/1000000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.polynomial 6,[74,
    77,
    9],⟨areaIndex (1,4,5),true,(62667/200000)⟩⟩,
    .regular ⟨.polynomial 13,[6,
    90,
    99,
    3,
    97],⟨areaIndex (0,4,6),true,(102881/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[5,
    59,
    87,
    65,
    64],⟨areaIndex (0,4,9),true,(167903/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[1,
    101,
    11],⟨areaIndex (0,3,4),true,(45941/125000)⟩⟩,
    .regular ⟨.polynomial 14,[2,
    94,
    34],⟨areaIndex (0,4,7),true,(325239/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[90,
    2,
    62],⟨areaIndex (0,4,8),true,(353903/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,4,false⟩,[109,
    71,
    97,
    108,
    2,
    75,
    22],⟨areaIndex (3,4,6),true,(2682/15625)⟩⟩,
    .regular ⟨.polynomial 10,[5,
    105,
    0],⟨areaIndex (0,3,4),true,(367529/1000000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (0,3,4),true,(367529/1000000)⟩,
    ⟨areaIndex (3,4,6),true,(2682/15625)⟩,
    ⟨areaIndex (0,4,8),true,(353903/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(325239/1000000)⟩,
    ⟨areaIndex (0,3,4),true,(45941/125000)⟩,
    ⟨areaIndex (0,4,9),true,(167903/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(102881/1000000)⟩,
    ⟨areaIndex (1,4,5),true,(62667/200000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def bounds : List Endpoint := state7

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage18Coordinates.final_holds S ht hg
  have hs := Context8.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed51 S ht hg hbox hs,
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
    simp only [clauses,List.forall_mem_cons]
    exact ⟨clause0_holds S hs,
      clause1_holds S hs,
      clause2_holds S hs,
      clause3_holds S hs,
      clause4_holds S hs,
      clause5_holds S hs,
      clause6_holds S hs,
      clause7_holds S hs,
      clause8_holds S hs,
      clause9_holds S hs,
      clause10_holds S hs,
      clause11_holds S hs,
      clause12_holds S hs,
      clause13_holds S hs,
      clause14_holds S hs,
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  have h7 := replayFast_sound hs S.domain.area_vars hc h6 checked6
  have h8 := replayFast_sound hs S.domain.area_vars hc h7 checked7
  exact h8

theorem bound14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,1,9),true,(144053/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,5),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,2,9),true,(53163/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,8),true,(6109/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,3,9),true,(1744/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound102 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,7),true,(73837/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound110 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,5,7),true,(6027/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound120 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,6,9),true,(51053/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound122 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,8),true,(46559/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound124 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,7,9),true,(106403/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound128 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,3,4),true,(168867/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound146 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,8),true,(8961/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound148 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (2,4,9),true,(6297/62500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound318 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (4,6,8),true,(289997/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound350 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,8),true,(373623/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound351 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,2,9),true,(167317/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound353 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,8),true,(375253/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound354 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,9),true,(330477/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound357 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,8),true,(18589/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound358 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,7,9),true,(4113/12500)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound359 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (1,4,5),true,(62667/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound362 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,6),true,(102881/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound372 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,7),true,(325239/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound373 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,4,8),true,(353903/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound375 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context8.given) :
    (⟨areaIndex (0,3,4),true,(367529/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage18Areas
