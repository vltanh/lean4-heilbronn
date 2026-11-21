module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage105Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage106Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 106 of the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage106Areas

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
local notation "facts" => Context39.facts

theorem previous105 (hg : AllHold (SFact.Holds W) Context39.given) :
    AllHold (SFact.Holds W) Context38.given := by
  have hn : Context38.given.all (Context39.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),false,(650770133/1000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,3) true false [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])] (650770133/1000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,4),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,4)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,4))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),false,(615270470903/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,7) true false [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8])] (615270470903/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),true,(153273/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound421 S ht (previous105 hg)

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,4),false,(779818795167/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,4) true false [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4])] (779818795167/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(153273/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound422 S ht (previous105 hg)

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),false,(345781245981/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,5) true false [((1),[2,5]),
    ((-1),[0,2])] (345781245981/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),true,(31/100)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound423 S ht (previous105 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,8)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,8),false,(117316737467/125000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,8) true false [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10])] (117316737467/125000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),true,(3831/31250)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound450 S ht (previous105 hg)

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,7),false,(170285425467/200000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,4,7) false false [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8])] (170285425467/200000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,5,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,5,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,7,8),false,(435503/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,7,8) true false [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10])] (435503/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(720961/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (720961/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),false,(720961/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,5) true false [((1),[2,5]),
    ((-1),[1,5])] (720961/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,8),false,(720961/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,8) true false [((1),[2,11]),
    ((-1),[1,11])] (720961/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed29 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,9),false,(645454033509/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,9) true false [((1),[2,13]),
    ((-1),[1,13])] (645454033509/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed30 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,4),true,(158001/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound442 S ht (previous105 hg)

theorem seed31 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,5),true,(156051/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound425 S ht (previous105 hg)

theorem seed32 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed33 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),true,(83523/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound426 S ht (previous105 hg)

theorem seed34 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,8),false,(68683777573/100000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,8) true false [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3])] (68683777573/100000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed35 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,9),false,(660887534457/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,3,9) true false [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3])] (660887534457/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed36 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed37 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),false,(496927/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,6) false false [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1])] (496927/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed38 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),true,(153903/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound449 S ht (previous105 hg)

theorem seed39 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,7),false,(887983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,7) false false [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1])] (887983/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed40 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed41 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,8),false,(887983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,4,8) false false [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1])] (887983/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed42 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed43 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),false,(128637/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound255 S ht (previous105 hg)

theorem seed44 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,7)) (sg := false)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed45 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,7),false,(942058870699/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,5,7) false false [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5])] (942058870699/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed46 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed47 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed48 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),false,(21069817517/50000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,6,8) true false [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7])] (21069817517/50000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed49 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed50 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,7,8),true,(160961/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound428 S ht (previous105 hg)

theorem seed51 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed52 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed53 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed54 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,6),false,(419711/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound269 S ht (previous105 hg)

theorem seed55 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed56 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed57 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed58 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed59 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,7),false,(665570934289/1000000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,7) false false [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2])] (665570934289/1000000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed60 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed61 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,8),false,(887983/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,4,8) false false [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2])] (887983/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed62 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed63 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed64 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed65 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,8),false,(64141/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound271 S ht (previous105 hg)

theorem seed66 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,6,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,6,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed67 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,7,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed68 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,8),false,(112881479737/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (2,7,8) true false [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9])] (112881479737/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed69 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,7,9),true,(94533/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound441 S ht (previous105 hg)

theorem seed70 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed71 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,6),false,(121947/200000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound272 S ht (previous105 hg)

theorem seed72 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed73 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,8),false,(257991916871/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (3,4,8) false false [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1),[]),
    ((-1),[3,10])] (257991916871/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed74 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,4,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed75 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,4,9),false,(5156/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound229 S ht (previous105 hg)

theorem seed76 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed77 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,8),true,(37023/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound411 S ht (previous105 hg)

theorem seed78 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),true,(96651/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound363 S ht (previous105 hg)

theorem seed79 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,6,9),false,(469323/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound274 S ht (previous105 hg)

theorem seed80 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed81 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed82 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed83 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,8,9),false,(5156/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound231 S ht (previous105 hg)

theorem seed84 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,6),false,(57521/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound267 S ht (previous105 hg)

theorem seed85 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,5,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,5,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,5,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed86 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,6,8),false,(358689/500000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound276 S ht (previous105 hg)

theorem seed87 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,8)) (sg := true)
    (ps := [9]) (by decide +kernel)
  rw [signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed88 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,8),false,(386719260449/500000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (4,7,8) true false [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10])] (386719260449/500000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed89 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,7,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,7,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,7,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed90 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (4,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed91 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (4,8,9),false,(5156/15625)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound230 S ht (previous105 hg)

theorem seed92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,7,9),true,(4673/50000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound382 S ht (previous105 hg)

theorem seed93 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,8),false,(147439/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound280 S ht (previous105 hg)

theorem seed94 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,7,9),true,(13241/125000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage105Areas.bound448 S ht (previous105 hg)

theorem seed95 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (6,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (6,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed96 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hbox : Box.Holds Stage106Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (7,8,9),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (7,8,9))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (7,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,8,9),true,(93/1000)⟩,
    ⟨areaIndex (6,7,9),true,(13241/125000)⟩,
    ⟨areaIndex (6,7,8),false,(147439/250000)⟩,
    ⟨areaIndex (5,7,9),true,(4673/50000)⟩,
    ⟨areaIndex (4,8,9),false,(5156/15625)⟩,
    ⟨areaIndex (4,8,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,9),true,(93/1000)⟩,
    ⟨areaIndex (4,7,8),false,(386719260449/500000000000)⟩,
    ⟨areaIndex (4,7,8),true,(279/1000)⟩,
    ⟨areaIndex (4,6,8),false,(358689/500000)⟩,
    ⟨areaIndex (4,5,7),true,(93/1000)⟩,
    ⟨areaIndex (4,5,6),false,(57521/125000)⟩,
    ⟨areaIndex (3,8,9),false,(5156/15625)⟩,
    ⟨areaIndex (3,8,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,9),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (3,6,9),false,(469323/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(96651/1000000)⟩,
    ⟨areaIndex (3,6,8),true,(37023/250000)⟩,
    ⟨areaIndex (3,5,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,9),false,(5156/15625)⟩,
    ⟨areaIndex (3,4,9),true,(93/1000)⟩,
    ⟨areaIndex (3,4,8),false,(257991916871/500000000000)⟩,
    ⟨areaIndex (3,4,7),true,(93/1000)⟩,
    ⟨areaIndex (3,4,6),false,(121947/200000)⟩,
    ⟨areaIndex (2,8,9),true,(93/1000)⟩,
    ⟨areaIndex (2,7,9),true,(94533/1000000)⟩,
    ⟨areaIndex (2,7,8),false,(112881479737/250000000000)⟩,
    ⟨areaIndex (2,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,6,9),true,(93/1000)⟩,
    ⟨areaIndex (2,6,8),false,(64141/125000)⟩,
    ⟨areaIndex (2,6,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,9),true,(93/1000)⟩,
    ⟨areaIndex (2,4,8),false,(887983/1000000)⟩,
    ⟨areaIndex (2,4,8),true,(279/1000)⟩,
    ⟨areaIndex (2,4,7),false,(665570934289/1000000000000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,5),true,(93/1000)⟩,
    ⟨areaIndex (2,3,8),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (2,3,6),false,(419711/1000000)⟩,
    ⟨areaIndex (2,3,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,5),true,(93/1000)⟩,
    ⟨areaIndex (1,8,9),true,(93/1000)⟩,
    ⟨areaIndex (1,7,8),true,(160961/500000)⟩,
    ⟨areaIndex (1,6,9),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),false,(21069817517/50000000000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,6,7),true,(93/1000)⟩,
    ⟨areaIndex (1,5,7),false,(942058870699/1000000000000)⟩,
    ⟨areaIndex (1,5,7),true,(279/1000)⟩,
    ⟨areaIndex (1,5,6),false,(128637/250000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,8),false,(887983/1000000)⟩,
    ⟨areaIndex (1,4,8),true,(279/1000)⟩,
    ⟨areaIndex (1,4,7),false,(887983/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(153903/500000)⟩,
    ⟨areaIndex (1,4,6),false,(496927/1000000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,9),false,(660887534457/1000000000000)⟩,
    ⟨areaIndex (1,3,8),false,(68683777573/100000000000)⟩,
    ⟨areaIndex (1,3,8),true,(83523/250000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,5),true,(156051/500000)⟩,
    ⟨areaIndex (1,3,4),true,(158001/500000)⟩,
    ⟨areaIndex (1,2,9),false,(645454033509/1000000000000)⟩,
    ⟨areaIndex (1,2,8),false,(720961/1000000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),false,(720961/1000000)⟩,
    ⟨areaIndex (1,2,4),false,(720961/1000000)⟩,
    ⟨areaIndex (0,7,8),false,(435503/500000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,9),true,(93/1000)⟩,
    ⟨areaIndex (0,5,8),true,(93/1000)⟩,
    ⟨areaIndex (0,4,9),true,(93/1000)⟩,
    ⟨areaIndex (0,4,7),false,(170285425467/200000000000)⟩,
    ⟨areaIndex (0,4,7),true,(3831/31250)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,3,5),true,(93/1000)⟩,
    ⟨areaIndex (0,2,8),false,(117316737467/125000000000)⟩,
    ⟨areaIndex (0,2,8),true,(279/1000)⟩,
    ⟨areaIndex (0,2,7),true,(31/100)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),false,(345781245981/500000000000)⟩,
    ⟨areaIndex (0,2,5),true,(153273/500000)⟩,
    ⟨areaIndex (0,2,4),false,(779818795167/1000000000000)⟩,
    ⟨areaIndex (0,2,4),true,(153273/500000)⟩,
    ⟨areaIndex (0,1,7),false,(615270470903/1000000000000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,4),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),false,(650770133/1000000000)⟩]

def relation0 : Relation := .fan (1,3,9) 6
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def relation1 : Relation := .fan (1,4,8) 9
def clause1 : Clause := [(relation1.index facts false).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 :=
  UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel)

def relation2 : Relation := .fan (1,7,9) 6
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .fan (4,6,8) 9
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .plucker ⟨7,0,2,4,8⟩
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def relation7 : Relation := .plucker ⟨7,1,4,5,8⟩
def clause7 : Clause := [(relation7.index facts true).getD []]
theorem clause7_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause7 :=
  UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel)

def terms8 : SignedPoly := [((1),[(1,3,9),
    (0,1,3)]),
    ((-1023/1000),[(1,3,9)]),
    ((1023/1000),[(0,3,9)])]
def clause8 : Clause := [(terms8.index facts).getD []]
theorem clause8_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause8 := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 4) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def terms9 : SignedPoly := [((1),[(2,4,8),
    (3,4,8)]),
    ((1023/1000),[(2,4,8)]),
    ((1023/1000),[(2,3,4)])]
def clause9 : Clause := [(terms9.index facts).getD []]
theorem clause9_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause9 := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 2) (c := 7) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation10 : Relation := .affine (0,2,4,6)
def clause10 : Clause := [(relation10.index facts true).getD []]
theorem clause10_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause10 :=
  UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel)

def relation11 : Relation := .affine (0,2,5,6)
def clause11 : Clause := [(relation11.index facts true).getD []]
theorem clause11_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause11 :=
  UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel)

def relation12 : Relation := .affine (0,2,6,7)
def clause12 : Clause := [(relation12.index facts false).getD []]
theorem clause12_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause12 :=
  UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel)

def relation13 : Relation := .affine (1,3,5,6)
def clause13 : Clause := [(relation13.index facts true).getD []]
theorem clause13_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause13 :=
  UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel)

def relation14 : Relation := .affine (1,3,6,9)
def clause14 : Clause := [(relation14.index facts false).getD []]
theorem clause14_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause14 :=
  UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel)

def relation15 : Relation := .affine (1,4,6,7)
def clause15 : Clause := [(relation15.index facts true).getD []]
theorem clause15_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause15 :=
  UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel)

def relation16 : Relation := .affine (1,6,7,8)
def clause16 : Clause := [(relation16.index facts true).getD []]
theorem clause16_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause16 :=
  UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel)

def relation17 : Relation := .affine (1,6,7,9)
def clause17 : Clause := [(relation17.index facts true).getD []]
theorem clause17_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause17 :=
  UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel)

def relation18 : Relation := .plucker ⟨7,0,2,3,8⟩
def clause18 : Clause := [(relation18.index facts false).getD []]
theorem clause18_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause18 :=
  UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel)

def relation19 : Relation := .plucker ⟨9,1,3,4,8⟩
def clause19 : Clause := [(relation19.index facts true).getD []]
theorem clause19_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause19 :=
  UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel)

def terms20 : SignedPoly := [((-1),[(1,4,7),
    (0,1,7)]),
    ((1023/1000),[(1,4,7)]),
    ((-1023/1000),[(0,4,7)])]
def clause20 : Clause := [(terms20.index facts).getD []]
theorem clause20_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause20 := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation21 : Relation := .plucker ⟨2,0,4,5,8⟩
def clause21 : Clause := [(relation21.index facts true).getD []]
theorem clause21_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause21 :=
  UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel)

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
    clause14,
    clause15,
    clause16,
    clause17,
    clause18,
    clause19,
    clause20,
    clause21]

def steps0 : List Step := [.regular ⟨.polynomial 0,[64,
    18,
    47],⟨areaIndex (1,3,9),true,(282651/1000000)⟩⟩,
    .regular ⟨.polynomial 1,[56,
    7,
    46],⟨areaIndex (1,4,9),false,(701983/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[52,
    4,
    49],⟨areaIndex (1,7,9),true,(36491/125000)⟩⟩,
    .regular ⟨.polynomial 3,[13,
    4,
    9],⟨areaIndex (4,6,9),false,(265689/500000)⟩⟩,
    .regular ⟨.polynomial 4,[95,
    33,
    90,
    40,
    88],⟨areaIndex (2,4,7),true,(12253/100000)⟩⟩,
    .regular ⟨.polynomial 5,[91,
    14,
    85,
    34,
    42],⟨areaIndex (0,7,8),true,(73539/500000)⟩⟩,
    .regular ⟨.polynomial 6,[72,
    12,
    62,
    28,
    29],⟨areaIndex (1,4,9),true,(53621/500000)⟩⟩,
    .regular ⟨.polynomial 7,[59,
    16,
    53,
    18,
    64],⟨areaIndex (5,7,8),true,(971/8000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (5,7,8),true,(971/8000)⟩,
    ⟨areaIndex (1,4,9),true,(53621/500000)⟩,
    ⟨areaIndex (0,7,8),true,(73539/500000)⟩,
    ⟨areaIndex (2,4,7),true,(12253/100000)⟩,
    ⟨areaIndex (4,6,9),false,(265689/500000)⟩,
    ⟨areaIndex (1,7,9),true,(36491/125000)⟩,
    ⟨areaIndex (1,4,9),false,(701983/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(282651/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [7,
    104] ⟨areaIndex (0,3,9),true,(20569/200000)⟩,
    .support 9 ⟨areaIndex (2,4,8),areaIndex (3,4,8),areaIndex (2,3,4),(1023/1000)⟩ [45,
    32] ⟨areaIndex (2,3,4),true,(138277/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[106,
    74,
    92,
    103,
    96,
    79,
    51],⟨areaIndex (2,6,7),true,(12401/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[103,
    61,
    86,
    104,
    94,
    76,
    31],⟨areaIndex (3,5,6),true,(126117/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[104,
    62,
    87,
    105,
    3,
    11,
    27],⟨areaIndex (3,6,9),true,(61577/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[105,
    63,
    88,
    106,
    91,
    6,
    20],⟨areaIndex (4,6,9),true,(5947/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[86,
    52,
    74,
    84,
    60,
    43,
    23],⟨areaIndex (6,7,8),true,(73261/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[86,
    48,
    69,
    85,
    73,
    10,
    26],⟨areaIndex (4,6,7),true,(124517/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (4,6,7),true,(124517/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(73261/500000)⟩,
    ⟨areaIndex (4,6,9),true,(5947/62500)⟩,
    ⟨areaIndex (3,6,9),true,(61577/500000)⟩,
    ⟨areaIndex (3,5,6),true,(126117/1000000)⟩,
    ⟨areaIndex (2,6,7),true,(12401/100000)⟩,
    ⟨areaIndex (2,3,4),true,(138277/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(20569/200000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[87,
    49,
    70,
    86,
    13,
    43,
    20],⟨areaIndex (6,7,9),true,(119199/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[84,
    47,
    64,
    87,
    112,
    108,
    95],⟨areaIndex (0,4,6),true,(15471/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[85,
    48,
    65,
    88,
    112,
    107,
    94],⟨areaIndex (0,5,6),true,(15471/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,2,4,true⟩,[81,
    38,
    68,
    83,
    91,
    9,
    55],⟨areaIndex (2,4,6),false,(23461/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,8),6,4,7,false⟩,[82,
    39,
    69,
    84,
    77,
    44,
    29],⟨areaIndex (4,6,7),false,(298571/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,8,4),9,1,2,true⟩,[76,
    27,
    66,
    14,
    93,
    89],⟨areaIndex (1,2,9),false,(322727/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(2,8,4),9,0,5,true⟩,[57,
    28,
    48,
    56,
    111,
    103,
    99],⟨areaIndex (0,5,9),true,(23073/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,1,6,true⟩,[46,
    29,
    37,
    45,
    87,
    82,
    71],⟨areaIndex (1,6,9),false,(376987/1000000)⟩⟩]
def state2 : List Endpoint := [⟨areaIndex (1,6,9),false,(376987/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(23073/200000)⟩,
    ⟨areaIndex (1,2,9),false,(322727/500000)⟩,
    ⟨areaIndex (4,6,7),false,(298571/500000)⟩,
    ⟨areaIndex (2,4,6),false,(23461/50000)⟩,
    ⟨areaIndex (0,5,6),true,(15471/125000)⟩,
    ⟨areaIndex (0,4,6),true,(15471/125000)⟩,
    ⟨areaIndex (6,7,9),true,(119199/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[47,
    30,
    38,
    46,
    44,
    35,
    16],⟨areaIndex (5,7,9),true,(49057/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,0,7,true⟩,[35,
    26,
    31,
    11,
    104,
    100,
    98],⟨areaIndex (0,7,9),false,(92937/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,3,false⟩,[36,
    27,
    32,
    12,
    16,
    69,
    66],⟨areaIndex (2,3,9),true,(98869/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,4,false⟩,[37,
    28,
    33,
    13,
    65,
    62],⟨areaIndex (2,4,9),false,(645693/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,6,false⟩,[38,
    29,
    34,
    14,
    8,
    59],⟨areaIndex (2,6,9),false,(88183/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[39,
    30,
    35,
    15,
    24,
    18,
    58],⟨areaIndex (2,7,9),true,(6303/62500)⟩⟩,
    .regular ⟨.barycentric ⟨(4,7,8),9,2,6,true⟩,[38,
    30,
    36,
    37,
    68,
    19,
    62],⟨areaIndex (2,6,9),true,(12091/125000)⟩⟩,
    .regular ⟨.polynomial 10,[13,
    118,
    69],⟨areaIndex (0,2,4),true,(38721/125000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (0,2,4),true,(38721/125000)⟩,
    ⟨areaIndex (2,6,9),true,(12091/125000)⟩,
    ⟨areaIndex (2,7,9),true,(6303/62500)⟩,
    ⟨areaIndex (2,6,9),false,(88183/200000)⟩,
    ⟨areaIndex (2,4,9),false,(645693/1000000)⟩,
    ⟨areaIndex (2,3,9),true,(98869/1000000)⟩,
    ⟨areaIndex (0,7,9),false,(92937/125000)⟩,
    ⟨areaIndex (5,7,9),true,(49057/500000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 11,[13,
    119,
    65],⟨areaIndex (0,2,5),true,(38721/125000)⟩⟩,
    .regular ⟨.polynomial 12,[120,
    108,
    22],⟨areaIndex (0,2,7),true,(31001/100000)⟩⟩,
    .regular ⟨.polynomial 13,[88,
    98,
    22],⟨areaIndex (1,3,5),true,(312117/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[99,
    82,
    22],⟨areaIndex (1,3,9),true,(154577/500000)⟩⟩,
    .regular ⟨.polynomial 15,[96,
    86,
    20],⟨areaIndex (1,4,7),true,(310517/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[87,
    86,
    22],⟨areaIndex (1,7,8),true,(166261/500000)⟩⟩,
    .regular ⟨.polynomial 17,[88,
    85,
    21],⟨areaIndex (1,7,9),true,(305199/1000000)⟩⟩,
    .regular ⟨.polynomial 18,[5,
    55,
    33,
    80,
    67],⟨areaIndex (0,3,7),true,(18829/200000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,3,7),true,(18829/200000)⟩,
    ⟨areaIndex (1,7,9),true,(305199/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(166261/500000)⟩,
    ⟨areaIndex (1,4,7),true,(310517/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(154577/500000)⟩,
    ⟨areaIndex (1,3,5),true,(312117/1000000)⟩,
    ⟨areaIndex (0,2,7),true,(31001/100000)⟩,
    ⟨areaIndex (0,2,5),true,(38721/125000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.regular ⟨.polynomial 4,[8,
    69,
    6,
    76,
    124],⟨areaIndex (2,4,7),true,(30713/250000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    47,
    86,
    63,
    54],⟨areaIndex (1,4,9),true,(113339/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[94,
    51,
    4,
    53,
    99],⟨areaIndex (5,7,8),true,(61243/500000)⟩⟩,
    .support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [7,
    139] ⟨areaIndex (0,3,9),true,(112489/1000000)⟩,
    .support 20 ⟨areaIndex (1,4,7),areaIndex (0,1,7),areaIndex (0,4,7),(1023/1000)⟩ [7,
    136] ⟨areaIndex (0,4,7),true,(1547/12500)⟩,
    .regular ⟨.barycentric ⟨(0,1,3),6,2,7,false⟩,[141,
    109,
    127,
    138,
    11,
    114,
    86],⟨areaIndex (2,6,7),true,(31003/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,5,false⟩,[138,
    96,
    121,
    139,
    129,
    11,
    66],⟨areaIndex (3,5,6),true,(3153/25000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[139,
    97,
    122,
    140,
    3,
    11,
    62],⟨areaIndex (3,6,9),true,(64309/500000)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (3,6,9),true,(64309/500000)⟩,
    ⟨areaIndex (3,5,6),true,(3153/25000)⟩,
    ⟨areaIndex (2,6,7),true,(31003/250000)⟩,
    ⟨areaIndex (0,4,7),true,(1547/12500)⟩,
    ⟨areaIndex (0,3,9),true,(112489/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(61243/500000)⟩,
    ⟨areaIndex (1,4,9),true,(113339/1000000)⟩,
    ⟨areaIndex (2,4,7),true,(30713/250000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[140,
    98,
    123,
    141,
    126,
    6,
    55],⟨areaIndex (4,6,9),true,(48037/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[137,
    82,
    30,
    136,
    9,
    90,
    69],⟨areaIndex (3,6,7),true,(93153/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[122,
    88,
    110,
    120,
    12,
    79,
    59],⟨areaIndex (6,7,8),true,(147889/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[122,
    84,
    105,
    121,
    14,
    10,
    62],⟨areaIndex (4,6,7),true,(124909/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[123,
    85,
    106,
    122,
    13,
    22,
    27],⟨areaIndex (6,7,9),true,(125179/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[31,
    22,
    100,
    123,
    148,
    21,
    131],⟨areaIndex (0,4,6),true,(15529/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[32,
    23,
    101,
    124,
    148,
    21,
    31],⟨areaIndex (0,5,6),true,(25491/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(2,8,4),9,0,5,true⟩,[90,
    61,
    81,
    89,
    22,
    136,
    132],⟨areaIndex (0,5,9),true,(57851/500000)⟩⟩]
def state6 : List Endpoint := [⟨areaIndex (0,5,9),true,(57851/500000)⟩,
    ⟨areaIndex (0,5,6),true,(25491/200000)⟩,
    ⟨areaIndex (0,4,6),true,(15529/125000)⟩,
    ⟨areaIndex (6,7,9),true,(125179/1000000)⟩,
    ⟨areaIndex (4,6,7),true,(124909/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(147889/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(93153/1000000)⟩,
    ⟨areaIndex (4,6,9),true,(48037/500000)⟩] ++ state5
theorem checked6 : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[79,
    62,
    70,
    78,
    76,
    67,
    13],⟨areaIndex (5,7,9),true,(49157/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[67,
    58,
    63,
    8,
    16,
    11,
    86],⟨areaIndex (2,7,9),true,(10089/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,3,7,true⟩,[68,
    59,
    64,
    9,
    82,
    8,
    74],⟨areaIndex (3,7,9),true,(93019/1000000)⟩⟩,
    .regular ⟨.polynomial 10,[5,
    146,
    97],⟨areaIndex (0,2,4),true,(38779/125000)⟩⟩,
    .regular ⟨.polynomial 11,[5,
    147,
    93],⟨areaIndex (0,2,5),true,(62691/200000)⟩⟩,
    .regular ⟨.polynomial 12,[148,
    136,
    15],⟨areaIndex (0,2,7),true,(77503/250000)⟩⟩,
    .regular ⟨.polynomial 13,[116,
    126,
    15],⟨areaIndex (1,3,5),true,(7803/25000)⟩⟩,
    .regular ⟨.polynomial 14,[127,
    110,
    15],⟨areaIndex (1,3,9),true,(157309/500000)⟩⟩]
def state7 : List Endpoint := [⟨areaIndex (1,3,9),true,(157309/500000)⟩,
    ⟨areaIndex (1,3,5),true,(7803/25000)⟩,
    ⟨areaIndex (0,2,7),true,(77503/250000)⟩,
    ⟨areaIndex (0,2,5),true,(62691/200000)⟩,
    ⟨areaIndex (0,2,4),true,(38779/125000)⟩,
    ⟨areaIndex (3,7,9),true,(93019/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(10089/100000)⟩,
    ⟨areaIndex (5,7,9),true,(49157/500000)⟩] ++ state6
theorem checked7 : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step := [.regular ⟨.polynomial 15,[124,
    114,
    12],⟨areaIndex (1,4,7),true,(310909/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[115,
    114,
    14],⟨areaIndex (1,7,8),true,(333889/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[116,
    113,
    13],⟨areaIndex (1,7,9),true,(311179/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[7,
    96,
    5,
    103,
    151],⟨areaIndex (2,4,7),true,(122899/1000000)⟩⟩,
    .regular ⟨.polynomial 5,[6,
    77,
    23,
    97,
    105],⟨areaIndex (0,7,8),true,(73623/500000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    75,
    114,
    91,
    82],⟨areaIndex (1,4,9),true,(114879/1000000)⟩⟩,
    .regular ⟨.polynomial 7,[122,
    79,
    4,
    81,
    127],⟨areaIndex (5,7,8),true,(122629/1000000)⟩⟩,
    .support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [7,
    167] ⟨areaIndex (0,3,9),true,(114477/1000000)⟩]
def state8 : List Endpoint := [⟨areaIndex (0,3,9),true,(114477/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(122629/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(114879/1000000)⟩,
    ⟨areaIndex (0,7,8),true,(73623/500000)⟩,
    ⟨areaIndex (2,4,7),true,(122899/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(311179/1000000)⟩,
    ⟨areaIndex (1,7,8),true,(333889/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(310909/1000000)⟩] ++ state7
theorem checked8 : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step := [.regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[164,
    122,
    147,
    165,
    0,
    8,
    13],⟨areaIndex (3,6,9),true,(129757/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[165,
    123,
    148,
    166,
    151,
    3,
    80],⟨areaIndex (4,6,9),true,(96307/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[146,
    112,
    134,
    144,
    8,
    103,
    83],⟨areaIndex (6,7,8),true,(74033/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[146,
    108,
    129,
    145,
    10,
    7,
    86],⟨areaIndex (4,6,7),true,(24993/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[147,
    109,
    130,
    146,
    9,
    18,
    19],⟨areaIndex (6,7,9),true,(15763/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[55,
    46,
    124,
    147,
    172,
    17,
    155],⟨areaIndex (0,4,6),true,(124299/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[56,
    47,
    125,
    148,
    172,
    17,
    22],⟨areaIndex (0,5,6),true,(25607/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(2,8,4),9,0,5,true⟩,[114,
    85,
    105,
    113,
    18,
    160,
    156],⟨areaIndex (0,5,9),true,(14511/125000)⟩⟩]
def state9 : List Endpoint := [⟨areaIndex (0,5,9),true,(14511/125000)⟩,
    ⟨areaIndex (0,5,6),true,(25607/200000)⟩,
    ⟨areaIndex (0,4,6),true,(124299/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(15763/125000)⟩,
    ⟨areaIndex (4,6,7),true,(24993/200000)⟩,
    ⟨areaIndex (6,7,8),true,(74033/500000)⟩,
    ⟨areaIndex (4,6,9),true,(96307/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(129757/1000000)⟩] ++ state8
theorem checked9 : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[103,
    86,
    94,
    102,
    100,
    91,
    9],⟨areaIndex (5,7,9),true,(4917/50000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[91,
    82,
    87,
    7,
    13,
    35,
    110],⟨areaIndex (2,7,9),true,(3153/31250)⟩⟩,
    .regular ⟨.polynomial 10,[4,
    169,
    120],⟨areaIndex (0,2,4),true,(310299/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[4,
    170,
    116],⟨areaIndex (0,2,5),true,(62807/200000)⟩⟩,
    .regular ⟨.polynomial 14,[148,
    131,
    11],⟨areaIndex (1,3,9),true,(315757/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[145,
    135,
    9],⟨areaIndex (1,4,7),true,(62193/200000)⟩⟩,
    .regular ⟨.polynomial 16,[136,
    135,
    11],⟨areaIndex (1,7,8),true,(167033/500000)⟩⟩,
    .regular ⟨.polynomial 17,[137,
    134,
    10],⟨areaIndex (1,7,9),true,(39013/125000)⟩⟩]
def state10 : List Endpoint := [⟨areaIndex (1,7,9),true,(39013/125000)⟩,
    ⟨areaIndex (1,7,8),true,(167033/500000)⟩,
    ⟨areaIndex (1,4,7),true,(62193/200000)⟩,
    ⟨areaIndex (1,3,9),true,(315757/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(62807/200000)⟩,
    ⟨areaIndex (0,2,4),true,(310299/1000000)⟩,
    ⟨areaIndex (2,7,9),true,(3153/31250)⟩,
    ⟨areaIndex (5,7,9),true,(4917/50000)⟩] ++ state9
theorem checked10 : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step := [.regular ⟨.polynomial 18,[26,
    104,
    19,
    129,
    116],⟨areaIndex (0,3,7),true,(4709/50000)⟩⟩,
    .regular ⟨.polynomial 4,[6,
    118,
    27,
    125,
    173],⟨areaIndex (2,4,7),true,(24581/200000)⟩⟩,
    .regular ⟨.polynomial 19,[5,
    96,
    135,
    112,
    103],⟨areaIndex (1,4,9),true,(72/625)⟩⟩,
    .regular ⟨.polynomial 7,[143,
    100,
    4,
    102,
    148],⟨areaIndex (5,7,8),true,(122647/1000000)⟩⟩,
    .support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [7,
    188] ⟨areaIndex (0,3,9),true,(114891/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[185,
    143,
    168,
    186,
    0,
    8,
    34],⟨areaIndex (3,6,9),true,(16249/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,4,9,true⟩,[186,
    144,
    169,
    187,
    172,
    3,
    101],⟨areaIndex (4,6,9),true,(19271/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,2,5),6,3,7,true⟩,[183,
    128,
    16,
    182,
    6,
    136,
    115],⟨areaIndex (3,6,7),true,(46579/500000)⟩⟩]
def state11 : List Endpoint := [⟨areaIndex (3,6,7),true,(46579/500000)⟩,
    ⟨areaIndex (4,6,9),true,(19271/200000)⟩,
    ⟨areaIndex (3,6,9),true,(16249/125000)⟩,
    ⟨areaIndex (0,3,9),true,(114891/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(122647/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(72/625)⟩,
    ⟨areaIndex (2,4,7),true,(24581/200000)⟩,
    ⟨areaIndex (0,3,7),true,(4709/50000)⟩] ++ state10
theorem checked11 : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[168,
    134,
    156,
    166,
    9,
    125,
    105],⟨areaIndex (6,7,8),true,(148089/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[168,
    130,
    151,
    167,
    11,
    7,
    108],⟨areaIndex (4,6,7),true,(124973/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[169,
    131,
    152,
    168,
    10,
    16,
    17],⟨areaIndex (6,7,9),true,(31561/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[77,
    68,
    146,
    169,
    194,
    16,
    177],⟨areaIndex (0,4,6),true,(124309/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[78,
    69,
    147,
    170,
    194,
    16,
    20],⟨areaIndex (0,5,6),true,(64087/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,3,9),6,5,7,false⟩,[162,
    7,
    148,
    165,
    152,
    121,
    20],⟨areaIndex (5,6,7),false,(650001/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(2,8,4),9,0,5,true⟩,[137,
    108,
    128,
    136,
    18,
    183,
    179],⟨areaIndex (0,5,9),true,(116149/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,0,6,false⟩,[126,
    109,
    117,
    125,
    185,
    3,
    177],⟨areaIndex (0,6,9),true,(98643/1000000)⟩⟩]
def state12 : List Endpoint := [⟨areaIndex (0,6,9),true,(98643/1000000)⟩,
    ⟨areaIndex (0,5,9),true,(116149/1000000)⟩,
    ⟨areaIndex (5,6,7),false,(650001/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(64087/500000)⟩,
    ⟨areaIndex (0,4,6),true,(124309/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(31561/250000)⟩,
    ⟨areaIndex (4,6,7),true,(124973/1000000)⟩,
    ⟨areaIndex (6,7,8),true,(148089/1000000)⟩] ++ state11
theorem checked12 : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step := [.regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[127,
    110,
    118,
    126,
    124,
    115,
    12],⟨areaIndex (5,7,9),true,(98343/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,2,7,false⟩,[115,
    106,
    111,
    10,
    15,
    59,
    134],⟨areaIndex (2,7,9),true,(100897/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(4,6,8),9,3,7,true⟩,[116,
    107,
    112,
    11,
    130,
    10,
    122],⟨areaIndex (3,7,9),true,(4651/50000)⟩⟩,
    .regular ⟨.polynomial 10,[7,
    194,
    145],⟨areaIndex (0,2,4),true,(310309/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[7,
    195,
    141],⟨areaIndex (0,2,5),true,(157087/500000)⟩⟩,
    .regular ⟨.polynomial 14,[173,
    156,
    15],⟨areaIndex (1,3,9),true,(39499/125000)⟩⟩,
    .regular ⟨.polynomial 15,[170,
    160,
    12],⟨areaIndex (1,4,7),true,(310973/1000000)⟩⟩,
    .regular ⟨.polynomial 16,[161,
    160,
    14],⟨areaIndex (1,7,8),true,(334089/1000000)⟩⟩]
def state13 : List Endpoint := [⟨areaIndex (1,7,8),true,(334089/1000000)⟩,
    ⟨areaIndex (1,4,7),true,(310973/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(39499/125000)⟩,
    ⟨areaIndex (0,2,5),true,(157087/500000)⟩,
    ⟨areaIndex (0,2,4),true,(310309/1000000)⟩,
    ⟨areaIndex (3,7,9),true,(4651/50000)⟩,
    ⟨areaIndex (2,7,9),true,(100897/1000000)⟩,
    ⟨areaIndex (5,7,9),true,(98343/1000000)⟩] ++ state12
theorem checked13 : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step := [.regular ⟨.polynomial 17,[162,
    159,
    13],⟨areaIndex (1,7,9),true,(78061/250000)⟩⟩,
    .regular ⟨.polynomial 4,[5,
    142,
    51,
    149,
    197],⟨areaIndex (2,4,7),true,(61453/500000)⟩⟩,
    .regular ⟨.polynomial 7,[166,
    123,
    2,
    125,
    171],⟨areaIndex (5,7,8),true,(2453/20000)⟩⟩,
    .support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [5,
    211] ⟨areaIndex (0,3,9),true,(114977/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[208,
    166,
    191,
    209,
    0,
    6,
    9],⟨areaIndex (3,6,9),true,(130041/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,7,8,false⟩,[189,
    155,
    177,
    187,
    5,
    146,
    126],⟨areaIndex (6,7,8),true,(37023/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,4,7,true⟩,[189,
    151,
    172,
    188,
    7,
    4,
    129],⟨areaIndex (4,6,7),true,(4999/40000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[190,
    152,
    173,
    189,
    6,
    13,
    14],⟨areaIndex (6,7,9),true,(15783/125000)⟩⟩]
def state14 : List Endpoint := [⟨areaIndex (6,7,9),true,(15783/125000)⟩,
    ⟨areaIndex (4,6,7),true,(4999/40000)⟩,
    ⟨areaIndex (6,7,8),true,(37023/250000)⟩,
    ⟨areaIndex (3,6,9),true,(130041/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(114977/1000000)⟩,
    ⟨areaIndex (5,7,8),true,(2453/20000)⟩,
    ⟨areaIndex (2,4,7),true,(61453/500000)⟩,
    ⟨areaIndex (1,7,9),true,(78061/250000)⟩] ++ state13
theorem checked14 : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[98,
    89,
    167,
    190,
    215,
    12,
    198],⟨areaIndex (0,4,6),true,(12431/100000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[99,
    90,
    168,
    191,
    215,
    12,
    18],⟨areaIndex (0,5,6),true,(128203/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(2,8,4),9,0,5,true⟩,[157,
    128,
    148,
    156,
    13,
    203,
    199],⟨areaIndex (0,5,9),true,(116163/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,5,7,false⟩,[146,
    129,
    137,
    145,
    143,
    134,
    8],⟨areaIndex (5,7,9),true,(12293/125000)⟩⟩,
    .regular ⟨.polynomial 10,[3,
    211,
    162],⟨areaIndex (0,2,4),true,(31031/100000)⟩⟩,
    .regular ⟨.polynomial 11,[3,
    212,
    158],⟨areaIndex (0,2,5),true,(314203/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[190,
    173,
    9],⟨areaIndex (1,3,9),true,(316041/1000000)⟩⟩,
    .regular ⟨.polynomial 15,[187,
    177,
    8],⟨areaIndex (1,4,7),true,(12439/40000)⟩⟩]
def state15 : List Endpoint := [⟨areaIndex (1,4,7),true,(12439/40000)⟩,
    ⟨areaIndex (1,3,9),true,(316041/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(314203/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(31031/100000)⟩,
    ⟨areaIndex (5,7,9),true,(12293/125000)⟩,
    ⟨areaIndex (0,5,9),true,(116163/1000000)⟩,
    ⟨areaIndex (0,5,6),true,(128203/1000000)⟩,
    ⟨areaIndex (0,4,6),true,(12431/100000)⟩] ++ state14
theorem checked15 : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step := [.regular ⟨.polynomial 16,[178,
    177,
    10],⟨areaIndex (1,7,8),true,(83523/250000)⟩⟩,
    .regular ⟨.polynomial 17,[179,
    176,
    9],⟨areaIndex (1,7,9),true,(39033/125000)⟩⟩,
    .regular ⟨.polynomial 21,[4,
    166,
    215,
    169,
    220],⟨areaIndex (2,5,8),true,(145687/1000000)⟩⟩,
    .support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [4,
    227] ⟨areaIndex (0,3,9),true,(22999/200000)⟩,
    .support 20 ⟨areaIndex (1,4,7),areaIndex (0,1,7),areaIndex (0,4,7),(1023/1000)⟩ [4,
    224] ⟨areaIndex (0,4,7),true,(123943/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[225,
    183,
    208,
    226,
    1,
    6,
    26],⟨areaIndex (3,6,9),true,(130051/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[205,
    167,
    188,
    204,
    4,
    28,
    10],⟨areaIndex (6,7,9),true,(126267/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,4,true⟩,[113,
    104,
    182,
    205,
    230,
    10,
    213],⟨areaIndex (0,4,6),true,(124311/1000000)⟩⟩]
def state16 : List Endpoint := [⟨areaIndex (0,4,6),true,(124311/1000000)⟩,
    ⟨areaIndex (6,7,9),true,(126267/1000000)⟩,
    ⟨areaIndex (3,6,9),true,(130051/1000000)⟩,
    ⟨areaIndex (0,4,7),true,(123943/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(22999/200000)⟩,
    ⟨areaIndex (2,5,8),true,(145687/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(39033/125000)⟩,
    ⟨areaIndex (1,7,8),true,(83523/250000)⟩] ++ state15
theorem checked16 : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step := [.regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[114,
    105,
    183,
    206,
    230,
    10,
    13],⟨areaIndex (0,5,6),true,(128209/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(2,8,4),9,0,5,true⟩,[172,
    143,
    163,
    171,
    11,
    218,
    214],⟨areaIndex (0,5,9),true,(58083/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(3,8,4),9,2,5,true⟩,[161,
    144,
    152,
    160,
    182,
    177,
    7],⟨areaIndex (2,5,9),true,(3203/31250)⟩⟩,
    .regular ⟨.polynomial 10,[3,
    226,
    177],⟨areaIndex (0,2,4),true,(310311/1000000)⟩⟩,
    .regular ⟨.polynomial 11,[3,
    227,
    173],⟨areaIndex (0,2,5),true,(314209/1000000)⟩⟩,
    .regular ⟨.polynomial 14,[205,
    188,
    7],⟨areaIndex (1,3,9),true,(316051/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[192,
    189,
    7],⟨areaIndex (1,7,9),true,(312267/1000000)⟩⟩,
    .regular ⟨.polynomial 21,[2,
    179,
    228,
    182,
    233],⟨areaIndex (2,5,8),true,(145689/1000000)⟩⟩]
def state17 : List Endpoint := [⟨areaIndex (2,5,8),true,(145689/1000000)⟩,
    ⟨areaIndex (1,7,9),true,(312267/1000000)⟩,
    ⟨areaIndex (1,3,9),true,(316051/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(314209/1000000)⟩,
    ⟨areaIndex (0,2,4),true,(310311/1000000)⟩,
    ⟨areaIndex (2,5,9),true,(3203/31250)⟩,
    ⟨areaIndex (0,5,9),true,(58083/500000)⟩,
    ⟨areaIndex (0,5,6),true,(128209/1000000)⟩] ++ state16
theorem checked17 : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step := [.regular ⟨.polynomial 5,[82,
    153,
    11,
    173,
    181],⟨areaIndex (0,7,8),true,(18409/125000)⟩⟩,
    .support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [3,
    241] ⟨areaIndex (0,3,9),true,(57499/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[238,
    196,
    221,
    239,
    0,
    4,
    39],⟨areaIndex (3,6,9),true,(130053/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,5),6,7,9,false⟩,[218,
    180,
    201,
    217,
    4,
    41,
    23],⟨areaIndex (6,7,9),true,(31567/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,9),6,0,5,true⟩,[126,
    117,
    195,
    218,
    242,
    7,
    10],⟨areaIndex (0,5,6),true,(12821/100000)⟩⟩,
    .regular ⟨.polynomial 11,[0,
    236,
    182],⟨areaIndex (0,2,5),true,(31421/100000)⟩⟩,
    .regular ⟨.polynomial 14,[214,
    197,
    3],⟨areaIndex (1,3,9),true,(316053/1000000)⟩⟩,
    .regular ⟨.polynomial 17,[201,
    198,
    3],⟨areaIndex (1,7,9),true,(78067/250000)⟩⟩]
def state18 : List Endpoint := [⟨areaIndex (1,7,9),true,(78067/250000)⟩,
    ⟨areaIndex (1,3,9),true,(316053/1000000)⟩,
    ⟨areaIndex (0,2,5),true,(31421/100000)⟩,
    ⟨areaIndex (0,5,6),true,(12821/100000)⟩,
    ⟨areaIndex (6,7,9),true,(31567/250000)⟩,
    ⟨areaIndex (3,6,9),true,(130053/1000000)⟩,
    ⟨areaIndex (0,3,9),true,(57499/500000)⟩,
    ⟨areaIndex (0,7,8),true,(18409/125000)⟩] ++ state17
theorem checked18 : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step := [.regular ⟨.polynomial 19,[1,
    158,
    197,
    174,
    165],⟨areaIndex (1,4,9),true,(28821/250000)⟩⟩,
    .support 8 ⟨areaIndex (1,3,9),areaIndex (0,1,3),areaIndex (0,3,9),(1023/1000)⟩ [2,
    249] ⟨areaIndex (0,3,9),true,(114999/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,7),6,3,9,false⟩,[246,
    204,
    229,
    247,
    0,
    3,
    47],⟨areaIndex (3,6,9),true,(65027/500000)⟩⟩,
    .regular ⟨.polynomial 14,[219,
    202,
    0],⟨areaIndex (1,3,9),true,(158027/500000)⟩⟩]
def state19 : List Endpoint := [⟨areaIndex (1,3,9),true,(158027/500000)⟩,
    ⟨areaIndex (3,6,9),true,(65027/500000)⟩,
    ⟨areaIndex (0,3,9),true,(114999/1000000)⟩,
    ⟨areaIndex (1,4,9),true,(28821/250000)⟩] ++ state18
theorem checked19 : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def bounds : List Endpoint := state19

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage106Coordinates.final_holds S ht hg
  have hs := Context39.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed96 S ht hg hbox hs,
      seed95 S ht hg hbox hs,
      seed94 S ht hg hbox hs,
      seed93 S ht hg hbox hs,
      seed92 S ht hg hbox hs,
      seed91 S ht hg hbox hs,
      seed90 S ht hg hbox hs,
      seed89 S ht hg hbox hs,
      seed88 S ht hg hbox hs,
      seed87 S ht hg hbox hs,
      seed86 S ht hg hbox hs,
      seed85 S ht hg hbox hs,
      seed84 S ht hg hbox hs,
      seed83 S ht hg hbox hs,
      seed82 S ht hg hbox hs,
      seed81 S ht hg hbox hs,
      seed80 S ht hg hbox hs,
      seed79 S ht hg hbox hs,
      seed78 S ht hg hbox hs,
      seed77 S ht hg hbox hs,
      seed76 S ht hg hbox hs,
      seed75 S ht hg hbox hs,
      seed74 S ht hg hbox hs,
      seed73 S ht hg hbox hs,
      seed72 S ht hg hbox hs,
      seed71 S ht hg hbox hs,
      seed70 S ht hg hbox hs,
      seed69 S ht hg hbox hs,
      seed68 S ht hg hbox hs,
      seed67 S ht hg hbox hs,
      seed66 S ht hg hbox hs,
      seed65 S ht hg hbox hs,
      seed64 S ht hg hbox hs,
      seed63 S ht hg hbox hs,
      seed62 S ht hg hbox hs,
      seed61 S ht hg hbox hs,
      seed60 S ht hg hbox hs,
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
      clause15_holds S hs,
      clause16_holds S hs,
      clause17_holds S hs,
      clause18_holds S hs,
      clause19_holds S hs,
      clause20_holds S hs,
      clause21_holds S hs,
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  have h7 := replayFast_sound hs S.domain.area_vars hc h6 checked6
  have h8 := replayFast_sound hs S.domain.area_vars hc h7 checked7
  have h9 := replayFast_sound hs S.domain.area_vars hc h8 checked8
  have h10 := replayFast_sound hs S.domain.area_vars hc h9 checked9
  have h11 := replayFast_sound hs S.domain.area_vars hc h10 checked10
  have h12 := replayFast_sound hs S.domain.area_vars hc h11 checked11
  have h13 := replayFast_sound hs S.domain.area_vars hc h12 checked12
  have h14 := replayFast_sound hs S.domain.area_vars hc h13 checked13
  have h15 := replayFast_sound hs S.domain.area_vars hc h14 checked14
  have h16 := replayFast_sound hs S.domain.area_vars hc h15 checked15
  have h17 := replayFast_sound hs S.domain.area_vars hc h16 checked16
  have h18 := replayFast_sound hs S.domain.area_vars hc h17 checked17
  have h19 := replayFast_sound hs S.domain.area_vars hc h18 checked18
  have h20 := replayFast_sound hs S.domain.area_vars hc h19 checked19
  exact h20

theorem bound92 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,3,8),true,(83523/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound107 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,5,6),false,(128637/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound131 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,3,6),false,(419711/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound171 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (3,4,6),false,(121947/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound177 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (3,4,9),false,(5156/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound191 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (3,6,9),false,(469323/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound197 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (3,8,9),false,(5156/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound199 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (4,5,6),false,(57521/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound209 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (4,6,8),false,(358689/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound217 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (4,8,9),false,(5156/15625)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound229 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (6,7,8),false,(147439/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound240 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,4,9),false,(701983/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound242 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (4,6,9),false,(265689/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound261 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,3,4),true,(138277/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound281 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,4,6),false,(23461/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound283 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (4,6,7),false,(298571/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound291 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,2,9),false,(322727/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound303 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,6,9),false,(376987/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound312 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,7,9),false,(92937/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound313 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,3,9),true,(98869/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound314 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,4,9),false,(645693/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound315 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,6,9),false,(88183/200000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound390 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,2,7),true,(77503/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound393 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,3,5),true,(7803/25000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound479 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (5,6,7),false,(650001/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound482 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,6,9),true,(98643/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound487 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (3,7,9),true,(4651/50000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound508 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (5,7,8),true,(2453/20000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound531 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (5,7,9),true,(12293/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound536 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,4,7),true,(12439/40000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound538 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,7,8),true,(83523/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound559 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,4,6),true,(124311/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound565 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,5,9),true,(3203/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound566 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,2,4),true,(310311/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound575 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (2,5,8),true,(145689/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound576 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,7,8),true,(18409/125000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound590 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,5,6),true,(12821/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound594 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (0,2,5),true,(31421/100000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound598 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,7,9),true,(78067/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound604 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,4,9),true,(28821/250000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound611 (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) :
    (⟨areaIndex (1,3,9),true,(158027/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage106Areas
