module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage122Areas
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage123Coordinates
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

/-! The scalar bounds used from stage 123 of the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage123Areas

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
local notation "facts" => Context34.facts

theorem previous122 (hg : AllHold (SFact.Holds W) Context34.given) :
    AllHold (SFact.Holds W) Context34.given := by
  have hn : Context34.given.all (Context34.given.contains) = true := by decide +kernel
  exact fun fact hf => hg _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))

theorem seed0 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,2))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed1 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,3),true,(279/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  rw [signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hp
  change (((279/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,3))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed2 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed3 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,1,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,1,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed4 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,7),true,(15901/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage122Areas.bound256 S ht (previous122 hg)

theorem seed5 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,1,8),false,(144867045003/250000000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,1,8) true false [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10])] (144867045003/250000000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed6 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,5),true,(308917/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage122Areas.bound477 S ht (previous122 hg)

theorem seed7 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,2,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed8 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,2,7),false,(12095116867/31250000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,2,7) true false [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8])] (12095116867/31250000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed9 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed10 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),true,(79001/250000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage122Areas.bound516 S ht (previous122 hg)

theorem seed11 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,3,7),false,(438087/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,3,7) false false [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8])] (438087/1000000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed12 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,4,5))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed13 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,6),true,(122917/1000000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage122Areas.bound472 S ht (previous122 hg)

theorem seed14 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,5,7),false,(385547/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (0,5,7) false false [((1),[5,8]),
    ((-1),[0,8])] (385547/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed15 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed16 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (0,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (0,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (0,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed17 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,4),false,(333891/500000)⟩ : Endpoint).Holds (areaVars W) := by
  apply LowerUpperPairSide.box_seed hbox hs (1,2,4) true false [((1),[2]),
    ((-1),[1])] (333891/500000)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
  all_goals ring

theorem seed18 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,5),true,(30379/100000)⟩ : Endpoint).Holds (areaVars W) := by
  exact Stage122Areas.bound429 S ht (previous122 hg)

theorem seed19 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,2,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,2,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed20 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,3,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,3,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed21 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed22 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed23 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (1,6,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (1,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (1,6,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed24 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,3,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,3,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed25 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,4,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,4,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed26 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (2,5,6),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (2,5,6))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed27 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (3,7,8))
  exact le_trans (by norm_num [triangleCost,σ]) hp

theorem seed28 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given)
    (hbox : Box.Holds Stage123Coordinates.final phys) (hs : AllHold (SFact.Holds W) facts) :
    (⟨areaIndex (5,6,7),true,(93/1000)⟩ : Endpoint).Holds (areaVars W) := by
  have hp := S.domain.triangle_checked hs (t := (5,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  rw [signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at hp
  change (((93/1000) : ℚ) : ℝ) ≤ areaVars W (areaIndex (5,6,7))
  exact le_trans (by norm_num [triangleCost,σ]) hp

def seeds : List Endpoint := [⟨areaIndex (5,6,7),true,(93/1000)⟩,
    ⟨areaIndex (3,7,8),true,(93/1000)⟩,
    ⟨areaIndex (2,5,6),true,(93/1000)⟩,
    ⟨areaIndex (2,4,6),true,(93/1000)⟩,
    ⟨areaIndex (2,3,7),true,(93/1000)⟩,
    ⟨areaIndex (1,6,8),true,(93/1000)⟩,
    ⟨areaIndex (1,5,6),true,(93/1000)⟩,
    ⟨areaIndex (1,4,6),true,(93/1000)⟩,
    ⟨areaIndex (1,3,6),true,(93/1000)⟩,
    ⟨areaIndex (1,2,7),true,(93/1000)⟩,
    ⟨areaIndex (1,2,5),true,(30379/100000)⟩,
    ⟨areaIndex (1,2,4),false,(333891/500000)⟩,
    ⟨areaIndex (0,6,8),true,(93/1000)⟩,
    ⟨areaIndex (0,6,7),true,(93/1000)⟩,
    ⟨areaIndex (0,5,7),false,(385547/500000)⟩,
    ⟨areaIndex (0,5,6),true,(122917/1000000)⟩,
    ⟨areaIndex (0,4,5),true,(93/1000)⟩,
    ⟨areaIndex (0,3,7),false,(438087/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(79001/250000)⟩,
    ⟨areaIndex (0,3,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,7),false,(12095116867/31250000000)⟩,
    ⟨areaIndex (0,2,6),true,(93/1000)⟩,
    ⟨areaIndex (0,2,5),true,(308917/1000000)⟩,
    ⟨areaIndex (0,1,8),false,(144867045003/250000000000)⟩,
    ⟨areaIndex (0,1,7),true,(15901/100000)⟩,
    ⟨areaIndex (0,1,6),true,(93/1000)⟩,
    ⟨areaIndex (0,1,5),true,(93/1000)⟩,
    ⟨areaIndex (0,1,3),true,(279/1000)⟩,
    ⟨areaIndex (0,1,2),true,(93/1000)⟩]

def relation0 : Relation := .plucker ⟨7,0,1,2,3⟩
def clause0 : Clause := [(relation0.index facts true).getD []]
theorem clause0_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause0 :=
  UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel)

def terms1 : SignedPoly := [((-1),[(0,1,3),
    (0,3,7)]),
    ((-1023/1000),[(0,1,3)]),
    ((1023/1000),[(0,1,7)])]
def clause1 : Clause := [(terms1.index facts).getD []]
theorem clause1_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause1 := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,sarea,
    Nine.QuadrilateralHull.quadArea,quadCost,σ] at hc ⊢
  nlinarith only [hc]

def relation2 : Relation := .affine (0,1,3,6)
def clause2 : Clause := [(relation2.index facts true).getD []]
theorem clause2_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause2 :=
  UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel)

def relation3 : Relation := .affine (0,2,5,6)
def clause3 : Clause := [(relation3.index facts true).getD []]
theorem clause3_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause3 :=
  UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel)

def relation4 : Relation := .affine (0,3,6,7)
def clause4 : Clause := [(relation4.index facts true).getD []]
theorem clause4_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause4 :=
  UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel)

def relation5 : Relation := .affine (1,2,5,6)
def clause5 : Clause := [(relation5.index facts true).getD []]
theorem clause5_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause5 :=
  UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel)

def relation6 : Relation := .plucker ⟨0,1,3,6,7⟩
def clause6 : Clause := [(relation6.index facts true).getD []]
theorem clause6_holds (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    Clause.Holds (areaVars W) clause6 :=
  UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel)

def clauses : List Clause := [clause0,
    clause1,
    clause2,
    clause3,
    clause4,
    clause5,
    clause6]

def steps0 : List Step := [.regular ⟨.polynomial 0,[24,
    4,
    18,
    9,
    20],⟨areaIndex (1,3,7),true,(114137/1000000)⟩⟩,
    .support 1 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [28,
    18] ⟨areaIndex (0,1,7),true,(159521/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,3,7,true⟩,[25,
    7,
    14,
    27,
    20,
    1,
    3],⟨areaIndex (3,6,7),true,(66091/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,1,false⟩,[20,
    0,
    16,
    22,
    30,
    1],⟨areaIndex (0,1,6),true,(23273/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[18,
    4,
    17,
    19,
    32,
    14,
    13],⟨areaIndex (1,2,6),true,(59211/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[16,
    8,
    12,
    0,
    31,
    27,
    21],⟨areaIndex (0,5,6),true,(12307/100000)⟩⟩,
    .regular ⟨.polynomial 2,[25,
    2,
    14],⟨areaIndex (0,1,3),true,(69773/250000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    28,
    9],⟨areaIndex (0,2,5),true,(30907/100000)⟩⟩]
def state0 : List Endpoint := [⟨areaIndex (0,2,5),true,(30907/100000)⟩,
    ⟨areaIndex (0,1,3),true,(69773/250000)⟩,
    ⟨areaIndex (0,5,6),true,(12307/100000)⟩,
    ⟨areaIndex (1,2,6),true,(59211/500000)⟩,
    ⟨areaIndex (0,1,6),true,(23273/250000)⟩,
    ⟨areaIndex (3,6,7),true,(66091/500000)⟩,
    ⟨areaIndex (0,1,7),true,(159521/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(114137/1000000)⟩] ++ seeds
theorem checked0 : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step := [.regular ⟨.polynomial 4,[27,
    21,
    5],⟨areaIndex (0,3,7),true,(159091/500000)⟩⟩,
    .regular ⟨.polynomial 5,[15,
    4,
    11],⟨areaIndex (1,2,5),true,(152211/500000)⟩⟩,
    .regular ⟨.polynomial 0,[8,
    14,
    1,
    19,
    30],⟨areaIndex (1,3,7),true,(114783/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    24,
    9,
    30,
    28],⟨areaIndex (0,1,6),true,(93111/1000000)⟩⟩,
    .support 1 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [5,
    29] ⟨areaIndex (0,1,7),true,(79787/500000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,3,7,true⟩,[36,
    18,
    25,
    1,
    4,
    2,
    14],⟨areaIndex (3,6,7),true,(26527/200000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,1,false⟩,[31,
    0,
    27,
    33,
    7,
    1],⟨areaIndex (0,1,6),true,(46561/500000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[29,
    15,
    28,
    9,
    43,
    5,
    24],⟨areaIndex (1,2,6),true,(118499/1000000)⟩⟩]
def state1 : List Endpoint := [⟨areaIndex (1,2,6),true,(118499/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(46561/500000)⟩,
    ⟨areaIndex (3,6,7),true,(26527/200000)⟩,
    ⟨areaIndex (0,1,7),true,(79787/500000)⟩,
    ⟨areaIndex (0,1,6),true,(93111/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(114783/1000000)⟩,
    ⟨areaIndex (1,2,5),true,(152211/500000)⟩,
    ⟨areaIndex (0,3,7),true,(159091/500000)⟩] ++ state0
theorem checked1 : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step := [.regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[27,
    19,
    23,
    0,
    42,
    8,
    32],⟨areaIndex (0,5,6),true,(123091/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[36,
    2,
    25],⟨areaIndex (0,1,3),true,(139561/500000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    39,
    20],⟨areaIndex (0,2,5),true,(309091/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[38,
    32,
    5],⟨areaIndex (0,3,7),true,(63727/200000)⟩⟩,
    .regular ⟨.polynomial 5,[26,
    4,
    22],⟨areaIndex (1,2,5),true,(304499/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[8,
    25,
    1,
    30,
    41],⟨areaIndex (1,3,7),true,(22981/200000)⟩⟩,
    .regular ⟨.polynomial 6,[4,
    35,
    9,
    41,
    39],⟨areaIndex (0,1,6),true,(93129/1000000)⟩⟩,
    .support 1 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [5,
    40] ⟨areaIndex (0,1,7),true,(159591/1000000)⟩]
def state2 : List Endpoint := [⟨areaIndex (0,1,7),true,(159591/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(93129/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(22981/200000)⟩,
    ⟨areaIndex (1,2,5),true,(304499/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(63727/200000)⟩,
    ⟨areaIndex (0,2,5),true,(309091/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(139561/500000)⟩,
    ⟨areaIndex (0,5,6),true,(123091/1000000)⟩] ++ state1
theorem checked2 : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step := [.regular ⟨.barycentric ⟨(0,1,8),6,3,7,true⟩,[47,
    29,
    36,
    1,
    4,
    2,
    25],⟨areaIndex (3,6,7),true,(16591/125000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,1,false⟩,[42,
    0,
    38,
    44,
    7,
    1],⟨areaIndex (0,1,6),true,(23283/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,5),6,1,2,false⟩,[40,
    26,
    39,
    9,
    54,
    5,
    35],⟨areaIndex (1,2,6),true,(29627/250000)⟩⟩,
    .regular ⟨.barycentric ⟨(1,2,4),6,0,5,true⟩,[38,
    30,
    34,
    0,
    53,
    8,
    43],⟨areaIndex (0,5,6),true,(61547/500000)⟩⟩,
    .regular ⟨.polynomial 2,[47,
    2,
    36],⟨areaIndex (0,1,3),true,(69783/250000)⟩⟩,
    .regular ⟨.polynomial 3,[1,
    50,
    31],⟨areaIndex (0,2,5),true,(154547/500000)⟩⟩,
    .regular ⟨.polynomial 4,[49,
    43,
    5],⟨areaIndex (0,3,7),true,(39841/125000)⟩⟩,
    .regular ⟨.polynomial 0,[7,
    35,
    0,
    40,
    51],⟨areaIndex (1,3,7),true,(114931/1000000)⟩⟩]
def state3 : List Endpoint := [⟨areaIndex (1,3,7),true,(114931/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(39841/125000)⟩,
    ⟨areaIndex (0,2,5),true,(154547/500000)⟩,
    ⟨areaIndex (0,1,3),true,(69783/250000)⟩,
    ⟨areaIndex (0,5,6),true,(61547/500000)⟩,
    ⟨areaIndex (1,2,6),true,(29627/250000)⟩,
    ⟨areaIndex (0,1,6),true,(23283/250000)⟩,
    ⟨areaIndex (3,6,7),true,(16591/125000)⟩] ++ state2
theorem checked3 : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step := [.regular ⟨.polynomial 6,[3,
    45,
    8,
    51,
    49],⟨areaIndex (0,1,6),true,(18627/200000)⟩⟩,
    .support 1 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [4,
    50] ⟨areaIndex (0,1,7),true,(159597/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,3,7,true⟩,[57,
    39,
    46,
    1,
    3,
    2,
    35],⟨areaIndex (3,6,7),true,(132747/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,7,3),6,0,1,false⟩,[52,
    0,
    48,
    54,
    6,
    1],⟨areaIndex (0,1,6),true,(5821/62500)⟩⟩,
    .regular ⟨.polynomial 2,[55,
    0,
    44],⟨areaIndex (0,1,3),true,(8723/31250)⟩⟩,
    .regular ⟨.polynomial 4,[56,
    50,
    2],⟨areaIndex (0,3,7),true,(318747/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[4,
    42,
    0,
    47,
    58],⟨areaIndex (1,3,7),true,(114937/1000000)⟩⟩,
    .regular ⟨.polynomial 6,[2,
    52,
    5,
    58,
    56],⟨areaIndex (0,1,6),true,(93137/1000000)⟩⟩]
def state4 : List Endpoint := [⟨areaIndex (0,1,6),true,(93137/1000000)⟩,
    ⟨areaIndex (1,3,7),true,(114937/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(318747/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(8723/31250)⟩,
    ⟨areaIndex (0,1,6),true,(5821/62500)⟩,
    ⟨areaIndex (3,6,7),true,(132747/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(159597/1000000)⟩,
    ⟨areaIndex (0,1,6),true,(18627/200000)⟩] ++ state3
theorem checked4 : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step := [.support 1 ⟨areaIndex (0,1,3),areaIndex (0,3,7),areaIndex (0,1,7),(1023/1000)⟩ [3,
    57] ⟨areaIndex (0,1,7),true,(159599/1000000)⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,3,7,true⟩,[64,
    46,
    53,
    1,
    3,
    2,
    42],⟨areaIndex (3,6,7),true,(132751/1000000)⟩⟩,
    .regular ⟨.polynomial 2,[61,
    2,
    50],⟨areaIndex (0,1,3),true,(279137/1000000)⟩⟩,
    .regular ⟨.polynomial 4,[62,
    56,
    1],⟨areaIndex (0,3,7),true,(318751/1000000)⟩⟩,
    .regular ⟨.polynomial 0,[3,
    48,
    0,
    53,
    64],⟨areaIndex (1,3,7),true,(114939/1000000)⟩⟩,
    .regular ⟨.barycentric ⟨(0,1,8),6,3,7,true⟩,[68,
    50,
    57,
    5,
    1,
    0,
    46],⟨areaIndex (3,6,7),true,(8297/62500)⟩⟩,
    .regular ⟨.polynomial 4,[65,
    59,
    0],⟨areaIndex (0,3,7),true,(9961/31250)⟩⟩]
def state5 : List Endpoint := [⟨areaIndex (0,3,7),true,(9961/31250)⟩,
    ⟨areaIndex (3,6,7),true,(8297/62500)⟩,
    ⟨areaIndex (1,3,7),true,(114939/1000000)⟩,
    ⟨areaIndex (0,3,7),true,(318751/1000000)⟩,
    ⟨areaIndex (0,1,3),true,(279137/1000000)⟩,
    ⟨areaIndex (3,6,7),true,(132751/1000000)⟩,
    ⟨areaIndex (0,1,7),true,(159599/1000000)⟩] ++ state4
theorem checked5 : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def bounds : List Endpoint := state5

theorem replay_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given) : ∀ e ∈ bounds, e.Holds (areaVars W) := by
  have hbox := Stage123Coordinates.final_holds S ht hg
  have hs := Context34.facts_hold S ht hg
  have h0 : ∀ e ∈ seeds, e.Holds (areaVars W) := by
    simp only [seeds,List.forall_mem_cons]
    exact ⟨seed28 S ht hg hbox hs,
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
      List.forall_mem_nil _⟩
  have h1 := replayFast_sound hs S.domain.area_vars hc h0 checked0
  have h2 := replayFast_sound hs S.domain.area_vars hc h1 checked1
  have h3 := replayFast_sound hs S.domain.area_vars hc h2 checked2
  have h4 := replayFast_sound hs S.domain.area_vars hc h3 checked3
  have h5 := replayFast_sound hs S.domain.area_vars hc h4 checked4
  have h6 := replayFast_sound hs S.domain.area_vars hc h5 checked5
  exact h6

theorem bound447 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given) :
    (⟨areaIndex (0,2,5),true,(154547/500000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound566 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given) :
    (⟨areaIndex (0,1,3),true,(279137/1000000)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

theorem bound610 (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context34.given) :
    (⟨areaIndex (0,3,7),true,(9961/31250)⟩ : Endpoint).Holds (areaVars W) :=
  replay_holds S ht hg _ (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage123Areas
